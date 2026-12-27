import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s36383 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 76971182948364) (lf 57349)) (node (lf 1237135) (lf 864786790463569966) (lf 1237135) (lf 1237135)) (node (lf 12027664488512300269574) (lf 1135039055815114776) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846266603) (lf 119854821277786) (lf 16846266603) (lf 16846266603))) (node (node (lf 9731907719) (lf 3244363) (lf 11945787428) (lf 9731907719)) (node (lf 57727112224777) (lf 1080981571400237142) (lf 57727112224777) (lf 57727112224777)) (node (lf 102158438002440724053245970) (lf 8043555127638289121320) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507124990184) (lf 105013293121556) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 7600842263877932630150) (lf 3375485) (lf 1062940778772791334) (lf 7600842263877932630150)) (node (lf 1071961176664260774) (lf 774698308798349328) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8120967253) (lf 9298113870836938735660) (lf 8120967253) (lf 8120967253)) (node (lf 16846315739) (lf 1564740) (lf 16846315739) (lf 16846315739))) (node (node (lf 31337759285257) (lf 13087211544) (lf 120959835799626) (lf 31337759285257)) (node (lf 12953526455) (lf 837764092583575576) (lf 12953526455) (lf 12953526455)) (node (lf 1876163) (lf 927843784262795322) (lf 1876163) (lf 1876163)) (node (lf 8658034801) (lf 1004423676470984774) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1597575) (lf 3359023) (lf 7748461250260765179916) (lf 1597575)) (node (lf 6510092321) (lf 1080971125167358006) (lf 6510092321) (lf 6510092321)) (node (lf 1900680) (lf 9297933718055750565916) (lf 1900680) (lf 1900680)) (node (lf 13429788191944845590572) (lf 122604673597448) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11476770955) (lf 3391835) (lf 945857082320945188) (lf 11476770955)) (node (lf 25841543503883) (lf 138551552344160) (lf 25841543503883) (lf 25841543503883)) (node (lf 8929206032956583854226) (lf 8043645199630836695080) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880243) (lf 122607492284452) (lf 16577880243) (lf 16577880243))) (node (node (lf 87970662170764) (lf 734172510832263184) (lf 127554758180906) (lf 87970662170764)) (node (lf 133603213631667) (lf 864770301345923088) (lf 133603213631667) (lf 133603213631667)) (node (lf 120410684874907) (lf 864786792409727022) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658288700) (lf 16375513183) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550627467) (lf 89620667432988) (lf 134156257230956) (lf 12550627467)) (node (lf 1126004372998078618) (lf 95665565057048) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7047258181) (lf 927847084408291392) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 76974940848136) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630683653) (lf 3277113) (lf 101165002326036) (lf 4630683653)) (node (lf 10773348921001831055364) (lf 1135014320964337722) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8634058124478159274122) (lf 9297996768450533867548) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 1099000913752653832) (lf 1957999) (lf 1957999))) (node (node (lf 95117487743115) (lf 3342691) (lf 134148203872292) (lf 95117487743115)) (node (lf 8633913990596238000266) (lf 981863889643962384) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7852433477) (lf 9298140890235679752232) (lf 7852433477) (lf 7852433477)) (node (lf 16443662549) (lf 134155384815652) (lf 16443662549) (lf 16443662549))) (node (node (lf 14161240211) (lf 92369915805720) (lf 12348588088) (lf 14161240211)) (node (lf 65424633258023) (lf 79172891050000) (lf 65424633258023) (lf 65424633258023)) (node (lf 68725718556701) (lf 1080959575597514798) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609204256988) (lf 945860937456959544) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 85837127663781805736230924) (lf 927848736896958504) (lf 8707908139066776682552) (lf 85837127663781805736230924)) (node (lf 516155) (lf 1135009369000722456) (lf 516155) (lf 516155)) (node (lf 108203214782563847118569510) (lf 954876377143345230) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3408145) (lf 747672310303211528) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13355786375) (lf 3506497) (lf 9002956945263654748180) (lf 13355786375)) (node (lf 127005875364007) (lf 1080977171206242382) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405532684431) (lf 963856088607408156) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 1062926485121916940) (lf 1974385) (lf 1974385))) (node (node (lf 1171471) (lf 3482023) (lf 11140726822) (lf 1171471)) (node (lf 11611226252) (lf 6715371526736136437776) (lf 11611226252) (lf 11611226252)) (node (lf 1761367) (lf 8855274919476792344620) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 1004400584847409194) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 113262784528408) (lf 15838576700) (lf 1237015)) (node (lf 9076653869361651826838) (lf 85769960259608) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778319) (lf 954863183003811894) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 122609103093828) (lf 2056439) (lf 2056439))) (node (node (lf 778273) (lf 878304193461829676) (lf 1099005860212703300) (lf 778273)) (node (lf 1153027620231119008) (lf 1080980466318344216) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13282160193960349040680) (lf 9298122900026426048596) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3473693) (lf 1062924286098374664) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 90119) (lf 3375401) (lf 765688906493804556) (lf 90119)) (node (lf 1826959) (lf 95668451344430) (lf 1826959) (lf 1826959)) (node (lf 15503843527) (lf 7600815248872875294748) (lf 15503843527) (lf 15503843527)) (node (lf 16040943787) (lf 1135026961187274842) (lf 16040943787) (lf 16040943787))) (node (node (lf 11342520453) (lf 3490127) (lf 13288128548) (lf 11342520453)) (node (lf 10920940896786378424328) (lf 1135024766928781398) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 133605092925651) (lf 9297933724652820332584) (lf 133605092925651) (lf 133605092925651)) (node (lf 1990771) (lf 1004418175557320724) (lf 1990771) (lf 1990771))) (node (node (lf 44531361882121) (lf 3473789) (lf 8560280133385698639910) (lf 44531361882121)) (node (lf 1466419) (lf 9297942718657935556624) (lf 1466419) (lf 1466419)) (node (lf 1549304248956272724) (lf 981879283209945132) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 16846119099) (lf 1564752) (lf 16846119099) (lf 16846119099))) (node (node (lf 84626873552489231146975240) (lf 878294296783290396) (lf 14764703824) (lf 84626873552489231146975240)) (node (lf 105565532897448) (lf 963864884028997656) (lf 105565532897448) (lf 105565532897448)) (node (lf 1892547) (lf 963872582892437562) (lf 1892547) (lf 1892547)) (node (lf 8657969217) (lf 1004418179181199434) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1335443) (lf 3522863) (lf 76971183210508) (lf 1335443)) (node (lf 105563922071696) (lf 1135014320695902262) (lf 105563922071696) (lf 105563922071696)) (node (lf 12175256455500754599946) (lf 8855220867485170778140) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104127639725) (lf 14966390792) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476885643) (lf 3539291) (lf 4563894308) (lf 11476885643)) (node (lf 102816082665643) (lf 138549404860536) (lf 102816082665643) (lf 102816082665643)) (node (lf 5704933445) (lf 927833888658145320) (lf 5704933445) (lf 5704933445)) (node (lf 9224480056519836713138) (lf 6375899172) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1543675923) (lf 837759150552727568) (lf 990885382684377130) (lf 1543675923)) (node (lf 12416606357) (lf 9298086833846011674640) (lf 12416606357) (lf 12416606357)) (node (lf 9224371956933029609626) (lf 927837187193028654) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245805) (lf 122607492431922) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1286173) (lf 89620667629596) (lf 101159633649720) (lf 1286173)) (node (lf 35738222026781) (lf 927841584031383576) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693605) (lf 954868682172563520) (lf 7315693605) (lf 7315693605)) (node (lf 3227913) (lf 666607516205088776) (lf 3227913) (lf 3227913)))) (node (node (node (lf 10000375941) (lf 3473723) (lf 115458653700116) (lf 10000375941)) (node (lf 30239321546759) (lf 981890282822516800) (lf 30239321546759) (lf 30239321546759)) (node (lf 15906611341) (lf 8855301932278463594524) (lf 15906611341) (lf 15906611341)) (node (lf 7449927727) (lf 1004396184787566604) (lf 7449927727) (lf 7449927727))) (node (node (lf 11610988683) (lf 3178857) (lf 1062977062656868388) (lf 11610988683)) (node (lf 24741897609229) (lf 1134986279256260624) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132995510293) (lf 1080956277599633448) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443547861) (lf 1004400584578973734) (lf 16443547861) (lf 16443547861))) (node (node (lf 46731190542357) (lf 94568939094040) (lf 115461069619256) (lf 46731190542357)) (node (lf 93696104730989123407855654) (lf 1134986279257047056) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733455517) (lf 1135002771931463726) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056831) (lf 6375899196) (lf 1056831) (lf 1056831))) (node (node (lf 88521223348365) (lf 107213658783784) (lf 129749620391996) (lf 88521223348365)) (node (lf 1564859) (lf 105559559241752) (lf 1564859) (lf 1564859)) (node (lf 15638257831) (lf 963883576398102606) (lf 15638257831) (lf 15638257831)) (node (lf 3522833) (lf 101164197019656) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355901063) (lf 3195205) (lf 91263491948580) (lf 13355901063)) (node (lf 8486285992611741450374) (lf 1135020368882270286) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1071978770998018190) (lf 9298140883638609985564) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129722695761) (lf 122605478903828) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5301723147) (lf 3277173) (lf 134151559610406) (lf 5301723147)) (node (lf 129753983303820) (lf 8043537100045640073232) (lf 129753983303820) (lf 129753983303820)) (node (lf 118211661586583) (lf 864785692898099244) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131065) (lf 122606955561002) (lf 8121131065) (lf 8121131065))) (node (node (lf 5838675991) (lf 116561319460888) (lf 655428) (lf 5838675991)) (node (lf 35737953558553) (lf 819747494782369816) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510321745) (lf 1080963973644025910) (lf 6510321745) (lf 6510321745)) (node (lf 2023663) (lf 122609640030276) (lf 2023663) (lf 2023663))) (node (node (lf 778263) (lf 954857689941966892) (lf 778263) (lf 778263)) (node (lf 614467) (lf 117654187327512) (lf 614467) (lf 614467)) (node (lf 16175145191) (lf 116556286394452) (lf 16175145191) (lf 16175145191)) (node (lf 3408159) (lf 1098953083654275080) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1106053) (lf 3162411) (lf 9395732492) (lf 1106053)) (node (lf 2214830097) (lf 864791194952532022) (lf 2214830097) (lf 2214830097)) (node (lf 127008023109831) (lf 756690507358601244) (lf 127008023109831) (lf 127008023109831)) (node (lf 9224444023324234301610) (lf 1135039055815180400) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1006739467) (lf 3162451) (lf 14764703780) (lf 1006739467)) (node (lf 128105521160329) (lf 119859854639194) (lf 128105521160329) (lf 128105521160329)) (node (lf 133604958691475) (lf 819747497601056808) (lf 133604958691475) (lf 133604958691475)) (node (lf 7986896947) (lf 1099000914557960212) (lf 7986896947) (lf 7986896947))) (node (node (lf 10035389081661512728588) (lf 3383707) (lf 97867943788586) (lf 10035389081661512728588)) (node (lf 11289920815357025861650) (lf 7084387473004291375120) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 51133398278219) (lf 1135001672419639340) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732084829) (lf 14966997074) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 3959644179) (lf 837759151358033948) (lf 120960372670546) (lf 3959644179)) (node (lf 67623924949035) (lf 94566053412888) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925283) (lf 102262635233338) (lf 1925283) (lf 1925283)) (node (lf 17248952513) (lf 1062964973599031378) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 872488965) (lf 3277107) (lf 9002956940865608237068) (lf 872488965)) (node (lf 352291) (lf 954865386523361338) (lf 352291) (lf 352291)) (node (lf 15772278987) (lf 819740900531290140) (lf 15772278987) (lf 15772278987)) (node (lf 16980517101) (lf 1004411577682149384) (lf 16980517101) (lf 16980517101))) (node (node (lf 1155085) (lf 3408225) (lf 129749620326436) (lf 1155085)) (node (lf 129205167038635) (lf 774698303697911824) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327672045651) (lf 8043735271623384268840) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434676557187077582389332) (lf 122609103093796) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 82814444134824463330082835) (lf 107212048171024) (lf 8707854088174666743850) (lf 82814444134824463330082835)) (node (lf 12349489300) (lf 8855391997673941401616) (lf 12349489300) (lf 12349489300)) (node (lf 68725987057755) (lf 954858784957300782) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719069) (lf 1004418177570586674) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 51129237020685) (lf 774711505823563816) (lf 101160439021624) (lf 51129237020685)) (node (lf 68723570860061) (lf 1080963973643681816) (lf 68723570860061) (lf 68723570860061)) (node (lf 15906709733) (lf 9298122889031309770816) (lf 15906709733) (lf 15906709733)) (node (lf 3440907) (lf 9127100424) (lf 3440907) (lf 3440907)))) (node (node (node (lf 1543577607) (lf 3277117) (lf 134150351650836) (lf 1543577607)) (node (lf 88859811120685952352403462) (lf 105564055994432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129757137682572) (lf 927827291588378652) (lf 129757137682572) (lf 129757137682572)) (node (lf 16175194319) (lf 860288693293219852) (lf 16175194319) (lf 16175194319))) (node (node (lf 95118293082253) (lf 3309929) (lf 765703200144965670) (lf 95118293082253)) (node (lf 59926403964941) (lf 7084252365015470014480) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510330785941) (lf 783720901215895596) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121147447) (lf 1004411579695415334) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981046451145187332) (lf 100066497314840) (lf 134152767569976) (lf 10182981046451145187332)) (node (lf 135802102669491) (lf 837755296490422296) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980353237) (lf 7822284278442500816950) (lf 16980353237) (lf 16980353237)) (node (lf 974943) (lf 115461539381308) (lf 974943) (lf 974943))) (node (node (lf 720662262378037388) (lf 92369916461096) (lf 111056043720772) (lf 720662262378037388)) (node (lf 11806492703664705601592) (lf 954876376337989656) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781927) (lf 113257751511118) (lf 16577781927) (lf 16577781927)) (node (lf 3195157) (lf 120955406614536) (lf 3195157) (lf 3195157)))) (node (node (node (lf 22541129293831) (lf 3342661) (lf 1062940778772611108) (lf 22541129293831)) (node (lf 31338833174565) (lf 1080980469741125716) (lf 31338833174565) (lf 31338833174565)) (node (lf 62127843434513) (lf 9298239962830412316700) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577312605488510992464) (lf 12819005460) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9731956871) (lf 3375481) (lf 8117396146029278461990) (lf 9731956871)) (node (lf 61026049810471) (lf 9297915697060171284496) (lf 61026049810471) (lf 61026049810471)) (node (lf 1108007568553853078) (lf 927836087681400876) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389615707) (lf 1062942977796333610) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642899) (lf 6442737688) (lf 15838576708) (lf 14429642899)) (node (lf 66524279136281) (lf 963862685005709336) (lf 66524279136281) (lf 66524279136281)) (node (lf 942181) (lf 1135007169977974838) (lf 942181) (lf 942181)) (node (lf 1958079) (lf 129757338239044) (lf 1958079) (lf 1958079))) (node (node (lf 1319067) (lf 94568939520044) (lf 1319067) (lf 1319067)) (node (lf 1728707) (lf 119853210615832) (lf 1728707) (lf 1728707)) (node (lf 16175145129) (lf 981902372954128470) (lf 16175145129) (lf 16175145129)) (node (lf 3522847) (lf 9003074032256896827400) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597573) (lf 3326251) (lf 127552744914956) (lf 1597573)) (node (lf 4362346521) (lf 981884785264377910) (lf 4362346521) (lf 4362346521)) (node (lf 1622152) (lf 8043555121041219354652) (lf 1622152) (lf 1622152)) (node (lf 68727060930661) (lf 666607518017028104) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5033517067) (lf 3342675) (lf 97861903990820) (lf 5033517067)) (node (lf 1044936279962468488) (lf 131954482479200) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133605361344659) (lf 837761897721184296) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846332147) (lf 516132) (lf 16846332147) (lf 16846332147))) (node (node (lf 88520417976457) (lf 92369916026920) (lf 111062083518506) (lf 88520417976457)) (node (lf 12550824083) (lf 7600923328666862616592) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357895706) (lf 819750796135940142) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329235005) (lf 15570108511) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550643867) (lf 954870333855924252) (lf 129757136912476) (lf 12550643867)) (node (lf 138001260109995) (lf 954858784151683096) (lf 138001260109995) (lf 138001260109995)) (node (lf 8929278100447367282850) (lf 1135009369001230394) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 1099000918718709842) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409392645) (lf 3473719) (lf 1098959680723779604) (lf 1409392645)) (node (lf 1466531) (lf 107214866743354) (lf 1466531) (lf 1466531)) (node (lf 15772246155) (lf 7822257242551085383708) (lf 15772246155) (lf 15772246155)) (node (lf 139104127590573) (lf 945830694914506760) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9887580933094851559428) (lf 3539297) (lf 134148203773988) (lf 9887580933094851559428)) (node (lf 129205167022219) (lf 864770297587499024) (lf 129205167022219) (lf 129205167022219)) (node (lf 64327135158293) (lf 963862685677174824) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936101522781798484) (lf 122610311200804) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14161191059) (lf 1134996725959720976) (lf 11946033202) (lf 14161191059)) (node (lf 16376070292) (lf 963849493148254224) (lf 16376070292) (lf 16376070292)) (node (lf 68725718605853) (lf 963865985822670894) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606975724) (lf 105015709040696) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 85837127537679366701088780) (lf 837761900606865448) (lf 1062950674377506872) (lf 85837127537679366701088780)) (node (lf 68723570745373) (lf 954865381221548056) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892455) (lf 1135012667535917120) (lf 1892455) (lf 1892455)) (node (lf 3260685) (lf 990866690986508296) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4765048839) (lf 3375425) (lf 945837291111743508) (lf 4765048839)) (node (lf 100616656707719) (lf 963883583041880142) (lf 100616656707719) (lf 100616656707719)) (node (lf 100949364644900102929465358) (lf 954848889352650780) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 945860934504169484) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537246853) (lf 3285391) (lf 11140562982) (lf 10537246853)) (node (lf 59927477723149) (lf 8855139796094808195088) (lf 59927477723149) (lf 59927477723149)) (node (lf 120960574963860) (lf 819749696624312364) (lf 120960574963860) (lf 120960574963860)) (node (lf 16577880279) (lf 1044926379995160614) (lf 16577880279) (lf 16577880279))) (node (node (lf 117108525670533) (lf 105557411520536) (lf 655420) (lf 117108525670533)) (node (lf 135801968418983) (lf 963856087935844376) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826911) (lf 9298023804341949300790) (lf 1826911) (lf 1826911)) (node (lf 2105591) (lf 129749620613180) (lf 2105591) (lf 2105591))) (node (node (lf 990878240020267148) (lf 1135014319756378152) (lf 990907372917112900) (lf 990878240020267148)) (node (lf 106115624272032) (lf 113257751363608) (lf 106115624272032) (lf 106115624272032)) (node (lf 66528037642343) (lf 8043744303011894837332) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424537) (lf 828737103596027912) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9740061028098481635332) (lf 3293511) (lf 93463052107812) (lf 9740061028098481635332)) (node (lf 57728185999399) (lf 1135023667417153620) (lf 57728185999399) (lf 57728185999399)) (node (lf 1513271052884099088) (lf 7084324435803647606824) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 132507192107241) (lf 1004400583371014164) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13892706443) (lf 3506553) (lf 909818389160493094) (lf 13892706443)) (node (lf 96218744414351) (lf 7600833256674315042832) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839167513) (lf 7896161321232462676012) (lf 5839167513) (lf 5839167513)) (node (lf 16980599027) (lf 14966784056) (lf 16980599027) (lf 16980599027))) (node (node (lf 963870385950048390) (lf 131952334995480) (lf 127556637229126) (lf 963870385950048390)) (node (lf 66524279021593) (lf 92367030124568) (lf 66524279021593) (lf 66524279021593)) (node (lf 106994141370981130044981282) (lf 8855301948771138011194) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067577) (lf 1004413780866187334) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826977) (lf 94568939716652) (lf 1826977) (lf 1826977)) (node (lf 11953940565910645915652) (lf 131948912312344) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742795) (lf 1135024762163822678) (lf 7315742795) (lf 7315742795)) (node (lf 3260709) (lf 9395535884) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 90117) (lf 3227943) (lf 6272640659568023879692) (lf 90117)) (node (lf 1564823) (lf 954858789453594670) (lf 1564823) (lf 1564823)) (node (lf 12027736546106338197510) (lf 138546787581976) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906726091) (lf 1135026961187078234) (lf 15906726091) (lf 15906726091))) (node (node (lf 11342520455) (lf 3293515) (lf 12348489764) (lf 11342520455)) (node (lf 57728185999369) (lf 117658683899990) (lf 57728185999369) (lf 57728185999369)) (node (lf 102158438020455122562727954) (lf 774711501327269928) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 140753663541484) (lf 122605479165972) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1187857) (lf 3391869) (lf 1044926379994939430) (lf 1187857)) (node (lf 1071961176664260750) (lf 9297933711458680799248) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510256153) (lf 963864884700430380) (lf 6510256153) (lf 6510256153)) (node (lf 16846315707) (lf 778308) (lf 16846315707) (lf 16846315707))) (node (node (lf 1677893641) (lf 138549404860440) (lf 129755928952906) (lf 1677893641)) (node (lf 12416639145) (lf 864785690750451736) (lf 12416639145) (lf 12416639145)) (node (lf 1876131) (lf 954865382027067450) (lf 1876131) (lf 1876131)) (node (lf 8658034785) (lf 1044943972181205062) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1204363) (lf 3408175) (lf 9002839847275296391180) (lf 1204363)) (node (lf 10805813393) (lf 100066497855542) (lf 10805813393) (lf 10805813393)) (node (lf 1663051) (lf 7600842270470639566876) (lf 1663051) (lf 1663051)) (node (lf 139104396091627) (lf 1004393985495842824) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624254603) (lf 3440987) (lf 990893079265738788) (lf 13624254603)) (node (lf 58827026571307) (lf 131952335061104) (lf 58827026571307) (lf 58827026571307)) (node (lf 8929206034056095482002) (lf 864783493874843688) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315731) (lf 122607894986788) (lf 16846315731) (lf 16846315731))) (node (node (lf 87970662170760) (lf 756694357259911184) (lf 129753781469226) (lf 87970662170760)) (node (lf 133602945163411) (lf 9298023783451228373008) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956933029675210) (lf 8855301942174068244526) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672121417788) (lf 16376389748) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698111115) (lf 107212853477404) (lf 97861904072754) (lf 14698111115)) (node (lf 1126004372998013082) (lf 1135002771930857496) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7047258149) (lf 7896161332227578953792) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 630578718649188360) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3359035) (lf 9932603412) (lf 4630814725)) (node (lf 10773348923200854310916) (lf 927847087293972544) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15906611403) (lf 7600923335263932383260) (lf 15906611403) (lf 15906611403)) (node (lf 7584211047) (lf 76972189581324) (lf 7584211047) (lf 7584211047))) (node (node (lf 9731940491) (lf 3424615) (lf 1044956066809085988) (lf 9731940491)) (node (lf 8633913991695749628042) (lf 79171279847440) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5704818709) (lf 1080956277062631464) (lf 5704818709) (lf 5704818709)) (node (lf 139104664461525) (lf 1004396186532397094) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14161436819) (lf 92363473354776) (lf 108863999754296) (lf 14161436819)) (node (lf 65424633258007) (lf 1134986279256850448) (lf 65424633258007) (lf 65424633258007)) (node (lf 12839492374438441861204) (lf 95665565466670) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1056891) (lf 1098983324787834936) (lf 1056891) (lf 1056891))) (node (node (lf 86322065875085) (lf 963877533915988008) (lf 9003056044246666379320) (lf 86322065875085)) (node (lf 516151) (lf 927847081589604376) (lf 516151) (lf 516151)) (node (lf 16040927463) (lf 8855392031758801862734) (lf 16040927463) (lf 16040927463)) (node (lf 3440913) (lf 8560036922513145774088) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11208351879) (lf 3522881) (lf 9003001981259928535060) (lf 11208351879)) (node (lf 127005338427527) (lf 1080977173353726030) (lf 127005338427527) (lf 127005338427527)) (node (lf 1071978770998051014) (lf 981870487116922908) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129856946281) (lf 1062972117002059788) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3154255887) (lf 3506545) (lf 120957419880486) (lf 3154255887)) (node (lf 15839109290) (lf 6862945479326081286160) (lf 15839109290) (lf 15839109290)) (node (lf 5839151175) (lf 837764096744439852) (lf 5839151175) (lf 5839151175)) (node (lf 1112522164304265398) (lf 860288695306485802) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1677910035) (lf 116553869975576) (lf 16375513148) (lf 1677910035)) (node (lf 9076653868811560468630) (lf 1134992876326060056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827035) (lf 8855392018564662329398) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 14965932100) (lf 2056431) (lf 2056431))) (node (node (lf 221199) (lf 864785697394393132) (lf 1099008059235991620) (lf 221199)) (node (lf 1597507) (lf 116556286296088) (lf 1597507) (lf 1597507)) (node (lf 13282196222757368004648) (lf 981901273442500692) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3490077) (lf 945830694041976840) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155655) (lf 3424553) (lf 765688907030675468) (lf 155655)) (node (lf 8191210140627507527822) (lf 107214061633582) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13893165191) (lf 7822176177757792567324) (lf 13893165191) (lf 13893165191)) (node (lf 16846250187) (lf 131949449314400) (lf 16846250187) (lf 16846250187))) (node (node (lf 11342585993) (lf 3539279) (lf 13556596772) (lf 11342585993)) (node (lf 101716168335497) (lf 119857706958938) (lf 101716168335497) (lf 101716168335497)) (node (lf 118211795902611) (lf 783718700582027304) (lf 118211795902611) (lf 118211795902611)) (node (lf 7986913395) (lf 1044916484390510612) (lf 7986913395) (lf 7986913395))) (node (node (lf 44532435656717) (lf 3506557) (lf 8707854085975643488294) (lf 44532435656717)) (node (lf 63225878437907) (lf 7084369458605781860368) (lf 63225878437907) (lf 63225878437907)) (node (lf 1549291054145634328) (lf 9298140892434703007788) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 9298289549712696230074) (lf 778320) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1269787) (lf 774708756574732316) (lf 15570108496) (lf 1269787)) (node (lf 1531963) (lf 981879282806915096) (lf 1531963) (lf 1531963)) (node (lf 1892515) (lf 981886979791339578) (lf 1892515) (lf 1892515)) (node (lf 8657838145) (lf 1062960569982378058) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1597587) (lf 3162419) (lf 945832893065232396) (lf 1597587)) (node (lf 1335331) (lf 864793393975787578) (lf 1335331) (lf 1335331)) (node (lf 12175328513094792527882) (lf 783712105122873372) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726061) (lf 1004400582565707784) (lf 15906726061) (lf 15906726061))) (node (node (lf 13624369291) (lf 3277149) (lf 5369200676) (lf 13624369291)) (node (lf 96218878664843) (lf 138551552344184) (lf 96218878664843) (lf 96218878664843)) (node (lf 7852433491) (lf 8855364989270316662824) (lf 7852433491) (lf 7852433491)) (node (lf 2007157) (lf 14965833764) (lf 2007157) (lf 2007157))) (node (node (lf 3422724115) (lf 864780748316999696) (lf 1062942977796046890) (lf 3422724115)) (node (lf 16443187379) (lf 7896161305839299887120) (lf 16443187379) (lf 16443187379)) (node (lf 9224371956382669815962) (lf 8855364992568851546158) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245789) (lf 1004411580500721714) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 15944730714125) (lf 107212853674012) (lf 945857082320977976) (lf 15944730714125)) (node (lf 68723839311931) (lf 954863182198259736) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852564549) (lf 9298113881832055013440) (lf 7852564549) (lf 7852564549)) (node (lf 3260681) (lf 8707529810309797806088) (lf 3260681) (lf 3260681)))) (node (node (node (lf 81373256810629) (lf 3506491) (lf 120956211920916) (lf 81373256810629)) (node (lf 30239724199943) (lf 105564055797824) (lf 30239724199943) (lf 30239724199943)) (node (lf 15839494346) (lf 864776898415689756) (lf 15839494346) (lf 15839494346)) (node (lf 7449731119) (lf 12818939916) (lf 7449731119) (lf 7449731119))) (node (node (lf 86321394720901) (lf 3211625) (lf 1099005860212703268) (lf 86321394720901)) (node (lf 59926403964965) (lf 6198808649475800924176) (lf 59926403964965) (lf 59926403964965)) (node (lf 64327672045589) (lf 1134999473396580392) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135041812513980628) (lf 1004403883113906214) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10182981046451145187346) (lf 94562496643096) (lf 120958627840056) (lf 10182981046451145187346)) (node (lf 93696104730989123407855638) (lf 756690501989793816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353243) (lf 7084387493895012302902) (lf 16980353243) (lf 16980353243)) (node (lf 1007727) (lf 14965833788) (lf 1007727) (lf 1007727))) (node (node (lf 121506840682645) (lf 1080956280485314600) (lf 134148203774012) (lf 121506840682645)) (node (lf 1564855) (lf 1080969471201902616) (lf 1564855) (lf 1564855)) (node (lf 16040911047) (lf 963883578008715342) (lf 16040911047) (lf 16040911047)) (node (lf 3424531) (lf 9127297032) (lf 3424531) (lf 3424531)))) (node (node (node (lf 13356032135) (lf 3227973) (lf 91264028819492) (lf 13356032135)) (node (lf 8486322021408760414342) (lf 963886879429279828) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092016033906830) (lf 1080949679992864796) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 70926084186193) (lf 747678908379611156) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 5301723143) (lf 3309941) (lf 828753594928267302) (lf 5301723143)) (node (lf 15839109260) (lf 756683908678221840) (lf 15839109260) (lf 15839109260)) (node (lf 1108007568553951430) (lf 8855301941074556616748) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121032761) (lf 909820589593149482) (lf 8121032761) (lf 8121032761))) (node (node (lf 3691175955) (lf 117658683621400) (lf 14093533252) (lf 3691175955)) (node (lf 66524816023607) (lf 837761893560287256) (lf 66524816023607) (lf 66524816023607)) (node (lf 106390194929471084095471648) (lf 100063611977782) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2023647) (lf 120952655151172) (lf 2023647) (lf 2023647))) (node (node (lf 516111) (lf 963864889196724268) (lf 516111) (lf 516111)) (node (lf 680003) (lf 1080981565829988376) (lf 680003) (lf 680003)) (node (lf 15638257833) (lf 1135023662652194900) (lf 15638257833) (lf 15638257833)) (node (lf 3440927) (lf 8117513223126915891208) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1138821) (lf 3244331) (lf 9395798028) (lf 1138821)) (node (lf 4362346525) (lf 878307492667850806) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 9297915703657241051164) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 122608834625599) (lf 1941613) (lf 1941613))) (node (node (lf 2885787659) (lf 3227987) (lf 15570108452) (lf 2885787659)) (node (lf 101166412513416) (lf 1135026963804553306) (lf 101166412513416) (lf 101166412513416)) (node (lf 133605361377491) (lf 819747499211669544) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255332403) (lf 122606686879780) (lf 8255332403) (lf 8255332403))) (node (node (lf 10035389081661512728584) (lf 3408255) (lf 101166478721066) (lf 10035389081661512728584)) (node (lf 12550856883) (lf 837748701971038224) (lf 12550856883) (lf 12550856883)) (node (lf 67626206978123) (lf 1080958476622889004) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727732019261) (lf 14764728412) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 6107389979) (lf 864780749122306076) (lf 129756465823826) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 1135001672419213336) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990851) (lf 1135009369001033786) (lf 1990851) (lf 1990851)) (node (lf 141304157569216) (lf 1062964968028889170) (lf 141304157569216) (lf 141304157569216)))) (node (node (node (lf 1409359877) (lf 3309875) (lf 9932406804) (lf 1409359877)) (node (lf 417827) (lf 981886984287633466) (lf 417827) (lf 417827)) (node (lf 13893197963) (lf 819740902141902876) (lf 13893197963) (lf 13893197963)) (node (lf 139104396091565) (lf 909832137216704520) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 15944059559947) (lf 3473761) (lf 134148203708452) (lf 15944059559947)) (node (lf 129204227498123) (lf 783705503086870544) (lf 129204227498123) (lf 129204227498123)) (node (lf 51132995624981) (lf 954855486422417448) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724936103172250681444) (lf 14965932068) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10134659219) (lf 1080953530431176720) (lf 101167015591986) (lf 10134659219)) (node (lf 16376070322) (lf 954842293893496848) (lf 16376070322) (lf 16376070322)) (node (lf 53332555816989) (lf 954858786567913518) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224653533) (lf 1062972119552196658) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51131384569877) (lf 878296496611885096) (lf 945857082321043512) (lf 51131384569877)) (node (lf 35738221912093) (lf 100063611633688) (lf 35738221912093) (lf 35738221912093)) (node (lf 16443580645) (lf 981890279936835648) (lf 16443580645) (lf 16443580645)) (node (lf 3522827) (lf 74770817515528) (lf 3522827) (lf 3522827)))) (node (node (node (lf 2617319431) (lf 3309885) (lf 828743699860488212) (lf 2617319431)) (node (lf 100617059377319) (lf 107215269593152) (lf 100617059377319) (lf 100617059377319)) (node (lf 15839494284) (lf 8855364982673246896156) (lf 15839494284) (lf 15839494284)) (node (lf 16175194287) (lf 105012756250636) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537279629) (lf 3178861) (lf 8707628905994274553894) (lf 10537279629)) (node (lf 33538124849165) (lf 7600761199080276983824) (lf 33538124849165) (lf 33538124849165)) (node (lf 134704470319253) (lf 9297942734051098345516) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986896951) (lf 1004413778718703654) (lf 7986896951) (lf 7986896951))) (node (node (lf 10537312403) (lf 107214597963800) (lf 557116) (lf 10537312403)) (node (lf 101717107859607) (lf 864776894657298456) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832803997) (lf 864791190456238134) (lf 14832803997) (lf 14832803997)) (node (lf 909407) (lf 122609640030268) (lf 909407) (lf 909407))) (node (node (lf 8117288054694580748428) (lf 92367030345768) (lf 115454224498756) (lf 8117288054694580748428)) (node (lf 96718788228421268288241696) (lf 963883575726948376) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15503777959) (lf 1135020364117311566) (lf 15503777959) (lf 15503777959)) (node (lf 3277077) (lf 127552476479496) (lf 3277077) (lf 3277077)))) (node (node (node (lf 22541666230281) (lf 3162439) (lf 1098969576328445988) (lf 22541666230281)) (node (lf 22542605918217) (lf 1080980471888609364) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192721) (lf 1134992876326813724) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577380161132323242064) (lf 9932890132) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 11745239183) (lf 3408249) (lf 8707691956389057855526) (lf 11745239183)) (node (lf 11142328850567594852390) (lf 6420241635954756255760) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9076798001593970114710) (lf 8855364991469339918380) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615675) (lf 1062972119015325738) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159239) (lf 10939531288) (lf 16375513156) (lf 12282159239)) (node (lf 35737953443865) (lf 981877083783626776) (lf 35737953443865) (lf 35737953443865)) (node (lf 876647) (lf 7600923351756606799930) (lf 876647) (lf 876647)) (node (lf 1827007) (lf 134153237332036) (lf 1827007) (lf 1827007))) (node (node (lf 1319063) (lf 107213927219244) (lf 1319063) (lf 1319063)) (node (lf 1459221260487139394) (lf 1080983764853276696) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1080992019110461608) (lf 981902374564741206) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3178789) (lf 666609713080860684) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138823) (lf 3375405) (lf 129751768203276) (lf 1138823)) (node (lf 6509830169) (lf 100066497658934) (lf 6509830169) (lf 6509830169)) (node (lf 15570878600) (lf 774704904257503260) (lf 15570878600) (lf 15570878600)) (node (lf 62129722662957) (lf 1004384089891045384) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 80396297311661228071944203) (lf 3211609) (lf 101159096746020) (lf 80396297311661228071944203)) (node (lf 127555698237576) (lf 10939727968) (lf 127555698237576) (lf 127555698237576)) (node (lf 8929206034056162730178) (lf 7600923341861002149928) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16443662547) (lf 1564708) (lf 16443662547) (lf 16443662547))) (node (node (lf 720655664502898824) (lf 94568939282476) (lf 11409162282) (lf 720655664502898824)) (node (lf 16308986035) (lf 7822284257551779889168) (lf 16308986035) (lf 16308986035)) (node (lf 121510733439179) (lf 819750797746552878) (lf 121510733439179) (lf 121510733439179)) (node (lf 68726792364093) (lf 15571083368) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698127515) (lf 963859940924637212) (lf 134155183489116) (lf 14698127515)) (node (lf 138001260044443) (lf 963865983540641816) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876069) (lf 7822347334334842257472) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 5460866824533992112136) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 3506487) (lf 91269397528596) (lf 2483134469)) (node (lf 10773096719422698307588) (lf 1080966176089964602) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 129207314800843) (lf 837755299040804892) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906676909) (lf 1004418174752014344) (lf 15906676909) (lf 15906676909))) (node (node (lf 9887652990688889487364) (lf 3162467) (lf 111056043720740) (lf 9887652990688889487364)) (node (lf 6862972516324592599178) (lf 927820693310210064) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6241820741) (lf 963862687287787560) (lf 6241820741) (lf 6241820741)) (node (lf 13724936103172250566740) (lf 127550328922148) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 12013723795) (lf 89620666875928) (lf 127555295051826) (lf 12013723795)) (node (lf 1499191) (lf 981863890047156240) (lf 1499191) (lf 1499191)) (node (lf 68725987057749) (lf 981880382721572910) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153060609606975708) (lf 122607895085112) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 85837127663781805736280084) (lf 878304193193394216) (lf 1098979471933341752) (lf 85837127663781805736280084)) (node (lf 11658630518499585654812) (lf 963872580610506776) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 7047274567) (lf 1080969471739166784) (lf 7047274567) (lf 7047274567)) (node (lf 3293453) (lf 1062924286098178056) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 990873288056537108) (lf 9597689991)) (node (lf 127005875314855) (lf 981897979403911246) (lf 127005875314855) (lf 127005875314855)) (node (lf 100949364644900102929432590) (lf 8855392004271011168284) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911023) (lf 945832893937762316) (lf 16040911023) (lf 16040911023))) (node (node (lf 11610988677) (lf 3375473) (lf 11140628518) (lf 11610988677)) (node (lf 11068532865973856059404) (lf 9297861653864642740240) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 134154714497172) (lf 819749698234925100) (lf 134154714497172) (lf 134154714497172)) (node (lf 16577880247) (lf 1044957720237375526) (lf 16577880247) (lf 16577880247))) (node (node (lf 14295474325) (lf 105564055535640) (lf 14093533244) (lf 14295474325)) (node (lf 7010591510958326464662) (lf 981870486713761816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 794719) (lf 7822347328837284118582) (lf 794719) (lf 794719)) (node (lf 2105583) (lf 134155384815676) (lf 2105583) (lf 2105583))) (node (node (lf 990879889489035404) (lf 819749701120606252) (lf 1098993765584617540) (lf 990879889489035404)) (node (lf 140750441922744) (lf 963886874261880856) (lf 140750441922744) (lf 140750441922744)) (node (lf 66528037642341) (lf 963886874932985940) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490073) (lf 74771354583048) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9740061028098951421958) (lf 3342663) (lf 93463857414180) (lf 9740061028098951421958)) (node (lf 57727112241161) (lf 117658683703382) (lf 57727112241161) (lf 57727112241161)) (node (lf 1513271053890756624) (lf 7600833269868454576168) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 141303419347177) (lf 828743701672427540) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11745222791) (lf 3539321) (lf 91264834306086) (lf 11745222791)) (node (lf 131403384971431) (lf 7822194185559232315408) (lf 131403384971431) (lf 131403384971431)) (node (lf 8120967255) (lf 954857685445673004) (lf 8120967255) (lf 8120967255)) (node (lf 16980599019) (lf 1564732) (lf 16980599019) (lf 16980599019))) (node (node (lf 13745439023113) (lf 131954482479128) (lf 129755660517446) (lf 13745439023113)) (node (lf 11511308769138242404392) (lf 1134999473395925016) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1892581) (lf 864793391090106426) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 945864779774967878) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269911) (lf 107213927415852) (lf 1269911) (lf 1269911)) (node (lf 11953940565910645915652) (lf 8053850136) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742763) (lf 1080981566367072342) (lf 7315742763) (lf 7315742763)) (node (lf 3309861) (lf 828739301008506892) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 91268860657676) (lf 155653)) (node (lf 1826967) (lf 95668451147822) (lf 1826967) (lf 1826967)) (node (lf 12027736550504384708614) (lf 6346436651858344083484) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726059) (lf 1080983765390327898) (lf 15906726059) (lf 15906726059))) (node (node (lf 92918464454789) (lf 3359055) (lf 491556) (lf 92918464454789)) (node (lf 10920940896786378440740) (lf 117660831383638) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 102158438020456222074355730) (lf 8855211866882985787432) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 140753663541480) (lf 891794096455729172) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9346855575561) (lf 3416479) (lf 1062940778772856870) (lf 9346855575561)) (node (lf 1071961176664227982) (lf 783705506442493968) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8120868889) (lf 8855401020266358947884) (lf 8120868889) (lf 8120868889)) (node (lf 16846250203) (lf 1826884) (lf 16846250203) (lf 16846250203))) (node (node (lf 3825410069) (lf 138551552344088) (lf 134153975529546) (lf 3825410069)) (node (lf 106115288719529) (lf 927836086473162776) (lf 106115288719529) (lf 106115288719529)) (node (lf 1925351) (lf 9298113878533520130106) (lf 1925351) (lf 1925351)) (node (lf 8658034753) (lf 1062958370959122502) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1335435) (lf 3457327) (lf 990868890009960460) (lf 1335435)) (node (lf 12953329821) (lf 107214598504502) (lf 12953329821) (lf 12953329821)) (node (lf 50033081278475) (lf 7822203199355556839452) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175177963) (lf 860280996443275272) (lf 16175177963) (lf 16175177963))) (node (node (lf 11476787339) (lf 3473755) (lf 1062950674377408548) (lf 11476787339)) (node (lf 90068884478223274941366282) (lf 131954482544752) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1744981) (lf 864783495485456424) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 6375833636) (lf 16846315699) (lf 16846315699))) (node (node (lf 87970662154376) (lf 774708755769425936) (lf 134151828045866) (lf 87970662154376)) (node (lf 133603213598867) (lf 7822347307946563190800) (lf 133603213598867) (lf 133603213598867)) (node (lf 8191345281055680184474) (lf 864786794020339758) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852565098911132447113276) (lf 860288695843356722) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14698373275) (lf 1080953531236483100) (lf 990889780730888242) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 837769590141796376) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852630117) (lf 954868680561950784) (lf 7852630117) (lf 7852630117)) (node (lf 3178761) (lf 666607514057605128) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3391803) (lf 9932668948) (lf 9463472261)) (node (lf 1368103) (lf 954868685058244672) (lf 1368103) (lf 1368103)) (node (lf 14832722061) (lf 7822284264148849655836) (lf 14832722061) (lf 14832722061)) (node (lf 7584211023) (lf 122604942032908) (lf 7584211023) (lf 7584211023))) (node (node (lf 95118293049483) (lf 3506535) (lf 1062970465587003428) (lf 95118293049483)) (node (lf 1417261) (lf 1080943082922508304) (lf 1417261) (lf 1417261)) (node (lf 7852433429) (lf 92367030583336) (lf 7852433429) (lf 7852433429)) (node (lf 16980549861) (lf 12819152934) (lf 16980549861) (lf 16980549861))) (node (node (lf 7748434236364146507923) (lf 107213658325016) (lf 111063023042616) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 1080943083460100112) (lf 65424633159703) (lf 65424633159703)) (node (lf 14832853205) (lf 1135002771931267118) (lf 14832853205) (lf 14832853205)) (node (lf 1056879) (lf 1099000916973879352) (lf 1056879) (lf 1056879))) (node (node (lf 121506572230805) (lf 981877088682983464) (lf 5369266236) (lf 121506572230805)) (node (lf 516143) (lf 954868679756480536) (lf 516143) (lf 516143)) (node (lf 16577798375) (lf 954876378753957966) (lf 16577798375) (lf 16577798375)) (node (lf 3457297) (lf 93467615510536) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355835527) (lf 3547567) (lf 765703198936973348) (lf 13355835527)) (node (lf 6715398561535624495238) (lf 113262784872526) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 999912930287337614) (lf 8855419025868775440412) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 62129856946257) (lf 1098983321835044876) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5301739535) (lf 3539313) (lf 127554489745446) (lf 5301739535)) (node (lf 129753983303820) (lf 7084306408210998558736) (lf 129753983303820) (lf 129753983303820)) (node (lf 5839151127) (lf 7600923344060025405484) (lf 5839151127) (lf 5839151127)) (node (lf 8121131113) (lf 93464864194602) (lf 8121131113) (lf 8121131113))) (node (node (lf 1677910023) (lf 116559171977240) (lf 13288128580) (lf 1677910023)) (node (lf 1515577) (lf 774711497837576216) (lf 1515577) (lf 1515577)) (node (lf 1827031) (lf 954863184614424630) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 115461539381316) (lf 2056415) (lf 2056415))) (node (node (lf 778267) (lf 927836092177694764) (lf 9003002015344788996178) (lf 778267)) (node (lf 565315) (lf 1135023662652096536) (lf 565315) (lf 565315)) (node (lf 13282196226605860044840) (lf 9298140914424935563348) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3522845) (lf 990866690986770440) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155659) (lf 3457321) (lf 8707628891700623392780) (lf 155659)) (node (lf 1318945) (lf 837769597188259894) (lf 1318945) (lf 1318945)) (node (lf 15503909063) (lf 8043537106642709839900) (lf 15503909063) (lf 15503909063)) (node (lf 16846250155) (lf 1135039055815114848) (lf 16846250155) (lf 16846250155))) (node (node (lf 756683911430455428) (lf 3211601) (lf 655396) (lf 756683911430455428)) (node (lf 128105521160359) (lf 119859854442586) (lf 128105521160359) (lf 128105521160359)) (node (lf 133605361361107) (lf 783718702192640040) (lf 133605361361107) (lf 133605361361107)) (node (lf 7852679251) (lf 1062930883168428052) (lf 7852679251) (lf 7852679251))) (node (node (lf 10035172900632860393480) (lf 3539325) (lf 8707908129171172032550) (lf 10035172900632860393480)) (node (lf 11289920815357227327522) (lf 819734303461523472) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1549304248956256280) (lf 1080958476085887020) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2072701) (lf 1826896) (lf 2072701) (lf 2072701))) (node (node (lf 3959660571) (lf 819744752848519196) (lf 15838576720) (lf 3959660571)) (node (lf 33539064487979) (lf 94564442800152) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990891) (lf 981886981401952314) (lf 1990891) (lf 1990891)) (node (lf 17249050865) (lf 1099000918181838922) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 7158066364012550996100) (lf 3195187) (lf 1062926485121695756) (lf 7158066364012550996100)) (node (lf 303139) (lf 927843788759089210) (lf 303139) (lf 303139)) (node (lf 12175328519691862294538) (lf 7084369465202851627036) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 139104396091621) (lf 122604673859592) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13624500363) (lf 3318163) (lf 120952453562404) (lf 13624500363)) (node (lf 129204361732267) (lf 702640708586242064) (lf 129204361732267) (lf 129204361732267)) (node (lf 5704933397) (lf 927833890268758056) (lf 5704933397) (lf 5704933397)) (node (lf 68727597867109) (lf 122608834625572) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5570207763) (lf 927831143100301328) (lf 93463857627178) (lf 5570207763)) (node (lf 16443138197) (lf 8043735258429244735504) (lf 16443138197) (lf 16443138197)) (node (lf 1810525) (lf 927837188803641390) (lf 1810525) (lf 1810525)) (node (lf 139105067180253) (lf 1004413779524010034) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 18143888187405) (lf 1134996726765027356) (lf 990893079265771576) (lf 18143888187405)) (node (lf 33539064438813) (lf 963870381587218456) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852564517) (lf 963875879816708160) (lf 7852564517) (lf 7852564517)) (node (lf 3293449) (lf 9002677715489687502856) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3522875) (lf 127553281785876) (lf 1105927)) (node (lf 56628540203047) (lf 107215269396544) (lf 56628540203047) (lf 56628540203047)) (node (lf 14765605004) (lf 9298023790048298139676) (lf 14765605004) (lf 14765605004)) (node (lf 16175194347) (lf 14966423564) (lf 16175194347) (lf 16175194347))) (node (node (lf 95117487743109) (lf 3228009) (lf 1099008059235991588) (lf 95117487743109)) (node (lf 33538124898317) (lf 6346382602065745772560) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327135043605) (lf 7084333445201925619756) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 122606687060006) (lf 2023543) (lf 2023543))) (node (node (lf 10182981044251920580612) (lf 107213926793240) (lf 127555697705016) (lf 10182981044251920580612)) (node (lf 93696104730989123407757334) (lf 774704900767711256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832853149) (lf 837769594302578742) (lf 14832853149) (lf 14832853149)) (node (lf 1007711) (lf 122608834625596) (lf 1007711) (lf 1007711))) (node (node (lf 121506840682637) (lf 1080971124227833896) (lf 111056043720764) (lf 121506840682637)) (node (lf 1564847) (lf 105561169854488) (lf 1564847) (lf 1564847)) (node (lf 16040911015) (lf 981897974907617358) (lf 16040911015) (lf 16040911015)) (node (lf 3490067) (lf 9127362568) (lf 3490067) (lf 3490067)))) (node (node (node (lf 7305658333200028598407) (lf 3260741) (lf 91264834125860) (lf 7305658333200028598407)) (node (lf 8486322024707295297670) (lf 116559172075604) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 62128917192783) (lf 85769960816668) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225898279995991999184976) (lf 1004393986301149204) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5301985295) (lf 3342709) (lf 828753595465138214) (lf 5301985295)) (node (lf 1433647) (lf 8855193839290336739344) (lf 1433647) (lf 1433647)) (node (lf 999917328870719638) (lf 864785694508711980) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 113643749955258445950943288) (lf 945860936517435434) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5838921751) (lf 117660831105048) (lf 14764703812) (lf 5838921751)) (node (lf 31339772715033) (lf 864783491727163416) (lf 31339772715033) (lf 31339772715033)) (node (lf 843877) (lf 1135007169977778230) (lf 843877) (lf 843877)) (node (lf 2023615) (lf 129755190755396) (lf 2023615) (lf 2023615))) (node (node (lf 778255) (lf 981879287706239020) (lf 778255) (lf 778255)) (node (lf 1630403) (lf 117655797940248) (lf 1630403) (lf 1630403)) (node (lf 16175145189) (lf 1080980466855444564) (lf 16175145189) (lf 16175145189)) (node (lf 3473695) (lf 9002956938666584981512) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204357) (lf 3260715) (lf 9395896332) (lf 1204357)) (node (lf 6509830173) (lf 927841589735833654) (lf 6509830173) (lf 6509830173)) (node (lf 15637995657) (lf 7600833263271384809500) (lf 15637995657) (lf 15637995657)) (node (lf 68727060930667) (lf 120959097626716) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5033271307) (lf 3277139) (lf 15838576676) (lf 5033271307)) (node (lf 127555698237606) (lf 1135026965952036954) (lf 127555698237606) (lf 127555698237606)) (node (lf 120410953375891) (lf 9297978760649094119464) (lf 120410953375891) (lf 120410953375891)) (node (lf 7718199347) (lf 93464864047140) (lf 7718199347) (lf 7718199347))) (node (node (lf 10035389081661512712200) (lf 3506559) (lf 11408998442) (lf 10035389081661512712200)) (node (lf 12282388627) (lf 837748703581650960) (lf 12282388627) (lf 12282388627)) (node (lf 51133398212635) (lf 1135001672419835948) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727329366109) (lf 14967079004) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361555) (lf 927831143905607708) (lf 134154512400466) (lf 10537361555)) (node (lf 94905178124558541550600218) (lf 819750793317302296) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990819) (lf 1080966173204283450) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 1062972121699680338) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 81368424153108) (lf 2483101701)) (node (lf 1368227) (lf 981891933633462330) (lf 1368227) (lf 1368227)) (node (lf 15772377291) (lf 7084387479601361141788) (lf 15772377291) (lf 15772377291)) (node (lf 16175177901) (lf 909801897895477256) (lf 16175177901) (lf 16175177901))) (node (node (lf 15944059559941) (lf 3490145) (lf 127550328700964) (lf 15944059559941)) (node (lf 102816082649227) (lf 819734300642705424) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135158341) (lf 954855488033030184) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936103172250681428) (lf 122609640030244) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10403094675) (lf 89619862323216) (lf 11945869362) (lf 10403094675)) (node (lf 134152768077972) (lf 9298113855443775946768) (lf 134152768077972) (lf 134152768077972)) (node (lf 68725718605909) (lf 9298113871936450363438) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104664527069) (lf 1099000916571226162) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51131384569869) (lf 819747502097350696) (lf 990893079265837112) (lf 51131384569869)) (node (lf 68723839311917) (lf 1135007169977434136) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443613413) (lf 1080969471202164800) (lf 16443613413) (lf 16443613413)) (node (lf 3178765) (lf 74771354386440) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764803079) (lf 3326269) (lf 81368424349716) (lf 4764803079)) (node (lf 96218610196615) (lf 1135012670153392192) (lf 96218610196615) (lf 96218610196615)) (node (lf 1695823) (lf 7896161312436369653788) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 76972189843468) (lf 16040943823) (lf 16040943823))) (node (node (lf 11611021453) (lf 3244397) (lf 97867675353126) (lf 11611021453)) (node (lf 59927477723173) (lf 7822122127965194256400) (lf 59927477723173) (lf 59927477723173)) (node (lf 134705007206549) (lf 7084369473998944649260) (lf 134705007206549) (lf 134705007206549)) (node (lf 7986798647) (lf 1004418176765280294) (lf 7986798647) (lf 7986798647))) (node (node (lf 14295408787) (lf 102265520603160) (lf 13288128572) (lf 14295408787)) (node (lf 135802102669479) (lf 927827290380009496) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353181) (lf 8855301946572114755638) (lf 16980353181) (lf 16980353181)) (node (lf 115457138689183988937637950) (lf 120952655151164) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 990879889489084564) (lf 107213658980392) (lf 120952453726276) (lf 990879889489084564)) (node (lf 11806492703664705601568) (lf 113256140750872) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 9076870068535266164902) (lf 1080977168320561230) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293461) (lf 129751499767816) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9739988966106397196292) (lf 3211591) (lf 11408850980) (lf 9739988966106397196292)) (node (lf 57727112241189) (lf 116559172272212) (lf 57727112241189) (lf 57727112241189)) (node (lf 1513271053890756686) (lf 6420241649148895789096) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 13577380161132323209296) (lf 14966489108) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 13892722831) (lf 3424633) (lf 9002839861568947552294) (lf 13892722831)) (node (lf 11142328850567594852366) (lf 6862963493724590800912) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6510272597) (lf 927836089292013612) (lf 6510272597) (lf 6510272597)) (node (lf 8255332411) (lf 14966734898) (lf 8255332411) (lf 8255332411))) (node (node (lf 14429642887) (lf 6442999832) (lf 13288210502) (lf 14429642887)) (node (lf 66524816023593) (lf 92365419511832) (lf 66524816023593) (lf 66524816023593)) (node (lf 942183) (lf 7822284280641524072506) (lf 942183) (lf 942183)) (node (lf 9445859000902036996286) (lf 134155384815684) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319055) (lf 1080958479508570156) (lf 1319055) (lf 1319055)) (node (lf 1459212463387459588) (lf 119854821228568) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1925227) (lf 1080981565830070358) (lf 1925227) (lf 1925227)) (node (lf 3195173) (lf 81373255860236) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204359) (lf 3391789) (lf 134149814779916) (lf 1204359)) (node (lf 4362346513) (lf 107214598307894) (lf 4362346513) (lf 4362346513)) (node (lf 15570878600) (lf 8855211860285916020764) (lf 15570878600) (lf 15570878600)) (node (lf 68727060930605) (lf 105012487553032) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9597722763) (lf 3277145) (lf 101159633616932) (lf 9597722763)) (node (lf 1400875) (lf 13087211616) (lf 1400875) (lf 1400875)) (node (lf 8043744303020015894674) (lf 7822284270745919422504) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443662515) (lf 778276) (lf 16443662515) (lf 16443662515))) (node (node (lf 720655664502898824) (lf 89619861536784) (lf 115460130095146) (lf 720655664502898824)) (node (lf 16308920467) (lf 864770299735310352) (lf 16308920467) (lf 16308920467)) (node (lf 121510733439131) (lf 837765194645454894) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658419804) (lf 15838576735) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550627475) (lf 981874339434151964) (lf 129757942218856) (lf 12550627475)) (node (lf 855786745484361882) (lf 95663954444312) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7315726437) (lf 927847082797678656) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 630578717038575624) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3522871) (lf 747678906567671828) (lf 4630618117)) (node (lf 10773348923201055662114) (lf 102265521111098) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 120410416439435) (lf 8855274910680699322396) (lf 120410416439435) (lf 120410416439435)) (node (lf 16980484269) (lf 1062954524547579912) (lf 16980484269) (lf 16980484269))) (node (node (lf 9887652997285959254020) (lf 3228003) (lf 115454224498724) (lf 9887652997285959254020)) (node (lf 8633913991695816810658) (lf 954842291477086224) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 7852499029) (lf 981877084186689576) (lf 7852499029) (lf 7852499029)) (node (lf 139104664576213) (lf 129749620613156) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14161207443) (lf 107212852920344) (lf 129754318340146) (lf 14161207443)) (node (lf 31339772796967) (lf 981863891657768976) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555767837) (lf 8855419035764380090414) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609606910172) (lf 1004411580903374904) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 85837127663781805736280076) (lf 864783498371137576) (lf 9002956965054864048184) (lf 85837127663781805736280076)) (node (lf 11658900734477227884572) (lf 102261024309272) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7047274535) (lf 9298239982621621616704) (lf 7047274535) (lf 7047274535)) (node (lf 3326221) (lf 6272640657369000624136) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10134560903) (lf 3440961) (lf 1098959680724041748) (lf 10134560903)) (node (lf 127004935774343) (lf 113260637192270) (lf 127004935774343) (lf 127004935774343)) (node (lf 131405532717255) (lf 954848890963263516) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040714415) (lf 1004418175020449804) (lf 16040714415) (lf 16040714415))) (node (node (lf 11611119757) (lf 3408241) (lf 108862791794726) (lf 11611119757)) (node (lf 11068532865973856010252) (lf 6346436645261274316816) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1098999269653364884) (lf 7600896322462261133356) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577781975) (lf 1099000915765919782) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295408773) (lf 105557613084696) (lf 14764703804) (lf 14295408773)) (node (lf 9076653869361651925158) (lf 85768349646872) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778331) (lf 927841585239539766) (lf 778331) (lf 778331)) (node (lf 2105567) (lf 122608834625604) (lf 2105567) (lf 2105567))) (node (node (lf 270363) (lf 878301994438541356) (lf 1098999263142838340) (lf 270363)) (node (lf 1153027620231119008) (lf 981901273039798296) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 66528037642281) (lf 8855401042256591503444) (lf 66528037642281) (lf 66528037642281)) (node (lf 3375389) (lf 990866690986704904) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9740061028098951421956) (lf 3162443) (lf 990885382684229668) (lf 9740061028098951421956)) (node (lf 31338833158153) (lf 117660831187030) (lf 31338833158153) (lf 31338833158153)) (node (lf 1728595) (lf 7822194198753371848744) (lf 1728595) (lf 1728595)) (node (lf 1153054011731837160) (lf 81370236289044) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892706439) (lf 3187075) (lf 990883183661121574) (lf 13892706439)) (node (lf 131403384971407) (lf 774698307187736592) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510272537) (lf 8855392013067104190508) (lf 6510272537) (lf 6510272537)) (node (lf 16980599003) (lf 778300) (lf 16980599003) (lf 16980599003))) (node (node (lf 1677910037) (lf 8053350424) (lf 134153707094086) (lf 1677910037)) (node (lf 11511308765289750265880) (lf 783720896249823256) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1925349) (lf 9298023806540972556346) (lf 1925349) (lf 1925349)) (node (lf 8658067553) (lf 1004418178912763974) (lf 8658067553) (lf 8658067553))) (node (node (lf 1269903) (lf 1135001675037114412) (lf 1269903) (lf 1269903)) (node (lf 1630279) (lf 138546787385368) (lf 1630279) (lf 1630279)) (node (lf 7181262891) (lf 1135024762164019286) (lf 7181262891) (lf 7181262891)) (node (lf 3326245) (lf 76969840771084) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 286725) (lf 3326247) (lf 93467883945996) (lf 286725)) (node (lf 1564815) (lf 107214061436974) (lf 1564815) (lf 1564815)) (node (lf 14430101703) (lf 7084306414808068325404) (lf 14430101703) (lf 14430101703)) (node (lf 16040943819) (lf 9298239996915272777818) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731907717) (lf 3457359) (lf 557092) (lf 9731907717)) (node (lf 10920940896786378440712) (lf 1135024764781297750) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 120410953392339) (lf 774711502937882664) (lf 120410953392339) (lf 120410953392339)) (node (lf 140753663525096) (lf 1004411578487455764) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 44531361898509) (lf 3441021) (lf 8707773021182350671910) (lf 44531361898509)) (node (lf 8781505959233624260750) (lf 783705508053106704) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8120967193) (lf 963864886311043116) (lf 8120967193) (lf 8120967193)) (node (lf 16846250171) (lf 14966898758) (lf 16846250171) (lf 16846250171))) (node (node (lf 3825410057) (lf 756694358065217564) (lf 14093533264) (lf 3825410057)) (node (lf 12953526441) (lf 954857684640038936) (lf 12953526441) (lf 12953526441)) (node (lf 1990887) (lf 963872581281824826) (lf 1990887) (lf 1990887)) (node (lf 8657969249) (lf 1099000917913403462) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1597579) (lf 3506479) (lf 1062926485121630220) (lf 1597579)) (node (lf 12953329809) (lf 1135007172595253302) (lf 12953329809) (lf 12953329809)) (node (lf 12175328519692063694914) (lf 783712103512260636) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980484331) (lf 12818907144) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624270987) (lf 3490139) (lf 1098979471933243428) (lf 13624270987)) (node (lf 90068884532266470469812234) (lf 1135039058432458864) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6241820755) (lf 9298023796645367906344) (lf 6241820755) (lf 6241820755)) (node (lf 16309182643) (lf 14965768228) (lf 16309182643) (lf 16309182643))) (node (node (lf 1204243) (lf 819744752043212816) (lf 93463857561642) (lf 1204243)) (node (lf 8929061901273685835922) (lf 927820696129224720) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675162) (lf 7822347324439237607470) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792886373586534460) (lf 122607492366386) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8043618171440365453450) (lf 1080971123422527516) (lf 97861904138290) (lf 8043618171440365453450)) (node (lf 35738222026797) (lf 864791188308672536) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315693637) (lf 8855392024062220468288) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 81372987424776) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3440955) (lf 9932767252) (lf 10000343173)) (node (lf 30239724216359) (lf 954870336271843392) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906463885) (lf 864776896805077020) (lf 15906463885) (lf 15906463885)) (node (lf 7584210991) (lf 860280996711710732) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537246859) (lf 3539303) (lf 1098999263142838308) (lf 10537246859)) (node (lf 33538124898341) (lf 79172890460176) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327672045637) (lf 1134999473396383784) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980549845) (lf 14966636582) (lf 16980549845) (lf 16980549845))) (node (node (lf 1220629) (lf 94560953065496) (lf 12348686392) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 9298239956233342550032) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 139103053766869) (lf 1080959576134516782) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056863) (lf 12818350140) (lf 1056863) (lf 1056863))) (node (node (lf 121506572230797) (lf 92369916264488) (lf 120952453627964) (lf 121506572230797)) (node (lf 1581247) (lf 963875879145439256) (lf 1581247) (lf 1581247)) (node (lf 15638257863) (lf 9298113889528636407886) (lf 15638257863) (lf 15638257863)) (node (lf 3490065) (lf 97865662087176) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208417415) (lf 3178821) (lf 11140382756) (lf 11208417415)) (node (lf 8486322024707362447522) (lf 1135020366734786638) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1071978770998050958) (lf 981870488727535644) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 70926084186217) (lf 81370236092436) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3154239499) (lf 3178869) (lf 129753513033766) (lf 3154239499)) (node (lf 129753983303820) (lf 7600815242275805528080) (lf 129753983303820) (lf 129753983303820)) (node (lf 135804116164807) (lf 7822284272944942678060) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528306077753) (lf 105014769516586) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3691192343) (lf 116553870237720) (lf 13556596804) (lf 3691192343)) (node (lf 35737953558569) (lf 783718697226534936) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827023) (lf 981884780768084022) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 115455096930372) (lf 2056383) (lf 2056383))) (node (node (lf 188431) (lf 927848737165393964) (lf 188431) (lf 188431)) (node (lf 581699) (lf 981902372551442456) (lf 581699) (lf 581699)) (node (lf 13282196226605860028456) (lf 1080980466318442580) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3359007) (lf 1062924286098440200) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506473) (lf 101164465455116) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 878304194132918326) (lf 2214830105) (lf 2214830105)) (node (lf 14430036103) (lf 756690505747988508) (lf 14430036103) (lf 14430036103)) (node (lf 15772246187) (lf 138546787582048) (lf 15772246187) (lf 15772246187))) (node (node (lf 1138699) (lf 3244369) (lf 14093533220) (lf 1138699)) (node (lf 128104447402121) (lf 1080983768276009050) (lf 128104447402121) (lf 128104447402121)) (node (lf 120410819158163) (lf 7084369471799921393704) (lf 120410819158163) (lf 120410819158163)) (node (lf 7852679219) (lf 1062972117538930708) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035389073414974177288) (lf 3359103) (lf 9003056034351061729318) (lf 10035389073414974177288)) (node (lf 11289920813158002606098) (lf 819734305072136208) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1794139) (lf 94566053838892) (lf 1794139) (lf 1794139)) (node (lf 68727732084845) (lf 14094426194) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6107144219) (lf 878301993364799516) (lf 16375513168) (lf 6107144219)) (node (lf 32439015923739) (lf 1080958476085461016) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925315) (lf 9298140900131284402234) (lf 1925315) (lf 1925315)) (node (lf 17249050817) (lf 990907379560972370) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1089541) (lf 3227955) (lf 1098955282677530636) (lf 1089541)) (node (lf 319523) (lf 927848738104918074) (lf 319523) (lf 319523)) (node (lf 14698537163) (lf 7822239228152575868956) (lf 14698537163) (lf 14698537163)) (node (lf 16175177957) (lf 891817738707189768) (lf 16175177957) (lf 16175177957))) (node (node (lf 7453250302387237781643) (lf 3375457) (lf 127550328635428) (lf 7453250302387237781643)) (node (lf 102815948431499) (lf 756683904919994384) (lf 102815948431499) (lf 102815948431499)) (node (lf 51132995625029) (lf 9298086847040151207976) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867093) (lf 111057050353700) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5570453523) (lf 89619862126608) (lf 1062942977796112426) (lf 5570453523)) (node (lf 16443187349) (lf 954842292282884112) (lf 16443187349) (lf 16443187349)) (node (lf 53332555817045) (lf 9298086850338686091310) (lf 53332555817045) (lf 53332555817045)) (node (lf 141304224719085) (lf 122607492530226) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 33537050976269) (lf 1135014318951071772) (lf 1044936275599523896) (lf 33537050976269)) (node (lf 68723570860077) (lf 100062001020952) (lf 68723570860077) (lf 68723570860077)) (node (lf 6778560549) (lf 963875881427320896) (lf 6778560549) (lf 6778560549)) (node (lf 3326217) (lf 747672307484622856) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1006706695) (lf 3178813) (lf 129752305074196) (lf 1006706695)) (node (lf 88859811120682653817520134) (lf 1080969474624847936) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15839346828) (lf 7822347314543632957468) (lf 15839346828) (lf 15839346828)) (node (lf 16175194343) (lf 1004400582834143244) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731940485) (lf 3260777) (lf 93469628776486) (lf 9731940485)) (node (lf 59927477723179) (lf 6862891436130552741904) (lf 59927477723179) (lf 59927477723179)) (node (lf 134705007206611) (lf 783720899605282860) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121147479) (lf 122606687125542) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981046450943836164) (lf 95668450738200) (lf 129754720993336) (lf 10182981046450943836164)) (node (lf 101717107957927) (lf 819740897712504856) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053766813) (lf 7600923349557583544374) (lf 139103053766813) (lf 139103053766813)) (node (lf 974959) (lf 6375997500) (lf 974959) (lf 974959))) (node (node (lf 121506572181645) (lf 92367030124579) (lf 1098999263142838332) (lf 121506572181645)) (node (lf 1581121) (lf 1135012667535654936) (lf 1581121) (lf 1581121)) (node (lf 16577781959) (lf 1080977167783559246) (lf 16577781959) (lf 16577781959)) (node (lf 3178773) (lf 9127460872) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1122313) (lf 3293509) (lf 990883183660941348) (lf 1122313)) (node (lf 1384489) (lf 116561319559252) (lf 1384489) (lf 1384489)) (node (lf 53331750412305) (lf 1134992876326617116) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577380161132323242088) (lf 1004396185324437524) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731956875) (lf 3252619) (lf 828753596270444582) (lf 9731956875)) (node (lf 25841409253391) (lf 756683910288834576) (lf 25841409253391) (lf 25841409253391)) (node (lf 1108007568553951382) (lf 7822347323339725979692) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056315) (lf 1004418177033715754) (lf 2056315) (lf 2056315))) (node (node (lf 12282159251) (lf 119859854393368) (lf 15570108484) (lf 12282159251)) (node (lf 66524279136297) (lf 954855485616750616) (lf 66524279136297) (lf 66524279136297)) (node (lf 876645) (lf 1080963974181027894) (lf 876645) (lf 876645)) (node (lf 1958111) (lf 129749620613188) (lf 1958111) (lf 1958111))) (node (node (lf 86441664369572614215221262) (lf 981891932693938220) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1663171) (lf 1135024762163740696) (lf 1663171) (lf 1663171)) (node (lf 15638241449) (lf 1135023662652391508) (lf 15638241449) (lf 15638241449)) (node (lf 3490079) (lf 9003001974662858768392) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335429) (lf 3309867) (lf 120955675049996) (lf 1335429)) (node (lf 2214797329) (lf 927848737836482614) (lf 2214797329) (lf 2214797329)) (node (lf 1900742) (lf 7822194192156302082076) (lf 1900742) (lf 1900742)) (node (lf 62129722712109) (lf 630578720997998600) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 2885804043) (lf 3293523) (lf 16375513124) (lf 2885804043)) (node (lf 127554691580040) (lf 131952334995552) (lf 127554691580040) (lf 127554691580040)) (node (lf 133605092909203) (lf 837761896110571560) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577896691) (lf 122606955348004) (lf 16577896691) (lf 16577896691))) (node (node (lf 79724190736521) (lf 3539327) (lf 11409063978) (lf 79724190736521)) (node (lf 16308953267) (lf 9297996761853464100880) (lf 16308953267) (lf 16308953267)) (node (lf 104576584825608357357961242) (lf 7084369475098456277038) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366077) (lf 15570821224) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361547) (lf 927848736091652124) (lf 127558113624156) (lf 10537361547)) (node (lf 102816351084699) (lf 864786790262095896) (lf 102816351084699) (lf 102816351084699)) (node (lf 1597603) (lf 9298239979323086733370) (lf 1597603) (lf 1597603)) (node (lf 3187075) (lf 1098993770618060882) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3424567) (lf 990873288056274964) (lf 4630585349)) (node (lf 1400995) (lf 102265520914490) (lf 1400995) (lf 1400995)) (node (lf 14698504331) (lf 7600896313666168111132) (lf 14698504331) (lf 14698504331)) (node (lf 16980484325) (lf 105012487913480) (lf 16980484325) (lf 16980484325))) (node (node (lf 24740957921293) (lf 3514795) (lf 129749620391972) (lf 24740957921293)) (node (lf 129205167055019) (lf 837748699420622864) (lf 129205167055019) (lf 129205167055019)) (node (lf 46734814781461) (lf 9298113868637915480104) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724918087124272316500) (lf 120952655151140) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 12013707411) (lf 107212048367632) (lf 11945934898) (lf 12013707411)) (node (lf 16376021140) (lf 963849491537641488) (lf 16376021140) (lf 16376021140)) (node (lf 51133398294557) (lf 963865984212058158) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513900345131228) (lf 105015708975160) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 85835946946058649289785356) (lf 878301994170105896) (lf 1044936275599589432) (lf 85835946946058649289785356)) (node (lf 68723839311901) (lf 864793387331960856) (lf 68723839311901) (lf 68723839311901)) (node (lf 134156258181349) (lf 105561170116672) (lf 134156258181349) (lf 134156258181349)) (node (lf 3244301) (lf 74772159692808) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 1098959680723976212) (lf 2617368583)) (node (lf 127005338443943) (lf 954876383787122766) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535523139655) (lf 8043735265026314502172) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943791) (lf 909804096918732812) (lf 16040943791) (lf 16040943791))) (node (node (lf 95118293049477) (lf 3309933) (lf 101166210285606) (lf 95118293049477)) (node (lf 59926403915789) (lf 702640713149677584) (lf 59926403915789) (lf 59926403915789)) (node (lf 134155184283858) (lf 7600878308063751618604) (lf 134155184283858) (lf 134155184283858)) (node (lf 7986667575) (lf 1004423674323501094) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312389) (lf 107214866432024) (lf 13556596796) (lf 10537312389)) (node (lf 100617327796375) (lf 954848888546885656) (lf 100617327796375) (lf 100617327796375)) (node (lf 1135028616763703452) (lf 864791192066850870) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105595) (lf 127550328922172) (lf 2105595) (lf 2105595))) (node (node (lf 990879889489084556) (lf 1134999476013858856) (lf 134148203872324) (lf 990879889489084556)) (node (lf 11806492703664705568800) (lf 1080977167783411736) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1908841) (lf 9298239990318203011150) (lf 1908841) (lf 1908841)) (node (lf 3326229) (lf 134149546344456) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9740061023700435124228) (lf 3260743) (lf 93462515236900) (lf 9740061023700435124228)) (node (lf 31338833174537) (lf 116561319755860) (lf 31338833174537) (lf 31338833174537)) (node (lf 1513262256791076880) (lf 6715389554328785485864) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 13577380161132188991568) (lf 801722103908155412) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 11745222795) (lf 3449251) (lf 91264028999718) (lf 11745222795)) (node (lf 11142328850567594819598) (lf 7084324422609508073488) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8120885333) (lf 9298086849239174463532) (lf 8120885333) (lf 8120885333)) (node (lf 8255135803) (lf 12819300408) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429905047) (lf 13087014936) (lf 120959567364166) (lf 14429905047)) (node (lf 66524816023577) (lf 1080956277062172696) (lf 66524816023577) (lf 66524816023577)) (node (lf 942187) (lf 864793389479493690) (lf 942187) (lf 942187)) (node (lf 2105473) (lf 909835982755938374) (lf 2105473) (lf 2105473))) (node (node (lf 1564833) (lf 1080971124496269356) (lf 1564833) (lf 1564833)) (node (lf 1459221259480481796) (lf 1135026961187029016) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8255283307) (lf 117655798022230) (lf 8255283307) (lf 8255283307)) (node (lf 3227941) (lf 747674506507878412) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335431) (lf 3457325) (lf 828739301813977100) (lf 1335431)) (node (lf 6509830161) (lf 1080963977066709046) (lf 6509830161) (lf 6509830161)) (node (lf 15570878600) (lf 774704905868115996) (lf 15570878600) (lf 15570878600)) (node (lf 13429734148749317144620) (lf 74773166325768) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10403029131) (lf 3359067) (lf 101160438923300) (lf 10403029131)) (node (lf 32438747504683) (lf 138549404860512) (lf 32438747504683) (lf 32438747504683)) (node (lf 8929188018558074372242) (lf 7896071247040891846696) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 1826852) (lf 16577880275) (lf 16577880275))) (node (node (lf 79724123619464) (lf 107212047581200) (lf 120957688315946) (lf 79724123619464)) (node (lf 102816619585683) (lf 8855301925681393827856) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733373595) (lf 837765196256067630) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658419772) (lf 16376127604) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698111123) (lf 981891931620196380) (lf 134155988795496) (lf 14698111123)) (node (lf 1126004372998078634) (lf 1080959575597105176) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7852597349) (lf 8855365002464456196160) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 6272523563778688778248) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 3211577) (lf 93468420816916) (lf 2483200005)) (node (lf 88255274378863047984037892) (lf 1135009371618508858) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 129206509461643) (lf 837755300651417628) (lf 129206509461643) (lf 129206509461643)) (node (lf 9298240007368016167084) (lf 1062924286098661384) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 86321394720907) (lf 3309923) (lf 120952453726244) (lf 86321394720907)) (node (lf 8633859947400709554314) (lf 963849490866044944) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6241820693) (lf 981877085797302312) (lf 6241820693) (lf 6241820693)) (node (lf 16980549875) (lf 129757338239012) (lf 16980549875) (lf 16980549875))) (node (node (lf 12013756563) (lf 92361661374488) (lf 12348522552) (lf 12013756563)) (node (lf 30239992635415) (lf 9298140877041540218896) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057693) (lf 981880384332185646) (lf 68725987057693) (lf 68725987057693)) (node (lf 1139548161054703836) (lf 1004413779926663224) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 85837127663780156267462668) (lf 878307491728326696) (lf 8560280143281303289912) (lf 85837127663780156267462668)) (node (lf 532543) (lf 102262634922008) (lf 532543) (lf 532543)) (node (lf 6912794663) (lf 1135012667536113728) (lf 6912794663) (lf 6912794663)) (node (lf 3375377) (lf 91268592222216) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208302727) (lf 3473729) (lf 8117513229723985657876) (lf 11208302727)) (node (lf 100617059360903) (lf 113262784675918) (lf 100617059360903) (lf 100617059360903)) (node (lf 113813078204559) (lf 9298113862040845713436) (lf 113813078204559) (lf 113813078204559)) (node (lf 8855513644349823500462) (lf 1062954524816015372) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 6346382602072256233604) (lf 3457393) (lf 111061815083046) (lf 6346382602072256233604)) (node (lf 130303739125901) (lf 6420223621556246741008) (lf 130303739125901) (lf 130303739125901)) (node (lf 134155184283796) (lf 837764095133827116) (lf 134155184283796) (lf 134155184283796)) (node (lf 16577781943) (lf 12819185706) (lf 16577781943) (lf 16577781943))) (node (node (lf 954848892909928580) (lf 107215269134360) (lf 15570108476) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 1080949679992307736) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778327) (lf 927841586850152502) (lf 778327) (lf 778327)) (node (lf 2105535) (lf 111057050353732) (lf 2105535) (lf 2105535))) (node (node (lf 270351) (lf 837764099630121004) (lf 1062977062656868420) (lf 270351)) (node (lf 140750441922720) (lf 116554675683352) (lf 140750441922720) (lf 140750441922720)) (node (lf 13282196226605860044900) (lf 963886876543598676) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3391773) (lf 1044909887320457224) (lf 3391773) (lf 3391773)))) (node (node (node (lf 92918464454791) (lf 3195211) (lf 1062942977795899428) (lf 92918464454791)) (node (lf 57728185999397) (lf 1080981569252753494) (lf 57728185999397) (lf 57728185999397)) (node (lf 102158438020456222141603906) (lf 7895981175048344272936) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1153054011731837160) (lf 122605479100436) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892968591) (lf 3219847) (lf 1044926379994873894) (lf 13892968591)) (node (lf 855780147877691534) (lf 8855211853688846254096) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8120885273) (lf 954857687056285740) (lf 8120885273) (lf 8120885273)) (node (lf 16980598971) (lf 1826876) (lf 16980598971) (lf 16980598971))) (node (node (lf 1677910025) (lf 10939727896) (lf 13556645962) (lf 1677910025)) (node (lf 11511308769138242289688) (lf 819749693805658136) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1990885) (lf 7822347331036307374138) (lf 1990885) (lf 1990885)) (node (lf 8658067521) (lf 990900776048754758) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826971) (lf 1135014320024813612) (lf 1826971) (lf 1826971)) (node (lf 12027736550504854511682) (lf 131949449314328) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040960235) (lf 1080983764853325914) (lf 16040960235) (lf 16040960235)) (node (lf 3162407) (lf 76970377641996) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p36383 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12e48ec5301842a22e40dd87e590ca1f9297fc6ff073d4bf615b839e991f141428084f717d12e9e327864d0b3123d647b88f496d32e9c6478b6d06d62da2647c37706e2323a5d3c37906de0dd45d349bfa5fa25141bb89bea5fb0de41ba895ea5f717242f952f980be4bde023808ca5eb16642f986f903b5479683191dd096e4792975c3e50082053440183f8893f1a9c24f4d579aae4baa671cce3189630fc1d38c1ea5e71e343198738a5e3159436e840d09e146568b99051096e465224fc143093d4bbe5e68bbf074e2e42976c9d514a60dcc4c052d587de183c2cc4ce3a5aa33b41d48ce291831624010826a87430f241d048198bf6024c2bc82a51182215c40c4d579aae0dcc1b48c929aaf32941b68d56a5d72ecc5bc836717994ba609c84a0a5cf0064010808ca5cb4b6496e52e3808e057c970c01d01194b7e0d083a2a5bb017c13552db8ac6159424d52d98ba217343ba52d785520e7a187c233061d4b561d683b31af50b6616c8ff8a5a71bfc1d041db8f1a076a1eec78f07b94b461f8849ea59f16ec02a85e300f2461646887ad915a1eb28bed17d230a115c8c74893846a1724133482191262082966c0e305ed0e8e1e483a2a5970f2437f83a2a59306640eb52c78c1e02b41604305879a0c12962c3c7044a0f62961c3012583196c32b859887eb0f941fa52bf8462024c153481185a2204295ecb61158e02dc5c847b5a43e1ed290ed04103063f22906c77b0e413fbe1f485fd243a22f27f5c03d07f522f61188099054d0fee2d383fa9023169c2fd83e50462024c01e82a710220fea437c8ad10dd204e45687d4900721c43ebc8570fad1f167f58fef096a3f923b3c5d32419098e3b3876304c60c1a369c78f0e7905ae239821f0f0e156c32383c501c60e2c45788b3122223843f38821121e1f1446f92bb05ee044408986730cea0a742de8053012600c42fd859d054e205c40988ad11de1e7445e8803001e15e4127816b0da607bc3aa818b0dde0e8a95dc647078a038c17a48dd9206241446e52b981e6048295bc78f07bd0f563be83bf04420ed41ea52b58efe0f4a959c55b0f0e11cc2b552b1844e0f7a957c3e50b4e0fda956c09324a9232e2d288caa557487c3f952a987da159c2b28412a0a7061c0c190529057060c262814c824b23f4415411f824a07d408f52a783064112952c0f50239478e95285ad0b52478a952d0b70b4a42e2951d08704e6436a950c14309450d2e1e1834aa53f00dc1fb8075253b1e9c4345271877e49c294dc03707ed4a661f6806501fe104a94bc34f24194a5627a84fd17c90c8e016921306460d7a949c3bf0f0e49d493e885925232444410528f830640cc139903aa51b156c2b581b9251722c43efc9050fbd1be637d86f90b314a2611380f302454a1e84690e104e63f3a134c23504d1483611a920c87c30f1c1f052858b6617ca941c6fd0a9e1cf2940c18f0a3149fe3238674a4fb191c12382f688cf159c07f8466a4f71c042468526a4f3156c11092710ad649de43088b5916e22d293ac3c306ce49c2939c227024549c611083d683cf0f0c123864705ee079c1a6526f809204cc016526d8dee064c1c9526b87921c1c0edc64d0ee907660ec81f103b549a6266812b029d499e2d18240880b16fc02c8404a4cb47d403b92638fea1e9e47f87a6a4c3194c341525f85aa090a92ec06b0839496e37f8774a4b323543fb5257850247d292ac031021202ea929c79710cd490e116803b2485494609b802ca49f08b41638242a49b17ec168861ea497037c0e181c9041549261fb92478c42491643588d591de235291fc7170d71204691f88108f371e6c47486b8a4870b5c12152418dc205dc1af487d90fa48fe47e8866847f00f411882c90b5e08fa91ec5ab008213341fd523b897204b40a752398b5a090a91bc6e102ee13ba91ac14f0ff21f4e46c87d2a46721f447e87b4a4631944341522f83ea07cc182876906c148b63028599004e0b02915c653060948a62cc82c10e060c6c1d052278142037a343c5c9051a0d4c033826a8d031a043ad8686a44b17e431052238e0e0e7a910c5990cbe1a643ba4133826a04cc10544678cba119a83ec3cd06051d06167907c8e7f1cfc3ab8740900f159c23347a38f46201a43cc8ad10f1224e48888da90e723f443e47978f2e21ca003c007000a224a90fc8fd102121d643a887e91971c5c31048958f3622523ccc7991195224e1c6868f062120c63cd883090eb1e6443a4881910223bc449521d88561e7c40b48838ef619d2400c8ff10010bfe1e682fe8f3f1e7c44147ff91fa1ffa417c82f243723bc40952199166485e47087c4a42b05c40ba802ca42705cc0b7802c87bf0f1c1ef521181c6044a907c6830b621a12906c06b04d5482e2b1842f08cd482611283de83d707ac0f186f3072a1c8c903c84312222402902c3bf07a9021603f80850059480e80382d7224548067fc909523ff0b4483a51fd85ae40728fdc5030a0213d45f64b2b96662cbc27d8b2aa3f307cc0fd81d6a3ef07d40fe81d6a3eb08b411f475f8ebe1d5c0cc83a0a3e74584334915ea3e3018c033820aa3df12a425d905e9fe70f9426183f49f3747bc7cd8031006a3fca7cdd1ef1f4a00ec7cd51ef806600e401f8f9ca3db0b641679006a3d716542c98083011200b28f4c2cf05aa41d28f3c22107a5) (ReplayFast.packedGroup 6 0x242a9bac0ad08994dce2178528a6e34964310534d842a4d329acc0d304464d629b7c433015d4db62178466a6d7034c09041eb8de61c8c0f5890125220bd29b4c42f26cf06943848528a6cb101c2325363829206ea9b0c40708d21da4278467781aa0482338c6770e8a19c29afc21507fd4d76109935b8f1248129acc0f502414d5e3e38860a6ab03cc83e42dda40a0b749a9c81f10bd4d463c59204a69f18dc3618736a69b4acc94581bca69718c4918533581e64cd29a4c78b240a49de93b83fea68f039422c530b81ea4c2a9a2c8c70ce94c4e98983f2a6874c4c35d5341974e1a0a472c86311c94cfe3ca8866a67b13048a0533b87fe4ce645a88e2a66f22143df53358ca641f2999c65d20f94c1632582f6a32b4c148ca53319f9a13047eb532f82264a6c33a532d912a21b2986c6f10a2d4bf639188c511614bb695992e5a432044a96bc27b21254b3611283e0a587016c02e820aa56b16c42f952ad83de22ea94fc1110ce64a6e3e488e4a51b194423452818036023293cc5ab262d49d62d892faa4d3194433e5267880e13c2927c0e50225492e84385ab212d492631a9260a47f194c1805239909a22e2917c7210b4a1c8a0b5c3c902d548a611b9228a45b0124925481984622062191c3cb064548461f29248860708d418151e7879a4b0a7f9c23525c93fbe10a928c9aaf0f9494f4b69846a4c32415c033105526fe11b922c922f16b491f4915877e49e2489c3cd25f9076e37d81da922302647f7490f937e4bb216cc2d505b124161e292cc92070f3496b48ff96d2355a47ec3bf25690fee1f283fa91ef0f9494d48ef85a24ab2474c7910d0523862ae928091bf07dc91748d9807e48e245bc5ad249d22b61169266914f1e2c93a456b808249a211dc22d04750f5e1df83d685eb0f1417a42a784620a9a152c231054910ae10e921087ff156c2b543e787ce0ffa1a6c3c30699093e117824e84a308bc12842f7878a0bda1a4c3e908550d1e1e1834886230f0c1a342f3878a0bca120c22d048108f6116823c848708b4121423384660c42186c233061921961df91e687a70efc1e943d1877e0f421fbc3e507ed12060208ff287e70f941f943eb87d61202200c3e70801100e1f3840288ff0fac23f448587d6121228cc55d0a3111662b084588f9b21943e6409b90ca026a431c86510c52136432884c907b219441e482990ca20a23e4c8650f9107be45b81ee826322dc09847e3916e1f8a444c8b71111215e45b88a68f8f22dc3e347db916e1f6a007c857001d215642b88548ffb215c3fe47bd90ae1ef23d7c8570f5d1e76456879c8f7722b43dd4897915a225a463c8e111bd221e4708886904b2384412481f91c2207a406c8e110191fbe47b87ee8f6323dc3d848c5920a240a450c905114121164828844903b241440e47f192221fc23d9c9110f65227e488889e910b244444248439222210a41ac9111069230e46c88e891572364455489d91b22272428c8d910a1210646c8840911f23bc44747b791de1eda44dc8ff1135223647f888c907f23fc41f457991fa15e23cac8fd0f29224647e88908eab245c3aa48bf92261d5245dc9150ea91fc648787548b83231c2e047ef918617023f6c8c50b8115e645d85788fd722fc2bc41ef8fde07ba3f3c7ed03dd1f363f881ee8f971fac0f747b38fce07ba098c7cd02611ec63e5813081371ecc04d47a18f62026a007c7a1001d1e763ce800e8f2b1e54007525f845a169492f439387820e4a1cac3c10729145e2ae851688b7158422d442987d210a2216c3e90859109e1f4842689070fac24151ef898647ba97fc3c925fd0f761e383dca5bb08d496e52d5846e4b52969c3c925a54ba61f892e8a52f174c94b52b3843e4aca938c78b24e122f62fe88bca657089c95c426381f6098a950c6a7254148f61f2923ca48716a4921526d878249b2202c3e7080949ee2b1927aa4570f3491552238792488a180c3cd06010c1e1e6830688d7159c23542bb846e0aea15fc237057d0af611b82bc8a47158c291444187de1102232c56708c9118e2b3846288d3159c234435d87960d721b0c3cb06c10d8e1e5836289370fc424d43a587920e921cfc3c9073d0e761e4839c84d708d41354267846a099a136c23504d90b0611b82c089470fc4251449d87e21272132c23504c913ce2b284f289e3159427844ef8aca13ba1adc3cb06b50d7e1e5835ea4130f24904432784720c9a161c2370585104e1f6841289430fc425044eb8aca13aa276c56509d90f6e1e383da87b30f1c1ec530b8ca2482a295c5630a55149e2b185268a4b158c29245298ac614a296dc3ed26154b1e1f892da918308dc96345978b2e2302994c225256d48de2b29236a4830f2c9204687846a1a1a993d097099a421a992c12300c609a23ecc8f70fb10c0e132826b0b9a0c0a991c5c908394c8617f80fb01e602323f4c7e903dd4c7e0a7880390060fe23eac8ad0faa0532405c8f7101520de47b8836a63b194c33f531b80e63f2298cc0731f954c5e35b931587f24c4e43788eaa62304ac975530f844a0f7a986c063261209a2316c6230c5a166292ec05f24b94c2e03585d308254c2607d80f700590fe61f283f8a60f16240108268a02f412c8ae81af202d4c1625584c50982416224fc3f1093d40f626284c120794c0e1e680f3245547660c681ba8973)) (q (ReplayFast.packedGroup 6 0x2d042368b268e8b4f14a55932926b248a42aa93cd29621d14a6094bf296a52cca358b2116822cf4a5d8b14a9675304a5954bfa98236ec7058b451c0a087ca5f54c18cba03fc23454bf9c16351c9a88d95296750548fb881f015a11923a2d4b1279a184c0588447018e119c40f9415296636ec3a28b44a96752d4a358b2110362c52914d3c5295648a4a58d4b31a2548a691493c50c6e189c9e683ed2652184ca558409297e530415e94c90b3251ac6dd94b10e8951ae2398db71b2238041d3819328d5532654d8473154552c6058840b0aaa0fb42ca94b0a98f0b2474d536f832e03e49b754b1a98a47dca63802d032e4dba3a2c21d296211cc6a38d9501c61d12a63c15303b1531606c815703b1530e842901105924452928c1f523ee075406c9250a983102431b862707da1bfc0cc92d3282a08e440f94c10b314e2e1d3829f271552fe31b83ed0c4e102449a85990df252fca60c55501f210cc40386bf0eb61ceaa5fcb0726522c8440f9415162a0e9ca0752298c6e189c1f694ab079a520432e80ff08ce4ccc0cc83050866095c91454bd872a52e490254bb84424d4614f83a70dee064c9a883952973211442d54b78142207aa5acd4308e62c1aa59cd0f08e62c02a58cdb71c16343c6a1881b1b21207e30282be9037191c1d3829f05b6206c40f929110be0bd40ef935aa95f08849a853898dee4e229e6c54b27991d1614f83a705b6206c40f929110be0bd43a29204a95b155439e54ab8c7a52a606e82eaa94f066496954a5843a4aec3c4929110b20f5aa51d47f034a4e6c1d1546b9b22343c6a186f728d551b60c686f70a660e549c3d46d03794d3e2a886fd085e4dcc9a78523089607f42468627270e1192a50c0e5042211bc9f69219a4320442a11c787043e508aa4fc0fb04be0c123f3c7e70221527602280dea937121c277549980a6093aa43c65d290d525e17f820106c552563788722a92751b40dd4887910e22caa48c0dd03a1523e0bb84f0a90b11cca42548d907a1d520f5c29f03d54e0e3be9382a9174c241825483a906121c3b08526a9130fc41f78524a90f03fc182548588e252046e8546b853e4aeca358394a907121c29284ef086e4852a40c46711824ccaa3fc43728fb068c2945479885e51e2a3dc16d0dae4ab299bd337022551e63ab875b28ef14a4a3ac1fd100d363637986f11b1951ce1c283e128e31d643ad9458a8df4e440de546d8fc6212aa35c845104551a61228904a727063437993930379519e0249226a8cb4e4439054638092037a972c07325c95186155907ca8bb0e54a2e8518a8bf0f0442187b307260584184835ea8bb215c425545b83fa14a2a2bc25306020bfc3b49456a8b3094c182945784020d820c8c19107254cce07f9332a8ab02ec3de8870a8a721c41fb54518f3221a2a27c63511d151362038468a8971c1c15883a2a8170f24a055449808e4b0c0165447880e118aa22c04728874b0c046544183fa048aa1fc3b3285550f63078806a6e71bf49b944e590ae063c37881ef09ca145aa1dc40b08c950e63b3841ea69308849a4539b857e0aec307939aa86f102c23446fb8df60b02a1ac407082d50ce460844aa86305240dc542f914222c2a16c073022550ae90281bd28531f8c430542781ca0442a12d3bb07f1508e32280e5253d4fae8c682d521194f9e9f582a907be07c40fa93e6a8431d8c9ce541f84be0c7c016541d8f224ac2042c195032e02129f0c18d27c1506e0ca8197005950660ce820aa7c30ec49f05417844e4ada3f3d2170fcd50560cc92caa803191c071888b110a1f2441488db2576500408854138eb21d8439e54118efe0eac9d2540f853e4452a06c6d90ee9502e38183a128131a843ba5407844a50163c883dea807192c17a52c9844a4b22a00c2d10ce54ffe2f193fd8f321fd23f5c75b06091e7e3cf87eaa7f7183416153f98e0e0e8a9fbc4870a4e1d8427753f581c6191c94f53f3831a0ea40de53f1876e1dfc9024649876219229f7c0e302214fb629f877d07fd4fae15487570eb60e8c0fe939ca7d322cc4639217115e4a44071864724fe241413d8112a7cf4e749f2c76307454f8e0c693e18de60e529efc60505794f763bf93d8a7b71e4434253d9a40a4f5e39193d5918a216a9e9c78d26954f462f88420a79f034c9c753cd8dfa4f2e0cd937282b303640ac81d2a5fb1e1c97e92b2a793108c22c53b9816e4ee29e3c2ff060a195c16053c58c624e529e1d08d278316bc9dfc043277b0fcc12093bb8ffa21c29dcc0e3053e044495d93b7a5221efa9dad21306c14ece076845aa76314fc91753af8e1214aa9d6c08b251148be10a8473016e4acc9a688b303c6485c08840cd819a030401646d58c6a1a02324c6f3031a0f0429f877d042a156c45788b110861f7c4628395072606ec0de87230e4248bc04985fb0d1e04ac30f88d3243e04942bc82a5061e1b5432487f0a75711cc9a453478c8a4d1a9d4c42308a14e9e07193a5a40a4d5c08853a18e064e829d1c0f102454e860ce832507494e7e079939d855241f29cdc1a50a514e663ef87e8a72f18d49cac5f10d014e4e39193918fca24329c7c08b023d4e3607a8122a717064c37b8394a713064c28c5387881216629c2c05f04d14e0e97e83fea7031724134537f833614a29bec1fd02394dee0c7853926f31bc428c537790ae) (q (ReplayFast.packedGroup 6 0x10ca9688ad1cb2129425b84c9099a3e5c7c785b30d3a0cac3658f410e1a1cd413882411ea23e443fb82d511aa18842fa85fb24b23bb272ccee3277e39644564ee387960f1c1c4804304de4ef2762c05304e653c2732c0432a3d3946093957291db3c0419488ad0086394447687fd048239661388ef69ca3010c194832d2a5a22b47628e591cca394425a8f1e9d8b0ca4ab4858d065a54b41848f0f1d8a49647928f370dd23b8a79bd4250dd23cda5cac36b06ee2e52a12c043284a22da792c043115a3c7c792525987920f34aab4ec5aa5a0cb47878043115a3b1478fc27127793c3e78f84b51e1d3b1619495690d120c2479286b7065254b41848f25096a3d0271ec6e70d6d38ce7198f009c6f1a2435b4e33808622b413a951c9c5f0f241e686052aad389692c861e9c3b01dc8c285e0915b22b470e8e4b1d8a0b14aa08e9b05923b7a70ed5851d3638742d182432b0a3a6c70e85a30ff621bc1fb8f00915b3c0445695851d3638742d18e250502540cac04e25915a561474d8e1d0b463b1471291f504de54447134e259d3638742d1951a915b56147628f01115a54441378e9b1c3a168ca8e48adab0a3c0476282c52a823a6c70e85a32a8a0fdc4338873115a38bc71282cb1c7a111c7198e37013217f422b8348915b21c43fe95851d36387414088acab0b3a6c0218f00ab0706140a655819d3600d41fb557f8b76178243ac875069155f647f8ef69c3b387478b557b8d364b42abcc12d02993d0e0c394f29e4b3d0c1968f24aaef0f241e6956e9c3b3c0474d85af07963b141e68893051e3874137951e9c3b010c01b8e1caaeb16341615573825a0f241e5952d064e1a747cb5571a53a0fe2ab7c2eb05c21814161556daa3647d2ab5c7af00f133561b8837719a955061e483cb079a0af4aa082ba8f9720dc3e5556987920f2cab3c137064d5596a8688211209558e34d95618b6a1cd4365555f899a4c42aaec05500f1556e34d813909a64b42aacc055030201e2aabc0a1058555562c2826caaa7183c05682c2a7fb4ff42f055518bfa0d22aa7c5071be14ffe2d193ff1159553627f8507166d552e59c8ac709fa2d02931d26323e94b3e2cf86e5259d55262b080ed03dd551e55a836b157155161e583cd2a87174c035826caa83161400d826caa7f1b9435b553d8b5e010ca985429a85206eaa9dc18700f154e62d18043095254dea128242aa6b02642fe842caa671b9426286b6aa63546c12146b38ff2230c3594d179a2e0dc45cb552f8d361b2aa96c3c9079654ae0a186a7064d5486a9080ba9aab36ec1b88d54aa530f241e69518aa4f33b41b48cdaaa4b0f241e693deaa47024c05e55218f6e1fdaa8fd51b04815476456951b8ff621bc1fb551981420aeaa8bc695025e0faaa8ac2430d6e230c3fc55138d364ba2a88c3cb079a543e02f8264aa1b191c339550b87821bcc3f8549183ea07f4a485509906a2162a83c789274b08749d2550580860fcca81d3bb23e9540611b8235060153fe24b84f2a8131a94a0454fd8de61c8aa30c02d26125182a7dc03f047553e683e8305055a095c2cc54f783ea201aa7ac0d30446075aa79c03504fa16b4a78c07929df498c12054ed80a600dc03c929d07e953ae0d287090a4d53a607780f10059539e9ab83d6872706343798392a9cb18f439e54e38dbe0d8aa70c77d0a620ffaa6fc21f08de509aa6ec305278e1d6c90453c587720a7c9f1532b844e03cc99593c52511536e29f81bca9b31aac19b54d788da2e1265bc53f196d535613e9092a9a716bc1fc5387831a0ec49c3539387624e4a9c3d38727c553467e4914d0502420a995c2272656533e1c083d8a99b141c27e8dfca993484c016831506bd4eb6182875b07bd4cae9d6932b014208dc079822707be1d5c3ad83050b2e4a24022805f25ba00b42c294c905820674a65c3190741532606a932aa4df028411b926ea97f1b441b886eca97714e429b8deaa8db0854a3654b586e2059c368834ca967406416b90929a17403c16b9082984313fc2828dda98333064685853318413066298853f183152160bb84f2a8d714c45b154378de24e0a8fed09723fa4682a0ac141027a082a9e6c48709d54f1683e82ff0eb6196c1f0838707024b729a8c3c90332082a928c0fd0ca250da914c199074538160cd84350a5136563ab87030e0e483c2cc4b3d9b8a11bc59947458f0e187437885310e4506560ca8b3d08e648a43a285550e7e1b1c5998503158d2cf659e93c524522c9c2aa8745153a2a6c6ca86ff03324b4c39e873f0d3a1d6c2348807081210c436285989b2b52ac9148195168252149e29229164e4f34a5594b1032a2d04a5d946a967b06549e29229164e4f34a5594b103ea03e407e80ff296a191c59e94c908e62a746ca94b328d536560fe85551c092cf60fa81fd01c2155449a8937167a365458a8e05a4a24b4a6cac29f05ea208c422938b29662c820cad3c524522c9c2aa8aa3154a06540fe81f501f203f48fb81d501b2054c0164195a78a48a45938b450aaa52aca58874508a64f347028aa51546031c06c8d952982102c016819529020c649694d959c16087c6a3943d282a36549a88dbb29770894a59c38707b948a69ac9228a87b0afc32a943c8e8b1d1491453cf81a6047a914d3c5279e2c9e5938e0b168a11bc6ea4b27964e11cc2388dd0964f) (ReplayFast.packedGroup 6 0x3d4105496d846a0fb42e986f892d725ac4b6859895072a0c27e8a9a9bef156c2af8df6a3f747ec5fd91fb09f237daae8c6550b31573e071847324324acaa1fc2150f1650fa48ac78b1229573607284710c8a116aae4c69d0d9556b605082c08cef03d41138676ab571914ac655a3831e568aad3c2150375568e10a81bca7e7084c9f9558186d60da45fd55598d1e0c3aaa6c4e32a2d4ff6096812b1e6148d634d84a29d7300fc91a82409c930b2c7244c5798ae3162604cc0908da303a6e1ceb903663a9a598cdc31bce11bc59852c79d960ff42eb8416a54300ccaac4ed78aca159cad645158aca159c28a4ecb9d963c1a766d3fd04813b2e2b3856525b63b1a719c12d1c6516ee2dd85bd1dae3b2cac195a72b461b942b68575262d3b2e76b8ecb0b7616f42b685750b7215942b18ecd2b960fc495095c70d3656acad384a30082049c00e83f925d64aa443381831da238c47958125258d54e63d387d0a7c700fc0a652c7aa9a5722766ced70b7616f42b685750aca159cad392c727c61354ad5812d00824bac1fc886710e222443eb83eb029e13f427f86c72b46383ca9c83b91e9a4b6c76653e3a58e11f4765832f09b14b1ead38ed71d964b1c2b6812d27c64baa963c32f1ce93b5e2dd85bd094a3b5cac192c72b9a572a76bc5bb0b7a12ac25e84c52b963b5cad88e749d9716ec2de95812b963b2cae6c4a92b4d3b2e2de85bb1d96568c13f856d277e569aac0d5cd2b4639d42de85bb1d961bac2b685752b8e5604ac195a7094a4c5aae6c5bd0b763b2c37585650ac6159c0c289812b9a04b409595cb25423cac96d8ec8ab9b16ec2de8ecb030a1bac5fd856517da13d42b692eb2b4d572e2b285671daa4b6c7be4e238aca159c71892db1c454c5e02193169d9715942b38f3d25b63b2aae4c28b25b956be22484d6ab4715942b395ae900339d4add8f1b2b8e200475a8e45088e11247588eab1d72168425795a307e5571605082be90035724ae595c51cea3c6c2d195c72b4e3da4767832f1e760cb47948695025e0cf4187882d106220043fc824f00020902ae5c5670aca4b6c20b55c9ab8a3c6c2d18e64ab8f134cac055c59cea3c6c13f832f1df13a262b185670146110273cce892ad239e2ae1cf91082d232646495c18f2e1012703ce0718e156fe26792c6ab7b1f943aa4e079c0e14cc7064ef385ae0b2477955bb9d3e00ec78d85a31e0a0fdc43887fd1dfe0b4c28855b9825e08caadbc4571b95177e2ef8868ab6b06a43868556a4af168c92b55b38c0a0b02ad8c4d12b0156be2de85bb2b5b3a4c96d8eacab5715942b385bd0b7639b496d8e86ab531b943758f44ab4f15942b385bd0b76145676792db1eb9144e28a85132559560e2b285671dba4b6c7c34f818aca158cac14ed78aca159c2de85bb1dae4b6c7c05453807a02f43de9452ab4b181431f45118b4600ec12144838a22120a2efc7990bbd568e28888671122120c1968ea09cbb0fd472e8870ab332254acc53e3a7c615946ef84fd1bd14f8e2b28c218a0e30826e5c0590b7e100a451c5071b95015e34787d70b560f942b5812b0d721adc107818f0d2608cc18785390a2e0ec40b388a3115220dc42687cd296a015c9f1554f8aca158c27f954eab431a3c35c479b8f3621b2acfc0b1089948462d39210ab3b158c2b3959b815a183c220559990da0fd2075c01b01bd03a607480eb0f291ac646186b0812f12d404b55978aca158cab4559584e653b2ac9c35f06c20c5c5fbc25b0b312d6e5ad959317e214fc5fb55938a6614e45fe55918b564baa9dec481277a21c2a01c0ed2805562eac583fe9137226c434558f8f12191410e8471268b4d141eb558d8f0e11cc959958ba67219d2ac4c78907a14d169a2885eab0f4f54390558588e23722ac1c139094556062b285632ae54b1e34d92c6aae704e424e4e5d8fae053a727ce5d1c9e55a61f892a0aa9b0cec187554b8c061132aa2c77d0e4d315e62f853118ad54de38481a5074554ce1db83b1176d4f663bf86f127b11a4e34986f3046551ae11a829496b72d6ca358b5ca4b71e3492d5451a8a21782a98c6eb04f2178a9bec1f126f954b6aa6954aaa3f167ca99551d8b9250aa44bc2d711b11ee63e987b89067225c419551b85a6090aa81c6fd0a45024604881eea9e3025405d5499812a17e41a454858bf60b4495f542b869e09aaa12c6ff0e7150462de9498a77b1f5c0a653718ec21d6498ac6c50e71496605580ad07453e5e37094849f23104c03084209f1f00fc1c6812b054e205490f88310fe608cc2b882429ee74cb41fc4f6d8a364ba27b2c04329a53d461d886b89e8f4dc41204f41842650aa241c12f09053ce62d7804304853bb62d78e5f808654da241c6950905391e7238efa9ca7552445d4e479d363bb472980430b5e54c416282c705aa391ca928e5e9ddb3a6c7768f009e6f060c03c4f25801a08ca776c0430b5e3bb478fc7fb1e2f21bc787c5af00860fda776c243058a0b1ca948ede9dcf17ec3104ee390c623ea6c7cd8f1b2614cc6204e818f0a0f5a738c61305c5025e98a86b880af08bc04b8057001d39662be8e518b1a1b2a717c21d282123b674d952d115a23b42d785ad0b52394c7b28f731eda0cac1968e2f1e723d1c7408ee704e200fc72882c729f61fec4098e33895a560a476cf0111da38cc7258e711e2e)))) (q (q (ReplayFast.packedGroup 6 0x5c4e06a811eae23169cb0d56cb8b125b2ab85c7710ec61dbc3ad970aae1f027c04e820aae1b182415f570ba5b209b2b84d6bf0b315c1e27d8bdaae0b07f4293570386264b4cb80c1fb06bd5bfe1f884d6adfb51cc26d564987e25922b7dc17728e60d8ab7cc02302bd074e0ad80d3044657dc0e9544183e25102b7bc1fd07495bd628385051b495bce2a28522ade35afc50856d183e65b42b77d20729f95bb60b08362a4f7069493d56eb8a8a53aab74c3872c415b9e30482bca4f7151493d56e58d7e1d8c3ad873908921ceab71c5450a4d2eb627d8bacadc30c6cb0b4a1392be0dc45095497846e08d411c94968caf195c32d876907e251cc960823506c55b7e18b96d4adbb124c35456db8b0e163432f56d983e613bab6bc69d25a55b561af835d02e609a257ac39f15ea0e82b69c1a1057d5b461008120ad9f122427756a9833649eab4cc1f107bd33feb4c8b9119fe343ab4cd6992d5233eab66c20102455b2e2c7865ea95b1d8c3ad94acad9312342178522ad8f17fc31f56c583325b0e18983a0ad83154c0ec56bf846a08e41ae56bd8c125712b5dc7630eb6154439d56b98ec61d6c39c56b7aa161bcc1d889010e415ad62e185f2ad67101cb4b55d18cb25742b58c31b07415abe3b1876909121b0435456ad8092057aa93c3f107da13aa66accd52a4d51ce11c83f10d4e166246fc38528e6094c46f4077870e0f82027c04f00ed5aae1c383daad535a6467f8b86ad4f25244a68598ad4b27e44fd859893e727c44f98598ad470c5c1af56a1a46e0e22190c32107415a76b4b8489082a5a74277569f882601a41b1569d83e6048ab0ac237046a5852b4dd21509e15a66282850117195a5e24484eaad2b122491b569383361282b48c6af0e415a3e2a58528ace713c4b3984eaad1b029415f568b8a5607ec27956898de2063c3909391a72206eab43c3b718355a162f69680a64b4e1499256838a9e4dfab40c62f0d0159fe1899240acfb05dc1b15625ac4a4f1a980d30107fd2be62398af8acf7094c14a4af988da2be2b3cc4fd19754dae111936aacef0c4c19b567586ee0da46b7567382e21282b38c25307060a52b37c31325a559b618992d32cd707ec1b1434b82ce0d2a968c5290a46067c96852778f1649dc4324ddd89fa37728c2c055230a55fab34c0cf242533fe281850719fd599e203865eaccb1b242db5663827e082a387c70f0fe159860d2819d0941597e0bb8360acbb010c120556d808655b2b18d6311a0d596e10983b711f95966450885aacaf11b4641565584460482b29c18f28de5252a77c03500a60706a778076837f06fc0ee81c0ab7b156cade94daaca31344277482b825620aab27c4cd1dd9588e96d929905fd37ee7058bff09fa37ea95cd2b92c452bb627792da95cf2bb4573964d88da2baab25c06704d5588eb118120ac93122c016563fac7e2ffc6f685031c15591e5e68db70a0636a2b22c1a50749590e0358268ac5b019cb16564180a6586ab12c0f72c4954263c282192a11367e6cf846f1b6958feb1f8bf90a022f82b1fc5070a0a379ab1ec5452c77121c26b56398a0e3432b1bc6d102ce4ab2b1ac05f00ba0d8a075c01101d558ce5c684fb171158c628384ff1a05341e5c88d0f09fa341ab17c7ad102d58b61a9826aac5700dc9085509a96a54241e9562986d62dfa7dac0331f69589e1b8837918ed589605082fe8237080408d562381ea197a8c2d18500ed588611383e0ac3f008c06f47378aa21cda63fcc8316ca13f463f561d86520742b0dc0372c3533ce2378cf2ac3701dcb0cd29d11ed585e0cc83a0ac2b03cc17f466d9166231c336561381e658461118122ac1f088c0e8560da8a20fda581c57d0af62c0ab05cca70772301a006c14f001a02f2b04c12b2ab1581e6448c05076e31e2581c2fb04d2006c15f4af581520afa566cacd15ea0ec458153158ec61d6c98a56058afe15ec1a7942b003a0c9aa30d50128c153e696094f89b2b1d8c6ca541f8472507a40cc2d110310c8e2c98322abdf1b64af74e3d8b3e38f2b01c5a1277d580601e83f6a86f14c4a1b55058b5e5412ab2c6472ac952cea59919ca84711c4a1154db842a536aa51c70929454e9e10e93a69fe754447f955ff898257caaefc5c32bbd47ee64791faab9f087cae755a38a66568aafec03f0481496e1e4925a912f08b444b5549878a5522a5dc533297505662a98158a7630ee49d853ab843e4eaa93ec3c524f90a9616882a4abf71e441f055db82e6576a9aec3b326b9495e01a9256a82309eca0854ff8db253fa1c9c3b1072538162a68e04a7e3084c9f853ed842a4fb29b9c54b26e54f2e2a693ca92271c1c4894feb87ca3faa46cc22d11b1079e1b786d103cd21963c58864a96f0b7ca5b551389a6544aafcc0f525193b6e9638edaabef07c40fe8120abeb57d4afb8a3f075226b2afbc3ab076e2642afaca2b14aa0ec44c942a5812617ec15255f38b560fe2af8d3c7057557be2ca8593242a00b420784f0abdb10cc07c8464a91f1b84a4755eb8b8617143ba52fd8a7e4bf2af3c5492bcd0d2e368834aabd3028404e907c910f0ffc443845aabcf121caf2c19b0a4d578e3b487630d522e9aaf0c4410895577e2ff85b10b3157762a9854d09410196032820aabb709641b055d9a9a2535614194d4abaf0ca40ea55d5915a09cc71355d38ace) (ReplayFast.packedGroup 6 0x4252477d65718f51ed647787b5054930ee61d8d76afc72394bb857e19946303c1d98c82ad771b1cb5d57dfa6b64ce64729338aaa30264aa857dd99c233aa801c2d3058e400abedc0172e353e7e1638f9e9fdb131c2578fecafb3089c1ee5343a6860fdabebccfd19f611b467757d3846e0b8abe4d7c907115eae2d590caae3f0cacb8f82e2a60f5f4c40d96cd282e040c3b493072fae5eac1b088fe9f7f09f47df57d7a60e5f4c40d96cd282e5f563b496b92f730cacbce530790365ee4be98653046a4c1c87757d38c625ee2be8c12d096e4baa910c5cd05c60bec9839220af9f3bb47e657cd86725e0419957cb86725f261a78336af8f16b48d057c584ee419abe1c5a70b4243228efc5a30b5216bc8ef573f858e5cfabe0c5cd04d15ee6bdc881b2d6a1082bdfc27527fd492e92585ad0b5e45cabdec4e90a5553be13994eeaf7736942368d9aaf7318dc98a57b7a2e6131482257b580921344b9457b1a5ae3f4cbd88fb0a5af5ed496b9066af6b0a0413990e4af673f4c13f8fb0af630a0413a8fbeaf5f1a3435c57ad90fa0d22bd5d14f21ae3f248418a7584e629d2bd4d0d71f9209cc84157a7a31a0b2c88d57a585020702bd1d12122be0b1c84957a186665e761b18388ae3700a411c815f066d41b6362906ca1df1d8c3ad8739262a41b635f8ba69fb30ea4b8d4fc18f0e562a7dbcfd920da3f047db506d84ee09f48364fd9a1de427c1398fd89f8309c47e0481b8116206c08f4a6ba3f629aabcac36b17515dee30482bd2ef6166253ac05314e9206e045881b2e72030cbca979d2f3f0becb86579590365ce414b979f2f2a0a4abcfc81b2e725af4bcec7372f375cec67f57998bf2446253ac5a9038300d40e04a6b94ea29b427d8a6aacc708e4b3157978082133493c579581e6030c40d87630eb60a349e3944125a65e4e1958738af231a9cb80578f807e3ea2bc6c5a904815e2e2d391e29aef35dc62347378ec61d6c3638736af13423416b9014af0f5df467f573ba2465ceabc2c6c50b6d5df6849912105964672bb5d1170596421a891d1e922460b1c84a573f81323e3ab8bd76b2e2d5cee88a91610596421266accd5170535de6bb83ad19d15c6e0c68f409a9f0dc46a7562999aa58a45c856f5862e5742619d73f1865591eb2396f52e755c5eb8d9716a04f409c89582c921615db6a0a849c99c3338460e83a718795cfe1bb973eaebb0884ac0c21912e53666ac0975d06ee2eba509ca131b31417e82f84b520b55b960c785332b4d206e40d96150c6e022c08f976d2dca4b02b98c55102be0ce240dc63101165b2c40d96db2e62577c210481b8bfe18c4b6586370116047c22380f508ca599c31e977d089251043b1852901621d6cb74861323f65e1401485950946206c36384d69037206c5225785adca5742b20c5af2c815e0e3c483d6aef336b427f8bc8ae775de45e44a13ae760ddc50953398f1219ca338d3390ce15e0609b815eaeff4a4417b577dada65dec11c95d0aef70c6cb6957798a022f12bbbc34d2ea60bcabbac20f28615dce1bb836b12a1564e463866e9877564c61d83a718355dc63c4866e9bbf377c27e8be2ae0f10bc23256698f1219bc472935a99c30ecc1d48ce0ab270ecc1d48cde991f30846478bf7ae0e2f7a538c0c32cd1280e1c196bf2b2527a61c196bf02ee597cb518bf6903727a45388a03103628c2b69d2ff2da64b4abb7c529094510761f6841caedb0fb420c576bae3608641098b5caed35da41d583b718755da66c983a918dd5d9e0a184daa7231bcc0c69390aecb02c417057638de2063c29c8516a7234e443914c3398660da45b0576185520b8abafc7630eb61ce498a86bf258148e69f6923927c15d76ac08d6a9a9b2efc1b48d4cae7303541754d99ae72260261fcd9907560edc61f4d9998e60ea46cc56678b96599abadcacf16455cce3b8876f0c120b0cb9980a504155c5631a9714aeb308dc170424f80b2093aa2fd45f115d5d5e1a7829aad83056c0ec536382b65b02588c54126c52b3e5678ad107622c42b77d6ef27c15d5635f8336aea7209441c4acf87560edc567575186620ccc360815e8c7318e42cc5663acc600b2ba7c63d0da55d3631e85510da55c060a184a0aadb0c4cb8083a0aa8f16bcab64b0bae9a551c1bb837116155d365908ac706d22c3a443c77d110d48863b887630ede1d6c3b482e30e7208dc35f95d10c124882931d26300f15d2e2a284a309b55ace3b496b32ba15d2617183df014207c4b8f4d3989fa34e2ba3c50709fe34daba2c13909ad5d0e205806cab731a3cadc574182a60742b45c7630ed25a2ab9fcb5306d62d3ab9ecbb706d62e92b9dca1306d6254ab9cca5306d22892b0ec1992c3a0e82b9bc3170665598e3b8876f0276598ab9ac35f05160d8ab99c0a92e315cc62c585910cbd5cbe3c283d2ad970fb4b65572d988e35dc1d88db8ae5304e40af431182ce0c426fdcdfb2e565ca45fc572b8a0e13fc6fa572989f62faab93c5cb08255b2e1f796cb2e4b03d423257238f061e146da572181e201b2b8fc76307425c62932c03524c959d65d8836b17953556b3a8d54ae3b16a4ab6571b8442085410d8b52abb7576ca6457198c120b0a08dc1f3023536f66de8c49076235e2191d5db06455a6ea93969aad9b07ccb6657179792083c62356fd8d3a5bf2b8ac23705c9)) (q (ReplayFast.packedGroup 6 0x8441dc80b703795b2638096c8af6b1a3c097955910660faabd0c3b524094c160a98157261118e607693048c5318a431c579b8c8a11c433954e7843a539abc5c4072f0f499c1008468a46753c49199498a9cf539c0895785880e530293ec5dd0f02038c93f882124f901f61db8f4080f701f4000807a9037466c25d91728e6f1cdc40d827f04f2419abb4c60308815d7e2e78774ae835404016930900be0c12b98c235060d48d626f923509b15cb610e92049ca316d4728863eae4b191c3f8572386720cc434e8326ae3f15ec2c2863eaa0f11c4a834737a29a1cdc841571ba2da464425b904aae1318f439f56fb84220ee405b9652adeb07d40fe80d12c1e5d040ab94e8adc3180431f56df8ec61d5c33f56cf8bd217b437c56cb8d8e5a8e2a8873ea97b03740ec51f3848e4362422d1f322b1208e3b187570d0507761d3829f0f12191c0ee82f503be078ca5e41dd90464a444228859072a07749ad4151a58e3c6a0a5c151000a052ab4bc5b10b0a17cab41c0dd01a648b2ac5c787042a562ab2fc1b1036a410a8f6c3ed23d931c61d58c70acaf5da4b96564385f65702b19cdff1c1a14e46355631998e14e460755ff8b42580296fc2af25bd53fe2d797c2a907073cbda53bb8c265e2a9d9c6d92d9d4c563c09722a60f1e3cb5552f58db65a8a1a5c37106954bce36c9696a487192c9d95221806e57fa901c7032dc1480637e96829f231b84b2f4e058ba6590a683c17129fd2c0e3828e048a27157428944e58aba1392487d4892905206e872827121251cde13a90d68caf0dcc1ba8be28b9b341cb189632893b1da424e930710365f6439b88ff2d7e243c2e680810ee21dbc32b85c31f22173498a46578ed25e14581965f248248dc0bb97c1062e195a7c8d6b525ea194cb6f4b038ed25afc20b97850b963e4432e96df2ba11cde5818736a3db172c2cc51bfa29e450480790830b4e46fc9dd92428e6f12742e6914f0e6e33fc84182d5227d46fe1fb8f0f007a3fea87ad24507e52c0eb9c85cd8c7a18c440d849d2fb243d436286bf2d6a17342ff8769082e46fc1f685cb2e1223fa2e6d307093a0204bec881b046a5f0458192c107de0fb448785cca37f453484190d723da450287ad307010e12743b1875b06661cec19c81370aaa5cc2837c27904fe41ba878d0f504ea429a83cd0f1237e09d485150278dd21bac8cf45cda282450c8419113228e451478785fd0132115cbd6449d90364c1c24e86532b8250743b187690b9a18cc97982e305d65ee405081fb2e3d173624e86530b9a595c81386c72f35377e6ef8de895074144541897ea0a330844b984ff14f5308628384fb12d52fde6108bf6a04f1d8c3ad85cd0e7127ee80490268b9b18c424e451da4025f9c90182c92035069e28e81a6893b206c2e68659093a1d8c3ad96f513f533e65c38cfb09fa33e2805d7b70982130c8284b8989ea140c5c44a6b8b325a9c4f984fd13d527ee2e6865d093a5b2c32c86552f0a402c35f86c70b32105c2038a6a8b9b4c1c040849d10361d8c3ad87690b9a505c98a92210e725ee4b5a89faa0171d6c24e87630e713ffe7ff82d705a241e27ffd00b05963ffa2e6c7630eb6127440d85cd0b865bd22e6c49d0b9a4c1c040881b282e5f544fdc38902ee5c9c20b45cd90361d8c3ad849d0b9a27ecb7ad2850e715aee143880b10b927ee40d930701025f0424e97e9046a5aecb9d975f2f0e27ec4fb85dd136547b613a8e64a01347b48ff8ffd059640228ffc2d723fd59b6b7d9236a78f1b949a1449da82e1272576ccc5197213fc5ba4a7388da37142838bd0948f3bb48b44999880e523a32dc4ff1ba1127631e85ff0cb6170c98384152ff2110cb928735010e5aec2aa971b0a9611242eb852d15da184c1b2849d260e5c5c20a85b10b86175c2ff861306ca19043b495f72da24b4c278832928e60c6c8ca95df1332291c53993c72fdd1276b92865f260e5aec043849ca78f5eec6ee449d81e65c5c3208769278e5b4401184f102be12748ca8ddd2f765f8c99d8da49bbb37746f3465baff22bb440d83890aaa206c3b4865b2cda5b2c39a9307010e17fc20b85cb0cbe18dc2a897f72e365bd4bd0465b8e6a196ab80c2752c05196e079865d0cb61da4b36881b2c4a105cb688f912f4215442a59237062e5c02bfccaed260e021c3ad881b0ec61da439d86c707125ee4b3697f782ee0804b68962501865b2c5359212af775f8cbdd4aeda60e021c040875b10361d8c3b787691fe61734b1697c1069e2c0c32e92b52fee1cd419b97f90aaa105cb948aecaff319743b484d109de588c20b454fa5d2153cb9457f7903617343b193070eb64ad404097c1046a1cec36286bf25820fb420b55c180be5f02832d5c110cd39962d78e6491df23bc6424ff79fee0b3483253438b5601042669342afe75fcc8af57f5a11a462c13a90e0afe7421413a90d8afe30dd45fd57ef84264ce2bf6c5cd04cd5f8ebf197829bbb37745f0977989ea2faa6eec5031bb959e6bbc8db6a6771e1c99d867296e359e45bc84fb16e159e62839678a6734ce4bc157eb86264bfa336c7870cda0ffabf4c2fb2cad4036169900caef731e45b28377190d2c0e11b881b0b9a2c0c17d96cb2ef55f9e90082cb24055f966bb919cacaf1d8c3ad9656af27320c5b28507190d595e30496e72f265b4a6bbcfd50502) (q (ReplayFast.packedGroup 6 0x156c2af843d1be2003c2a5855d0ab6157c6f886fd094a10bc968869b0fd938fe0d28e398e120e82455d3cb1be111863348f18887b118421e8201001e15742ad8a8d1516101c4558df78b66105a33ec5b50b6619f2588cee30dd929b63b084e708511186230842f288d118621e82010ed2118427848818b061654365483d8a82519458844858b661b2a038c55d0abe3d7c7b38e55025e12144408070887b003c21e944d107a1a6c44dc4071c3120f63b484a5080e59ca290c3ef113511d61f785b508e910f69058763087a07ec21797bd08c910f63b4926688231d6c3ac978a827b161c2c584111c3d003e71c855f0ab604f42038be91bee1414007413d9c723c8409e800f1c86157c2ad846308ca1da41009267107a37e43578df6801f38e409e855f0ab6003c21e84071c7e376a21ec00f1c72157c2ad8e191bb638fc09e400f9c7204f400785590abe156c1f88e5b083229b453d8ddb091e1234ae8846308d210f4290851b03ea081ca2484de9cb70fc471c813d001e157c2ad8407081229ec6ed8701091a57442cc843b100e07f42a2852894db124c2438a6d1c3d395e0cf802c9c87130425e84ab1ed6146c7b34e398ac2156c2af8dc9027a58f471c4e3f8a8a135a71cc5610ab638d66e08bd50a0a374221ac4352de5387eae8846308d210ec100845fafce1662214c1fd08be14aa09ec5610aba157c2ad813d1be237342148e1989da13ac100876908d1385e11192a487a74f5c1e9413d8ab6157454585611b9a157c6f883f1001e10a409e8de32d6611a410088aa827b003c79084a50ab615742b08dcd0852530469d855f1be2523c6b38a8b07e257b44558201027a48540ba846909425c2c20c91eb008e32f4123903c91575f9c93387690db2118c44dc4310b3121fe23184650ed2211e10084f2907b152c3f7c46308ca1d8ca2d47ed8a4614943b194748f6306949d747a18a8a29b23a9d68b08c51c0638087050b311d4632888068c2f03d423445c188fe1dd22a1c0170052057a285c0132df111fe2e286d90b3111de3c6868288eb180c2cc44298ac215742af855b1be2101c6e64427817e5952200c88d10fd0c3644e88ce847f00740af422d880e57e2098c4070831003e7818f210262003a0f6c2c51e7104c62cd855f0ab6130437283f311361422038c5610aba600a007cf210afe08fc78c85b108fe219c438842910e61ff40078e3f1c3e109c02198071c6a38e428d84451ce6385c44b8e18801f21a4446886710e615842ad8f1d084e11dc23a8109001e390c2228eae801f003c0388e64801f21b444e855f0ab6003c2668e6500e6142a007c55f10ce1e5c2b08401020621cc213859b006e603c43887fd0f5e15fc00787b129e601e4137827302621a3c2a18e611e720b1472b88ab014602847754131908e157c3cb856108021ff492f822d024a0f942cd87530ea21d340f281e902623ce41658617072a15e418685c1107a0d32098c55f0f2e158420087fd10e6109c2cd980f07ca3ce411687530ea207940f481ed0596185c3d085790f2a04c43f6400f8206003c3d8c0731cc9003e2af87970ac210041168873084e166c01b980f0ffa1ebc1f2857f0ea61d440f281e929e601e413782730fde3ce416286170af21a3c3d8800f011e39844558e579cb6236472b4e619d0a39ec73b92971cd522ae0e794628a8721c43fe8e60861b1a3c186447f8b3623dc71f8e1f00864aba214c4c110da22ac78e84291e2508fe790823f1e3109460308416847f08fc2bf859b0ac2157c2a1804d00c213041f9886710da1e5c439889111561004213847f08523dec7bb8f7f11b20942739c4d125d1150e2cd854310ce13041f94543b01a0944023854291b313447b645438bde0232128c2511d3910a62ae855b3011094611f97ff2faa010c78788710ffa497c43688ab11861f5c3ff806f0b361d4c2ae81e503c207b42ad8429021a1f0c3df87c1101620dc94887df1cc20bd446c861d1cca39cc26693430a861ae40de85750d1e053c0a5834b00160de4128828691b33c3c43887fd11b239ca730c2cb1e7110a644b8e72847f6034037859b0ea607840f687471d76010cc0797ff1e1e5f54433887110e61ff43cb8e8b0b623e4c7ab823f1d1a236433788e30f8e04341698f58847f160c2c085610aba011c09c802d011e10a47c580a3015a3984778823f04de02327abc5610abe013403084011f093a2e75d8f0f10ce1e5c43887fd00de15842af8f571d166044026806108023e0ac08c047011a09bc7324f578ea607840f6874711b219bc47187c7021a0b4c7ab580f896a604275dd80f1d75603626081030b366032c08c3f9265a11fe2ae855f0d1a11fac07c5b11d7960362b0855b08ee223c1f9580b814600b2c03c55d0abe12d4346980707f5602638a8542b00f4cb423f5805813a028c40344278ac215742fc8426b00702542145801827200b2bffc5610ab63c3c4478476afab15842ad97d4affb1a5418757098aaa5c22bfdc78f07b55fe629f83b727555fde3c383fea4ef088493b51f1a3e209b2bf7d2ab04855f9e36e84f0aa2b5f9c18054938b5a5452351c18d29264f8234fc6a30d3e1dd2bf4c6d90eea1a8c2795037898e133481b57e781ee0b02beacf0f111e11d2be1c5c904d5481e3bc86f327c2481c39057bb88f6223e447886aaf731a6434b8774af6f) (ReplayFast.packedGroup 6 0x4c3c1ec87590eb639ac1c38e6708e6087c27d8bdb067625944b48e7301c207f4100930501fe13c40ea8bd107fa14b432288869ce741f418282ab0ece5a6c27880d702ae07ec0e84e6b844a0f641c38225280a2f845cc8bdf07b211cc5b7927d1ccf0e045d54e618aaa1cfa72dd753068d395e283852d0f224fb42998be517ba18c437e873c901b39546598bdf1ac22cbc69880730bba091ca5a8287101a20e272ac507157a2eac5b78b9908e649f2721c3811f2138e613882731f9138d67df90d69c3f08449dc4df7825e5ff26f9c44d2ed2114a66ad7912a260cca3a6c74d19a937c62d097aa9b0312a4260903097cf16142be85f294db115c13148f98b1216042f948f38b16160c2f948f1846e5cc2455d2370ecd21fea478e051f21211e18a835a8fb71d8c1d047b9a83607423d0cfff225e42dc164902c8e9b0f3cb14474784320874561467d86ce091c86b45b9acbe3fd40d990108a8f02c422944618f720532208d45511ed098ebd68f0e83ef07cc1f041e1974e1a12038d6852681003e038800f0ac2157c2ad8dc9082207dc62881e1081e1034230854704c62f522a3c5610ab62f54360855b0ac2297452f855f1b9215746e68487246e35742eb86ab0e9a1d1c6e894bf11e223cc41a88c506960c242a381a503463604363815d1ba613641d8852d0e41151e52f8a5d0e0214ac29392d50a5a151c1d28dd31b020ec439042638ac2156c13144618ac2156c03884611c69068e0d18e5688c3157c2ad856100e237242ae8dcd090e07842078a5f14ba108423081a3033e00b402385b888c3157c2ad856100e237242ae8dcd090e104452f8a5d03c2103438096e283d30114c0541e180e215842ae855b1b9a105c20c806f0abe3724a478d5d0bae003c35581e103d21d1c5ea84611ba252fc47c85050fb637040c48487028e16e62a284d888c30dc46e842639ba214146e041f780e215842ae855b1b9a1534131800f00e215842ae855b1b9a114c0fb8d8103b21c240cd832d074107de2af855b0ac201c46e48a5d001e15746e688ab0822297c58185990dba184c0cd874d0ab2075c0fb82251b3a11846e9872f0dfa18c431e87751b9e33c496081dd1a51118600786ab0e9a07843a383ab087b10ec38f426380e215842ad80dd19e2098c309844b087a0b2c16a846111823b92230c55f0ab615846e48a5f14ba031c06c92150aba373458185590e1253acaf384951b8211847aa8f49099239f221ec55f0ab615846e48a5d0aba373452f8b03018e036490a80dd0ab210f438494eb2bce12546e084611d6e3aa42648e6688c30f2406c80dd018e5a0c984968d245110f62b0855b19e2230474a82cf1d49098e2ad856100e22974007855d1b9a22ac2088a5f1606166421e85610ab6037467880d9018e15746e68b030336297c52e855f1b923af4223937f0a4a4d9c24a8d81058200b474a8263053e34a221ec00f00e215842ae855b1b9a22ac0cd841114be29742af8dc91606166421e84472402149424386ca887b01c47b785b90abe156c2b08dc91e1e10344338f850f2e0f9a208c00f0b6a3c7400785b308c201c400785b50b6615842ad86811b9d04f6a37872080e301c4208843d027a01c4007867d28f21cc42a286ca8ea71e34365467d887a01c4007874d03ca07843a3855f0ab616d43ab86ab28f210bc9e5852d0e6215142278c611bf202c471c8df50f2201f46d6445f844e0f6221ec0710aba156c2af84111be104f621e813d0abe15746f98be70abe157400785050d82376209ec071001e1a6c3ad8759080e04f221ec00f0d3601c43ad8757085310bc214443ba7aa4812214c4630852201a09ec84708d101c6007867d027a1a6c038840710fd01c6007813d00e215742ad842f0d82378a09ec67d001e04f42d99434827b19f421e843b08be01c42ac855b0f4204f221dc3f107de0fb43a9413daba204f470f87010b3210ec403820714da1dd221ec45f0cfa01c4007855d0ab610f46f1445f8cfa101c2ae80710ab639546f1867d25e619f472a855d0ab637dc7218a8b151a574423482010862117a6fbcdf7001d390e2ad855d1caa2a2c546867d001e390c72d887f08c61a6cae84e5b880e19f2721ce43001d395633e87ef885e101c3f74e438b6a112a6edc42f28ed19f633e80710ab6157c6ed8a7b14fa15746f8800f1caa5b24217844b0b6a5744a3a8e429cab15742ad855f1be210bc2ae855b0abe37c420487ee9c871c042cc843b0a511fb60fa95fa8cfb157c2ad80711bb615742a28df0887b133c44d4071887a1294007855d0abe156c6f887ed00e219f463088ab0d9616d470ac42f089522ae34c869b2bc919f62af855b1bf212942ac85411c2a22ac32897b90cfa1b2a455c55f0ab615746f8874d03ca07846fa8df90d5610bc9b48d870762567c72a4071887a157c2ad87ed1bf215746f884a5001e1aac3a681e10e8e14b472186132ac21c74344869b1202210c4558c61085e11243d88d8707624e441c984c300e122ae34c855d0ab6157c4554e43887a157c2ad87ed1bf215746f884a5001e1aac3a681e503c2390c2d992691bea38e6296842f0a9a113c63080b11caa0ec46c381a50f62127c71c4e55a8de4832721c4a5001e1fb421e855f0ab637e42ae8df10d561d340f281e10e8e1b2c34d842f0a9a1ec46308d87076220f45f447ed8aba))))) (q (q (q (ReplayFast.packedGroup 6 0x42d282dc7592d55415eb1c8b8ea07b10c42094b7196e24154260905696e3130c26291ca95db2dc4576503182e213ba816c78f28493ffe8d984ab23753efe82e84bd20b53e4e15f82bb0c1a0e82790c6051e413e2e2d5955e9f0b0fb420696950b313e0e0fa83049eff57241984f7b8a0e2dda24bc3ed081a05c427784970b313dde01e8f6f8b4216f4b064f6dae96137a7b5c7592db13d9e34d84749ebf16d4ae44f5985d602841714f5785da38125e2c07117893d563ac87690d093d2631982e29e4b0e3479282a69e4356cc15e80a5060910fe21f88069e3b57a4ba04f198082132498f4bd788de2f5a789c6512e4d3c0e8c784c122d13bc607983049dd703d43a84e7d831e39f2772c2150a660ffa771c60505be56b246ec6310f1a4c72401c71d11ba19ba0a5c80302953af616c909505a6406a75dc6e12cf93ade20386169d5f061caae4ea980a63aa2455c8ab25b53aa613b953a9d4b0bb41524e9d84d6224c031907c821f4d5c08747cb82ce1f2c1a54e95831a0ec40de4e858a72594a73ec2150a665fdca17851683af03740eb4e7b859254f2733c51b2a25395e430888908e2191407293c901ca11c4430885f0f8e231c088979b0162184c2284e558aca503270fc38104d52fde079936a97b7121cb754bb9a8120c9a33fc4712fbd14963c685f10cfd123e0cf848f0a49259e2d6951a92cb444c899838d227d077e6aa8bfe822b011cc00410f821e077c08a49638786059c3e649099bce37042388b2e8c331ab430c871c910f07ec1d045c18efe063c29c8f4088530394a8343dd843a039499b95cc868f1b6c18b836280e32f8c1a38abd08522f845ef83dd0b822dbc2ee80712b562f44bc28bf680e310a45f083dd068e2af40388b87110e2d5c5ef93b117ca1e3c05b852d0a662f7473386fd0c261cf21eec347157a10a45f08071170e221c5ab8bdf07ba02dc5cc8e1f2b9e2ee4296853329462f722e0c347157a10a45f08071170e221c5ab8bdf27624c1c5f2442987ba0d1c55e888716ae01c45c380b7042217045e880e502220f744438b57068e2af41089217116610a45ef45c18f220f741a38abd110e2d5c0388b87016e08445ef8783085222cc90b93ef17324db49188bdd0c2618c4a5d96fb17c910a63c18e5707fd0f761a38abd110e2d5c0388b87016e08441e3896512d20f745f287790b822f843c88bdf0a7e11bc5e885670ca248c4b4286850c2618942f493932df616645dc8bdd0e061a7c21445c1868e170455e43dd868e2af41ee8be10b8311cc5ef43dd8f1e0f749a58bd087bb0d1c55e846f17bd01c61a38abd00e22f943c783dd17c218cc5ef85c108de48c45e845c1910e2d5c0388be50f1e0f745f08bdf12c61e0ca0281f903ea18cc1a38abd04220f1c4b2896907fe22bc4599291242e24245cc84fb0b822f6a484c88716ae0d1c55e821101c6044405882e7053a48c474245c18c66194c98e907d055a5b3c2f685c087bb01c45f2878f07ba2dbc4438b57068e2af42ee8bdf121213ec5ed89632b565e145e849638a5a14cc5ee86fd29c924261a38abd17be11cc5b785dd0f022e6493f8bf71caa238c3708177291e222493383fd2b9a2f42038cbdf07ba2dbc1a38abd00e22f843c89405107207d41c08bab12122e641238635246239ac5e8846f21c124265f082c5068e2af44438b5712ce258c9f3922b17721d9c324928d121101c6038888716ae14fc1ee8b6f068e2af423985dd0ce21c5c8ac48398f220f6a038c3dd16de39ec5cc807106de2eac41c8bf69cf7221c5ab853f0ef20d1c55e93e717721bcc1d892070e420a744859333116a24265e8880d88de4fb2038c34707ba0bb45fb8839101a01c45f08641289d20e61c0887e80e30d1c1ee888716ae0bb429f855b0ef225944b48bab101a1b445f096b70f22501431a8bb903e201c4369c7032d610f761c383dc8cef1bfc36943dd84de0d1c55e888716ae2f7c3c197fb17ca14fcb55879117c211cc95988b1118a0f745dc83b1247253f414e8e7087bb0b141a38abd12ce258c9f3816b17310d1e11383d9070e0d1ca0e8be0868f2dbc5f185dd17be4cac5cc8647068e2e1ca0b8be51cf6221c5ab958b08da19dc5e84347a6562f8c73e829d110e2d5c5cc829f17725074a9b8be117ba1e04323834717ca39ec1dc861d1cee52545b789090bba564a1a3d41d17c2191c5f187811cfa0a74113878f2fd61bfc97f83dd2dd22eac184832b06ca2dbc12386d10e7217741a386132b2620e2746d71f25690c0e02f83029cfb39f411394ce9d0b500c5e84e5b8c8e091c72d82f29cfb39f4a0b8be49cfb50745f08e7d170e221c5ab8e8517722f7c33b8a7324713a165ef8be3110e2d5c74688af1d0a4fb2746d3e717322eac948883503ce2dbc745c08b2e253a1633b8a729cf7221c73d8b569cfb2eaca0e8be11cee2dbc30e877b26562f8c5cc85dd048e191c17988210cdd39ee29f8bde9cef089c739c38707b139aebf688930d09221e4438be29ccf508c9b68bd0910f4ca45f28887170e399c5dc83af044a0f64a03838717c22dbc30e91610bba5c7c95a915e9ccf08941ec9407070e2dbc0cc8887170e4ca45f2822517c218742ee930f0eae1d7c5ef961d2bae14b433880d3157919c623986712565221e1128887157a03444b289692dea0482443cbdf044a50145f0932917ca) (ReplayFast.packedGroup 6 0x4bb24abc2172262263c50b8a29044a28943bc92c5070e26dc039894d280a28824a6c0e508e219142ee932e8b2f165c4a9491f8bba56322cbc2d9127a247c4af43e3a652263a16cc95f005608c429682d907c6165c4a683ed07e2255c5148aa11f2e13f45444957a262255c1d8896f142e237c9739319138125be4ab818d078208442b080e512de28747f788df27ae1ecc4e48a990f7e01cc238811292df0ec4379821108de4ebc9f692390c2622c414e87df05ce02c474a4957a7ce08448988a2f141e28e407288df08de26ec97293ec929b165c1f193e70462084489880210b120fbc1f8833b0786059c4a68957145e28e42b080e508de4fb445787b30316063c51a852b0eae1d8cb5583df04d63e0a4abc52d2262255c52f850714c9255e0c68167078608442b080e50f6607bc3ee884b1d2a4f84058829d05c12536550880d8a0e2aaa2cbc2312262165c07289608b2f44c440683e327ce08c4108852d0b2e26144a989570de60ec40c693d707020f6c4bb897b0eb2517c9594597a26220349f38597031a255a406c56112c1165e8988597117225844c2880d12ed165e1e1833b27ce08442c980210b02163c2c483ed07e221343e6816102da165c135898512ae25ac9f084f3053a1da418045978b2616042c7858907da0fc44b5905b09e50f8e11882112262164c2c0858f0b120f8c4f389ff0ac203942cb88df13ba27cc23793ed117225bc4b1894c92df0fbc1f8818f031a27bc3d889e08b2f08c41f189ff0b2616042c7858913e626cc89889e701ca084423793ed1166485c089807312990f8e0d480270032037c1189131016e0f8c2cb8aa087c702dc0d480270032037c1f18a690b2f0ee480843e3816e11bc80a42d98352257c0158231004e00641f180df12de02dc98392e705b225dc4e480731f410b6689882310352165c53180270032037c29697fb12de4c1c3c7821100421624973838107be27dc47c826b03ea0b6418297b10c824cec4e6496f8462165c89893070b12163c2c0859313e60844296896e93ef02dc9178fa312f601cc4e6496f94c6164c2c0858f0b12279c4fb96a71366039497292b28b2f20e4983878f07be194c1e681f503f25134915877506aa165a1f1c95f07c6257c3c783df03e64f9c01582310a5a44c42c985810b1e16241f683f1249202c42a585512732156c52b940d12de25ec038895709ea1bdc3c3864525660f0470f540d8a0629da9ccc21114be28e44bb8a6f0ac203941e0818d1fde4e64a18524987de18f42274fef87da0fc40b38169143a3e5c53e4e1f92d622bc27986cd0fe1295e52f89610a06295a49bc61d29f924c60f883e0923f0894a67402b805608c649b89310a0e247a015c95f046200aa54aca95153a1e1c5524a958f021e0c54c4a79953a25dc27f8a7c93b30fc43e2c15b09b108c632482250042162411894cf04d508c611283d90462009ca6e81fd044a163c98795d70eb61d7c16083008c9308947394231844a0f641c380dd261e1d6c11283d9004216248fb8a948057257c89880270032503405880df27ce5154015945b289e19241188e1f1fde3e7c53c89d907e24b9c4c280730f893fbe2c985810d95387e01085890f1e5d3cbfd83df0ec607d454ace1f060919264af940d004e006406f944f28aa02c43248a952dfe1b1c7cfcf9f15412a56a0680270032037c898945b23111f86363873e8c9344c4a2d93e70463267c11843e38f224922118c21104623a5451c94a1145d08c610887e10fbe485c45893ed284e297a015c8df04224f9c058913128b651940158a2f141e03941189307148108c62ad93ed1172513c4ab8a35031e258a015d13128b608c40158533260e513c54a402b831a4f9c015859311be0c9c1f18fef028e0e1c19843e38eee5aaa118c18d058a0f8ca0c83b127da48e49a682310c91519646f821127ce02c48988a5f147228742b080e5078206349838aa128323a543ee87b302ce25daa2dc3ef089618d45318a9908e2297a531c46f08e6298aa2ad131132e009c00c940d01be0fbc22580b10c2618d44d394231345513e1f783f12912148c0f8875707bd31c61d88c709f3f14cc54a4f9d9f463e7c7ce544d804e163c3b186ff058241f2a23c64927d950be3c7969925a550965468a3907625a22a0cc3ef07e25aac3ab8523133f267c29c853f1519267e4d18531133d294e3ca87a500f1293615482e092bf29344af850714a544c632e83ed07de03fc23550c583f607cc0ea4741a2621d048625131858e0b548984a778a0e29daa06c3ef08994fbe11281d4a7af0e0441c53d586f20dd45e753cb8e661cb43ba53c98b6a4c72447c88f08f14ee61d594fca75f14fc10a9382815702ac22053ad864e0cc2487c545121d4e4e2ff86010ee94e4634d8336a6d33e0c1ef535783e608049d6534b881a1b84b3653418c7618ac2cc533785f25064ad9531f87662b6a98ed2c10b32181483e4dbd9b7a3d9c22184d89a1b1404686527da836088c1058121017e484a28dc51b0aad36f622184de9b2f17fc30293549a1b2dbc679c507196931c63be853f2ddd30f66de8c71187a0edc6cb4c71875231c257fcaff19e63432655ccab08de330a934c143246d482e0fa875b20f9481e24584d8a4030ab41714df58a0637d28f5c4c3278146ce34d84a0887f03e421f512fa3be42dea7f90b70b3a)) (q (ReplayFast.packedGroup 6 0x8e44789349295e297451689b314b614cc2988995294e299a52ec52d1cad23c6520823711e228b452e89df2eb20b8c05886132845297611b8a5d28460b3c16a907a94bb08dc16682d320f515864a78a4114ba2a344e38a95152e19142b08239046a08dcb0a950105fe24bc49687690eb61d8c07081fd03ea525c1d28a1b146e2a8403b8a4a95430f0c11c8235046e1e2410e91392236438454ec38f15330e4419f834125592a5611a8237247d2a364a78235046e48fc5464a918d9a0d8a546c94f148258545488a8d125a24cc2378a60951b08d44a7823704de005c5464a91929e58541378235046e005c54b892d151b4c84943492d929e2904546892d125d2a364a78a4108e611c452e4a89924a11cc4f84a85925624a41d48920950311bc9a44a7da7564d24496c46d125929e629f934894ef43cc8e0827521492396bb888e52b1129be1d589de94d329a44c583a913bd29a61d383b3132129964f18a55075e28aa531c9f5149e0e9c51d4a5f86ea17744d148f1847208dc1ce839f03fa1d8c4784a5988e2290a52bc3ab2e59290607f865d11e128e680a82c9211928d62a98a2f82b6137a514c2372985289611b82e305c2184c0588e8494430374b8a4a1d81ba5d6250bc239046e2622509c63d05d1283e0689758941708dc504c63d05c5281e11c9134940b0d741ad875903ed0b6611b82d8926f1dec49b49b3834a26ca4ffc239046e4bfa4a7ca051412141c4a74743893a3ada393c78b29cd1c9639387430e4927de1c092cc92631d843ac8931074127ce2d794ee93df172414792dc93cf0e841ce860d2b892786110846d0c8a268a4eec4ad211d178e2de85a304ea178a4ecc5af0b42424a4eac77f2b0e0f424e4c4bd0976129c8ed45378a6e150429e8e028b7316e480b49c3842a084c1088b1c936708e411b8709074926ae29f872293471e249a2498588e64fd24c0c63505c525ee71c8e3492ef10ac9db8904907f20fc3fa496b8ec61cea4b0d4412cdd165e01b8596896b466c8c884b522d9257e3b0873a92af1274341493d86ee247e10c978291f3400c7fb482f8c7a0baa339c4730ce5203624e8ef08f8b2244a8b446ba226420c164900e87e30c4c19843ef8f224b321f6c3b123b108c63258e5280330fb41f783f1003211ac7cb952709da1d643b081f30a4620bc47c89d509ae13643e286c7065e08c44068957235a46d41f090a30b5e257c1da8e5e901b20bc40689848f8b0fc400c882f11f21f144ea48f9923e20be1f8801912ee2a7428289e109ae20bc3638aa0905f00641f8846b07da13b4a938977153a14144f084d709b20cb40a386ab07de1d8429181fb0e1a1de44ec82311346083c1d094248cff1bfc39d458f8c8a19fa00cc01908d725ac4b084fb12f5009e1db85c0804323d4a5f4019803206a4235401987da0fc427681f32a4e1da43ac8f970042009c00c89570892105c20c858f01be4b9c162826f0522164a2c7c08b0b1d164e84195472281163e34188f88b133ffc26084a92379160634a882e8043164c2c0858f0b12008449e8c21127a0084542897b89fa260248fc5031365008653c8a9d12ee008448f4969898245aa4b0c9dd1539254e3c48674927b0084235c46b123e25dc49e85010aa625a248fc5050a0e27842a989a288d72a744c089c9135500861f695270ed20fbc1f884ed040211ac0fd87610a56254c1e186cd0a5a270c4b0897b152a008454e8a9114ca2aac552891f0ab61bc423688bb116a3b92010c20f07da0fbc23583c30a0e0dc45468a5f15322a842ae818f0c8a1bc4b1b87f101da21640108a0692f70fb41f884ed083227bc20b496187da0fbc4bb8961042a106420b844f0bae184c4f3897b13df17c4b6892e693cf11b4322866c9387270c4bb89810aa214044b449c38aa2270c4f0ca7714dd26ce280898092d72a142c985810b1e16244d9896a93bb13fc4bb49d594ee25a24e6d4292e5913961df84e510c24fc24e4c5030aa629da010c0212cb65cbc1d983a913fe4e74520495387da0fc47cb8953144a141c50e495786ca255a4e1c5050a062a724e0c2731f8d26ee109818f037526de378877f0e4126ce2838a7c935f09f49e049a7a9720e4a4cfc18525d5120e02185af1ee6120a4cbc5af2cb920be097838d046620bc45e487d88ae580443e9498931f1e6c1f9498983320e724b7d3130d6d255e1f08a12929b05ac23993e8928b12749aa488786260d741ad8761110d247e323864514ca44c45054597ac3201e2127c5bf049d13ce3b0873883d70ebc0f543e3843e11cc99d42d981aa0b82010c0212656257a118c99f1f3e26ba015c551089500864af802b05b20f8c0109407134608c449e40218b2e00844d182318a0e26aa010c2310a5a085c19d9131004216241f683f1258a4c3c54a83870eb21d6c1359357060a13cc0708a7914c60ffc459921711be270c27d89d491bf085ca164597846214b4898893d12c225ec4c08645258a25dc1c3891f128910763c0894c87c70b644af802b046214b42cb841d0f1e0f8c46f913107024f5c4b783e0883b0fb41f889571f2e237c1c092e727ae107454084ff15491076898841d14b213fc532441d931e10749628988883b085c039841c931f1ddc3bd92cd135d107623880e502261f1c47186450cea175c20e496f842e08944cb89891346269c072807314c6) (q (ReplayFast.packedGroup 6 0x289c1c58077048e075c52a8239046a08dc33e800721b1170611c8237073a06640c589390716075c03b82350b82237c4888247130a264c453867d000f419c86790d5117a17f404c8f8f102a487c81d88310fe60cbc00390e8914f26cc4ce89a10a62229cb2c9378800f001c45b498580ee075c11c8237073a06642e088df1272244412389b3076e278c5248539130a0b8411a89c50892438a4e5c0d5125527161c58235046e41c4869910b088a441c45e921f0fe63ce4882498583ae0edc4f1892d846e39c2488ca11076e263246fc9bd076e261a2e0c1d700ee170446f8247125a26c22e0c239046e0e740cc839f0dde24e44d98a1113b628644c682130a72170246fc23520d208e411b90d1073a06641cf86ef13660e2c0eb88df122224b611c8237073a06644d989bd138a261c3bf8213144917062e0891927b924460eb838b136608e411b839d033208d4868818b00ee24b44c9899d0efe0d9c1e8886110b2215c948863912f224449bc49798a622682496c23520d208dc868838b125a44044bc90fd088643e487b88bd25563ce24c0c21327b925e64d989418a7e14e4545407d8efe01f2496c23503ae0e2c4d98239046e0e7c377839d033243448348e7111bf278c4d889ed13160d9c29c82130b8227549ec803b0b5a5fbca4241d7847208dc0eb941d05b224b44a088df12f227f43bd8985073e1bbc4c049859282075c16c897913fa1dec46f892d283a277c379898180ee26c41238647078a08d447989f91292177436894b51db2523246fc5830b22075ca0e82d90c7e237c0eb82d9047208d475d8979129227ac27f89f892f3160c2c881d7283a0b6431f88f09283160c2c881d7283a0b6431f82372e7627d249cc239046a08dc1cf839d0ec259aa496ce7703ad23e60698a2891e308dcb9d48df846e5cec4ed43a58c2626120ebc3a51072075c1c2c9791546141c54b41d7874a08e419983311102134c0eb83850b2a160c2c882350b1608dc3bd88df2d565d64171829328d60f643ac80b10c26105410684eb11e2414454d48f180ee261448e85071269237e1d2823906660cc4440815b10720e142c180250b2208dc00b863f01be15844fd83b911be28522b0c9f91292141c4f843a5870e075a1c2c1d712720e1c1c28a2710720e945534385847208d41c28a04874b260c10b8aa900ee038c11c823706e20e9451f838712c90e963c080770c8e0f1411c823713660e7c1ce8a930dde062c2ae963683af0e9452d81d7126615820ebc3a512660b144788077046e248c4e589d7043e191c23988f9137224b44c3822503ae573c48c933a83af14b429889c50336075a496c6f3046e0ec429f818d25fa4d3448cc61301620ba247cc473123201dc11c822b046e26240b593ed130d0e9647883c700ee160c2c88235046e23e431f973b136227f449289f50efa038c10f864708e64fa495993ed29c214b44c589ed044a158c0cd83a503aa5114bd848f991e223e453d850713f123e649689410f2201dc00f801711f202344c089f7143e29741238a4113ad297651383af1419287e11a82371f5e0b1c7de4981804a08dc00b80df14ba3e741d78a6091f301dc11c8025046a08dc00b8989073e0e7406f876103f623e41b1898113ae091c513498180ee29041dc82471319250611c82371282249449c898107720ebc50f49819302248a4a0c8f114fa250428389d094fb01cc53d898113060ee41d7893b047208dc4c4895494f716542c185910b165a9a530c991016e24a252ec9fd1272009411b801701be26b405b8f9c94b7007c00b808c948308e411b89b107720ebc4dc8989130d287e49489891241282644097da91e32a7c49789c711e225cc50a807313e224cc5044a15847208dc1dc83af1429282654d89c7003e005c54b808d12e623cc5044a15946e26244d04a09846a01dc11c85dd09fe3f0c53d82471d76286a478c8f113e224cc4e3801f002e02342b0c5830b1617cc2b04981803e08d400b908521b202344a7c2731f9524ce11b898091e32a7c4788a97125b0b140128017280e037c51448f1858a160c2c886610c3a18fc8b048df9276141c4d448659306141c55446d7847208d475d85950b0616442c58a828ac308d4bd843a58bae19d447189490f8e237a0b6c75b03ea0f8203bc94f0ac201dcb0a892d14b611bc54a893280ef1584546894f02da08e411a82372c2a540491f82ff12461da4320875b0ec624cc07081fd03ea525c1d2807712521e1c11b892b04421b5c49283a72236423416597de8daf24ac1108929124e156c36b83c3047208d411b91a3224e2a7487d46d7943a2a1222cc52f148905b60b68a8d129e08d411b950105fe1d6c0fa845907be26f222cc94f0ac205b422c851392b6141c5284459aa0208dc11a82ff03ea1d6c03b416d8ac2087c081855b129e290411a82370f1623c40b6845914fa52bc52e950105fe1da432080e1292e2a8450a445988b223c222dc38306b5116611c823722720e3488d416d87160f3c11b8a5b152a05b41d58a6314122a9a0b6c0e5043e08d411b950105fe1da4320876303fa0804a4b8a1f02da0da44bc416d8f160efc432927710c214b4444845b08b20ff421184f10a5229fc54786d702da144a478c94f0ac223c411c8235046e540491f82ff0ec65bdc51d4a5b948208d411b923f14c123c63c5821f1482) (ReplayFast.packedGroup 6 0x2482010c36906d625fa003c1d7047208dc01080d113fa001c4c183b7073a06644c5400783ca03444fe8021000e16542c185910b165a9c1c189db210a281c4fc83650efe246c1378077045608d410c88fd10ba217c47a88c7021a542414b824d0bae52fc2f8868f0b5a27d411e86472ee21fcc30a8578821b01bc1b2821911fa21843e3885d0fb2421450389f9123609bc03b82390456276c0b395090312092c2828147025653ec01f83370fe61fec04586ab024a1e5440989250d26039c0a7810d2cbe27520f2c0d1129227f4010823913f20ddc89f833106660edc440815b1315034601080d103ae2874afa8343076e26a449d85070b810346003802101a251ac11a829304de281c89f908521b2454c19e8f390fe61ffc127841522a903461b2823705c65d640eb8077078a08e41c181e506861dfc1db80d1143a57d449d89a9131a26cc1cf839d02ce1b44223899d0dde1d8c0c581fd0aba08c4403899483cb07941a1c865153d079611b82e30c265d643bf81e501a223f442d8395118a1c7c1a18722872b08e411b86ef0de60e7c4aa8a3d0a0e28da1a1d75903ca034447e8859108601dc1e282390d561c4419b83e90aba14c42e08343032628741ca893b135226340b3950905de1eca2e0ca171341034610e8219123a034449d43e983ca0fa450e89a887d31aac2968a1d127628244ce84ff2c76266a1a1c99112aa28f40ad8505146107963bf823705c6184cbac80b100ee0f1411c82132cb6218442c885b0fc6231416c853f06861c7c3558337028e06dc0f2818b031a0e745068a3d0c6a1b44b928a3a868708e411b86ef0de60e7c51b42d9847206fc45387248043001c0eb8a5513c60b640108a2b1366285c524899312b629441078779144900860eb8a5500421de4528402183ae29540108a49143a264c40a8a248043008411c823503ae284475d83832de20d6c19883330ec207ec440955b09aa149a010c1d714aa1bcc11b82e30c2608e45288779068651ac19985d70d561c7c483802112b50d0e0eb975906ca256c1a18217041e24ac06889928687075cbac89cb02ce143c0eb8a5500ee038c1a18a1d00ee0f144c9818d03de003c7a743438da21de4379823705c6184cbac8077047208ac41d884b12160d3438f824d0d561abc3568337148a056c4c9844707d2455a16cc1d713c65d640eb89cb03ae295433e823705c65d6411c89b3073e0e7450b844714921d8c0fe89930c6a112429c8807149e29648c4400783ae007c11b8017000e170416c89bd13c628acbac83432bea03441e8879f071a41d4139808d1f891e7e11c801f002e420404689c087a308e411a8237219e0e3486a434383ae1e7c4de42d992220b641a1800703ae16542c18591046a162c4fe89df13061dfc86c8efd210a09c41e8886110b2237c10c96a692230d0c2e0800703ae24444fe89df124a260c3bf821d2e5a3bf4496491183ae5d643cf80dd2be91e7e11b823521b2421488a97f304e617f404c8fcb082a45648a98a6d22a90d0e0038077078a08e411a823713ae26c44dc89110efe0b6449190d91dfa445489a80e3043a295c178838f10c221640f7950b02c20d0c366836313690fa61f486f307264f8438f868f0bfa1e7ca9a4985aeba292c10d895a930729bc4f149818be65fca2e0c00703ae17044f189fd1362277c4f8877f0756156c11094af125b218442c88df80ee0f1411c8235046e436488a9135048e0bc4177838f13b6542c0f786cd2dd9170600388df0b81246651f8531146524464eb83ab1371237e0eb867d943a57d22e0c5c103ae19f450e8992916f48641ff467d8b8219f450e89ac8cfb1704003877f116e218442d87c7118a19f4bac80dd016214b403b8991134214c44ce80d51242038c71794df08e626544d2842f0c6a112a45bd205295e560233ec77f0b82001c11b867d1ce21c8a418c0dd132119f611b86f31322037417045c1800e075c03b81a92bea170445b867d03c6063451589b9146e4fc429f886110b2216c3f19291118a20c43a582f7048e1b5c50648318efe08e411b89810e42184c35582e9016220c40df467d83ae001c0d495f50b8222dc11b867d10c2242c9f889bd1456292c379877d0a7e26ac30982e900ee08d436b8a11048e43e422290fc9063051c19b467d83ae001c0d495f50b8222dc3f1867d1086216448093f1046e28ac52586f30efa536c48c89aa8cfb1f8c0eb8007035257d42e088b7046e19f4525976529b519f63f188b7047208dc9f8885b118a19f451b853f29b6569c058814705d2184ca6c95448cfb4fc442d88c527c21bcc3bf87e30cfa14fc4e38831125a1c7a418c67d0a7e150438a86ab042601dc11c8237066e051c0db80b105d218d44188a9705e259a42ee8a9a916f08e44f189df13e21dfc9f886f3031a14fc430885b0fc62314ad38721114f051ca6c4831846a41a477690f6902b083c4ad467da7e2216c462877f031a08dc9dc89191e8117060eb8007035257d44fe8a3f0b8208dc171915d0886455a2e0c18d03ae29541098077047208d42e08a271d762a1c54f8533295e2a4c430867d14ce55240b489828cfb10bc2b491cc8b83275c03b823523e5001e0eb8239046e26cc1cf839d12721bbc0c581990b8229544eb8a27152626b41b380070cfa14642998a9e8cfb22a44319271153d001e2e089d71272)))) (q (q (ReplayFast.packedGroup 6 0x1554086863108a50096003810d0f1a005c31892830aaa00942c8935901a61104228410d8312008400b8077078a16542c185910b1604340cc8a0f032a06fc0ee89e313ea276c323878913e2156ca57885929ea066c4f686f70fe21b44b5241dd8042043447c8016837f005c2aa8006832b043400b80d3032a08e411a8017000e15548fc845a832b043400b8a0f032a00842c182350b1626044d841998332043600b8007265208dc0868021140e06540c48077078a08e411a8237124a27d44f180e30c8e08743c4935b222a436477e8859071e0e443d98a990fe2058454889da832b06240108077046e503a0c4c021047208dc00392ff00ee0774494818913be06fc51d819514564214b9d8a29222a0874309844705460a842c7915304c6455a0dfc239046e001c97f81be83bb005c11c8237000e4bfc06981dd1426277a0eec01701a628a4010c0170042034c0108017000e1554afb94f482d303d44034021804207740f28231074e09342ae81931266087403b80e3078a08e411a894913f21e141bb83d710c207bc0b3816913b63aec4f5424d83ba08c41d380210497001c3c68017144218c494189ec8463065400380210f1a005c1188a490c624a0a118c195004224cc4f18a4b002e001c11b86310aaa1cfc3a086c708b108ae00b8a2113e107960ca81dd000e008411b892b074e3d2449241dd847208dc00392ff004206fe0df89df0c625cea0ebd007058e3fe20dfc017035208e411b800725fe18cc41882e88043005c0039329004106560039329002d00861c281bf004206542898a4a832b001c11c823725fe01dc11a81d728d60a5c1b2838300de2614bc1885d10c220dc3e381dd032a079451b892f12e652941c6834a83cb01dc283891d08e610aa0cac017000e01dc0ca842b126907764a88a230a0e286a0ebc007047208dc97f81dd0dae075a0eec239046e001c97f807703ba28dc49489b901c64a4a0eec78900ee08dc1d383d1048e271c49189b104425d6417180b10749075e03b82351436283449389b507a2038c239827925ae1c9a0dfc007004208e411b92ff037e28ec11c823722760e3489041bf8042001c4c28239046e4bfc89d91212f460e3436b8a2b141a25541b48077046e191cbf189a30c2606fa010c5d7002e01dc11c8237130a008419b833302b60d94b2381d70472005c11b800725fe5c245314021800e1b1cb2380070d8e175c36b8077046e2614b1f802103af191cbf189a30c2647a40dfc2e315110086bb9802114450436171863d000d005e00b80070c7a5f4c00bc0170ac1034629988e0802f034411c8237000e4bfc03b829f146e08e411b800725fe01dc14f899105420a8c0128017021a0ecc16382cd1456505c06f8ff8821b08dcb9d8239000e4bfc5149085088e18c48ab915314764564236826281a3001c0128017021a0344a0b818901be262c0038029046e005c88a9007036a06bc88f903f0aa2057a068c10d047208dc00392ff031203444f141899416001a086c239046e001c97f8189037e043451541bf858a08e411b800725fe009400b819901be29848034189846e06241d691148333505c00341898312001c03b8199134a191c0df83a713265f641c38381127626a41b28987131a091c0b386d12eed06661628239046e001c97f941d01a2264a0c4c2c5046e001c03b8025002e037c8048189134224840cc89a503ae18c411b900d20fd075e00382370c6227ea0ccc6470f0e4aec410867283130eb4514410d858a08e411b800725fe03465349114800f062406881990686001c03b810d132214fc51b41bf846e44520c4c077000e0624086c29f046e043488a4189800e075c0cc8a2b06861dfc068852d021a28dc48c819b29ea24a45148077016215a49d340d1800e08dc12681d70332062451580d1021a0d0c8ae854d146e28cc11093d8831304340038077046e0772068c199021a001c03b823701a2503c4c840d181a206640868343000e075c03b818914560a7c0c693c51096212442187e3104a2404bdb89371256293c9859403148506260688199021a0d0c003807727e2218442c885b0fc64a44421881d278a07940c482d1059606fc85685451462130c8544189800e01dc1a193f110b24a4442d881d10864f140f288c510c21f8c0c4810d0686001c85682c905b107960688199021a001c16280770b06164411b9129280628b40f2912b05b618fc9858a6083cb06641a18007058a009411b80170c3a402451d80df088a3baa068c199021a0d0c00381d700ee08dc068823103ae001c1a1810d0332034403b823703ca28ac0eec29f225206260c484490455034603b8993133a2644378829f2716064c0ee884b1092210c4d28857104a216428c940301a2108c775899484632924519877f053e5bbc7ec82d720ed07960c7810d0686001c11b877f04263d048ff93d8833308e411b839d033226cc1a181e5128208c20f2c239046e0e740cc8007031202c40f283430efe062c1cf86ef021a3d04125824d8c265cea125d3dd043224ea118c979133907960c481e5045723c400341e5847208dc1ce81990162075c4c983431366292429c89391422062c1cf86ef021a01dc1e282350892469489490fd14960d04178877d2b7906260868a29000d04361a18007058a075c11c8237076a0ee45328989132503463bf972d27e2) (q (ReplayFast.packedGroup 6 0x219c43b8895065a0ff44d884a50f46266c7948f3107e60fd42b8800507d51e8e43b889510f61e8c19e954d049e27ee1388eb493f314b42b2856313b755a419684d6924f171c20948cd829e3be23b9d5691ef91576af4802c829f15940a78245046a26c429687730eca1d742b1855d09be48d449981510d921b0400e828d25f625e493082688abb26c42b28567029e4b6c296832f02aa26242c384170aca159c96d876f041207e4146841925f215749c248018eba249a2f1cf1b0b76168c2f188d1119a21bc46a8f0f1e96276c7b889a11001276e16a871b244a3b9c4ed49f78a6230320a5c041029526560208e5c829f26c4252852d0aca158c4fb9235024e26547348eab0082120443887d71b86053a4cac9f70aca26c42968563246a008c09384d92b2e26543b281ff0d8e0e8478289b1094a3c3c0218eed10e20b143eb89f9029e39fc16a82c71d1e56cc73749f993621294776852d03f207fc0ea8eff0ac60eb41dc8d8e93ef0cbc4ca49f589c610124f6ce931d7e3ab47558e451d6a3fac271906493d314b42b185670b8e4aa400d8df2937b00eca494411821210424cac9ed137a26542d889b10a5a27a414889890b0e17ca4f4c9e907fa10624f8c32906c527b64de85f1136214b410281f90ed6135cacb89eb86c650141c449e99e0e26f44d8852d0ac6159c2e392a90036137c6f98f05137a171c954801b0022105474f89e59362129410481f91dda0b14091815b01bd275e4d884a51dba3b047ba8e410b5e09cc9df4995936214b44eb899493c716b4ad049df82aa00b24edcf612b3a3ba24ebc4531312163474449c18d1a1a3c4e08eb493ab15942b18f2d2ad23e224e5c5650ac63cccab48f94938f0b5411e87f90fee230c46a89c58d7215dc46549c1ab2e3a824decedb1e3626144d884a51d3e3c1413a93be937304ac79a49b584ea3a7a4d9c5eb0ac108fe008823e9363159403449ad8d7e15824d5cf2d1e5e115c79549a980a2294a4d2c0e50c8a187494f49a1807e5efa4cec5ab262d266e79884e31e552656296844a93272cb429d8b3e932309f403c498d82b64fba4c5c2212fbd262626f8f8109ad261e02980551d9526162cf85a31d81260e346868f1ed2565c794498186ea1774472497faa662d441d58b5292631dec1dc861d135507de1c089312ada0d7c3ab81f692f31894317856092e7004c9404967808a510a4aac95512b72e642838d3292ab14042818ba092a325446868953996a140c5bc495196ea33142828cb292930f1c3c8869e92433814a4748e78a0a140c6e8465b8cb6228e4518bd909f62f4a451c4fd1145235e2a880688cb7372432d8bd491a71a3c2d287170bf61ae4473921f024a3c92445c12d096e0faa04bc5af0086025a3d9c00f0f651ffe10f81108ceb1e1c33a47c981c624822adc21f01c61e1c2ad864711162214a0088290f92236c95d82f702260444a86867500a600c42fd859d04f6188446988d7243e1ffc3d687bb290a504403c9523031a258a4a0c5b10c7d24ee67c8b89171a13e468144378a9a031c21b844c80d3323c8fd8dde80cb01a403249398f0e4d7a49bc1a50e125b0a246c48d09ad24d6056860f057d24ce12292d90b920542497c32d06bd24b607e802c92570ecc9a44929a8f21a4a493c1f907bd2496065960e924718a415893710ac12486239821f25d90536238964c80030004005814c8bcf1bf439c45e5a9d611143d8411d818604722b6c5e70ada179248ec0331e6d246e2e5975e8033006498e4919803249f2488c0192791242e00c93408c53006431449078032522a08ac019022907a600c81e88e030064380447f803211fa0d1c01903451ee600c87b883c300640f048f980325d0247ac019283523c600c930491c300649da48df80325b3a440c0192cc521f600c906c90cb00648774849803229c2423c019140520ee00c89e8810b0064042483180325aca410c0192bb5205600c95d08fb30064af1479f8032577a3a3c01928c11d0600c94e88e4f0064a7c471f80325322388c01924dd1be600c92c08d5b00646ca469380324d3a33ec019283d19ce00c9448819b0064066465580322da2316c0190c59192e00c8ba68b8300648f3459980321be22c7c0192425162e00c9214805b00640164561803216622aec019010e3c74090454f904249fa28cc0392465144e1f29601007a4cfa0e9c55303a5120e1c488ff08d5116e2a9845288b3149c6f9443f8ec61a12115c57f04550fa63bf8a5687bb12bc24143d18c8e254a1d2c5a710f90e5623883dc872300f41fa438f80de57620dfc595037d0e16aea8e9a86971bf4b4743438076259a1a0c5af1be10c8e3c8926085e308843a342d9843a5e0a0b7c16f108d0a8e2a296c88543195421f400f801e3c2a126c01905da01dc98440578aba015a125c6d92d3908c610a93008457161cb7e41e589a2153a0eec3cf186506fe36d8322833303f4ba1419586d254220c4d3332c4505864bd9067210609dc7d8410daf4e4232012ca392235008600c8239046a3aec2ca85830b22162c53540178986052a003c077046e00840c4940f021a06240108017000e01dc1e28239046a15545108631049608aca09855d0326009449280e3043e0654058819913ca192c23794df0fce1efc0b0929110860d8c482926d067e276a0ccc10d27a6001a0cac007002e) (ReplayFast.packedGroup 6 0x145426d96091b96565c76446959e3614444da81508bc73b4cace8ec28a23144474f45159c263c1426685ab0d5621b446188710fae219c0928041084a3df4acb8f2b0d1e3e2c02b954f2f2d14467328f04884b3c142668041028e001478a856308fa48ecbd784db2b690f9601e927885975c0478241ff80be0a3c9c041f9aa421442097c473195101567148055025e3a7c13e8565030e47ec9e08f7500aa3a7c4c394f2812f1a3404b412f83f23a7c02a80051e2a56fc13e80351cca3da409787ab1d0507e60028f150aca1354034412f9d523abc28a40e9800a111478a405580aa38a204dc3ad0d2a08ca02ac9b1094a3be409781f900aa0cbc79140558eca15940ff805517da060c7348e910d8e0cac6fe8e7f07423a0c3ae8d8880ab001478a876503fe158c2b382cb0dda3b047348eab2b7e1b1c195818327fa0f940a7805518063a9c1d08ea117b22fd45fd897d25d6014c3e787d10efa36345df838d0b4e1e5407487a703261c7421285e301362432376c76503fe1bb40c184fd1d223a0c363832b1dda383c73f83a1075e3642376c0051e2a1d942b281ff125e56fc363832b180626741d089e50ed62efa0fccef9025e07e427f87c509f625c42b18bf10ace2f544ba86cf000a3c543b281ff05961f4c7608e691d5656fc363832b27fa053c02a8bfd1d4e0e8475092eb00a61f3c3e88779177a0e342d0879501d21e9c0c986ed084a178c04d88fa8fa7001478a87650aca07fc49795bf0d8e0cac5fe899d074227945de876b95da0ebc1398eed0ed51f160028f152b620cbc7cc8ec109c623320fcc7650aca07fc0fc8be903061f14194832f02b63d6c1d08ec11eea31843e98d868f8b1d942b281ff1cd23a44363832b1bf239fc1d08e831b0e1d761d78eec83f3141c0028f1510020b2c0fc8ec12b7e0cac75a80551d421f143e741f9800a3c543b2875d0aca07e40ff892f2b7e1b1c1958bef07422eec4ce83ab07be2f1a4cecf4b1ea639fc2d797d0925f3dd474884db0b5e4bacacb89b890031d942b281ff06520cbc0ad8f5b07423b047ba8b5917761f4e1d68eec8ed73da42718514840b10642e385f2825f3be44978329028e1f4c2b291fb00d2056c102899b1d423aac753812f006e488493c85ab10ce21b40928891118608cca8b8f5109fe13ec5ae4205925e0ca44ce89e5100215948fd83890aca159c3b5820506c64b6c19d8ef51e0e276c78849e58aca47ec13793c11e0924be4ce86ab0aca24ba4edc4e32f69275e0c18f8a933b26740028f152b62275c0c18e7493af39d47c58f04933b565c77a49838afe17ca3e9c5650ac615c434489c10d1e1a344ce89d723f6060c3e989db0946049c975898293b726744eb8183006a3cc476a95cb069e276c78d8281259d276e3ae81f9051a0f7c1c449d78aca158c73c499d800a3c54ad883291e61266e0028f151d6a56c473449919ea6565c79347d3806a3b120c0c12d03011eae3d587d31c65262697d8362930b1894341496fab2e3b82497c4db00d123367ba8e412b2a560a44cc2d72a8d2256254950490f7017c43bc28d2a39178e029807502123aca19ecac3157e13ec563414f9d6a138c76b4005936200140a88f1b029e129419e8ea32e023cea19ec005067a054478d86eb0bc63a7a19ec14f000a3c6cad489b1094a14b419e8ea31e8a3cec4c4868913390cf64d880051e3626142dd852d13121a2419e9531258d0cf60028f1b130a26c425288d1119e21bc46183f31c7a3dd20c0c1812b210b2e1658041006e386a165ce83006638b2127c2cb1dcd015675a95791cd100162b288cd000a093c43b841500aa013443d88952ab62264497896f00863c3c4338125132238ec715833d1c45264613e953a92df14547168271030e00d403c492f8f4a1ebc09288711e1e14547948f69067b0cf46fb489590ee105400288cd112a22664d884a51d563b5c710818704ee53b244ac87700aa093c2b2856725b6006c02689e90092105446689d713ca3d0c716487b93f226c243bc24f136214b42b2856313b600147ae88cd029e08143b5835f1d5a3994138827d1da227bc718424f800a23344d884a50a5a15942b19235024e007402a8f5d0f463a1a02ac5650ace249a002c8cd1362053c252852d040a15943b58563000a565c1af8055246a049c00e824f1d063ca40c28877067a3b3c2e489ef04d638b4755826f27c654e4950424f8aca26c4296856300aa48d409388cd094a093c3d18e6890ef15945d78bad17651e8e0c280412779093e2b289b10a5a158c02a9235024e08140a7876b000a565c1af88cd094a16bc732827104fa267c73689ef1c3501560028f810d12571c46689b1094a093c02a8f2287d71ba493c424f800a1dac0a795c7040a565c1af83fd119a3ca47ba86e9083223347b189ef0ad23b3c19e8d6a80ab1ba42d5896e800b26c429684d909ae053c102876b125e26c429684d909ae2334002824f094a0cb44f780551d6a3aac7508e212a9a00dcacc405580aa3da471d827d1cc901564d884a507d63ca4716954d030e015413e80352ad622621f5c9b1094a010c787886710e222443d7954d1c56061c02a8990849f26c42528ed51d263b3c1968f0f1d92219c448954c800b26c429684d709b20ff41968005080a27d44cd8f69067a27ec127880510de3c3c75a4005936214b426b84d90f2e))) (q (ReplayFast.packedGroup 6 0x1ab41d1496f845e158218fc007005a09b40ce831f13cd259e09b802c92931c5438d9162827b063c378813c90031c0440043c987920c64288802c85730c7c15c802c925f5e248c6491b801a1fea48cd08d202a0b4c8ac490d8e8223ee057802c88a3032422880ad05c9148e3808522919b1d643b48682801b00e440987bb0019077e6aa967503bd225e6d083691abd2246162881f08d5222e2d695fc90f7342c8a7486b8b1613b2425c0c3005910e621c802c90431584408c64d1309200630584408fa75aec1eb47d18e0214a2230c03908c253c23e7c1212bee05143a041a183421f160ce802c8f571e642b647a788fe5a6a0fbc31303ed1e5696a8605089d10d624384348eeb063c3bd83b90a7252549bb930c8ee70ad40d093e520f9026e2a0809a8e4b1abc2a087248edf019c031814e8ed711b4561476585024f023aec4d12ae5104601b84108e3b0174040805b04111c462d793108ddb13349e046b98d721bb483084c720b11bb625784b120b91ae682f90628d3f194440384672d191a5636089108ce703fc94645e387062082002c0051291019600280648b770014a214573800a259a2b5c0051235159e00293368acb00149c94563800a4f2a2aec005123115660028bb88a2b0014bb64513800a5fa2288c0052e1d138e002869e884b0014bdc43e7800a47c21e0c0052bd50d26002925a867f0014a0442d1800a4d42165c0050e210926002941484670014339422f800a502a105c00525850826002922c83b700140ed41ad800a3fca0d5c00524d504ce002813282a300143ba414f800a082a074d4d52f65026e3bc96908123119ca1e4057800a08d4394872f0c4e4b642b04055a5a61b2a002c0051e2a01547828f0d00ae0244058803d2b761054074814f0c2639a475695b1074a026c9578eb113da219cace81ff243e3a9474b414f81d23afc074805500ae0244add84151e0a3c3401e80051e2a110c04d8ead13363ac41fa84e3012a115c433879710e60f9c2b9834881d3015c73a8f05012203a477682d31dfd03a60028f152b623c142d78091007a0fdc43887fd1e720b4c2548f52812302440a780051e2a56c478284a91e21026e02b8f050952266a048ce4d01223c6c04d82cb02a102460488055082a3c1a048c09b1e0a010ca698867024a1e5c0028f1501d2053cad880911f1206ac4fa8ed28357001478a95b101d23e2402a80450ede08d402f89ef03fe0cec6fb8f2d026e1572048c09b1e0a010ca6988670f2e3c34adb8ec71e1a3c1404d804329a6219c439879708ae0244092814f00aa1dbc10481ff20fa01544f7833b00be08d402280a1005a049c09b830f1de9053e02b8e7481373c1404d85a7000a3c542248ebe813703a402b8f0d1e0a001478a809b1e3639d42dd95b11d620fcc433879703563b2c22b814f07cd06ae782809b1e36015c1f988690f3221b4461899b0b7639d4a988ea3065e3b04346953e8137015420a80e9008a015c7868f050ede026c4f781ff06763ab47588e6913360fcc22b8867024a21cc6fb95511d423a5c09b80a111f1026e02a84151d263ab40748f0d1e0a3ac41f992532b6d015e78280051e2a06ac25b80572b3a110c074809b1dda3bcc7248e6281373c140d584b70082015c1fa8867243e03a40028f150886567423e80550d2a105474b89ed1d7e391415282ed03fd015e02b80550d2a105404d8f8d035a3e1a04dcf05035612dc02a8695082a01041fa886710e21e5c44887d701363de471989f52a9a3cfc769887b1e59026e7828041035604b425b83f510e21f5c3fe8867024a265402a8695082a38cc0d68f3d1d5a3ce41958f4d01363caa0d6cf05035612dc02083f510ce224443987971e1a138c22b8091111506ae02b8f23000a3c54adf8f10812315dc2ba81ac80af10940488f050b56010426683f910ce06ac02b8ef4835721cc3cb80550d2a105478680051e2a15942b18239061255a44e58f7d088616c44ea822f2b6e0b4476a860513de172418b856081233c142d58041099a0fe4433887300aa1a5420a85650ac6024421281ab00ae08bc0748e4e845f3c342b2856313aa55444d584570ee5015e78285ab008213341fc886d1186219c09288710d1e3e2c09595592f2e0f0c02b954e8357024478285ab008213341fc886d118621c43eb8867024a00140d5868f1f1604ac2b582330d72083c9c341ab884a3c142d58041099a0fe443688c310ce21cc3cb80550d2a105478682d12b3a27542fc81ab0d7215d428a8457035b0d24004840281233c142d58041099a0fe443887fd112e06b41e08091045e06ae21281aa845f3c142d58041099a0fe443688c313821ae20d5c717132102461178f050b56010426683f910da230c43887d710ce049428885590d1e3e2c09595590ad60cfc11986b9041e0f0c12481ab27c2144c048884a878306b41e044259e0a16ac02084cd07f2219c448868d2fa2222c27f979687833c142d58041099a0fe443688c310e21f5c43381250d56015434a84151e1a109428a83a50bc627bc19d960913aa5674168c96f1ddd06b678285ab008213341fc886b11aa21c43de8867024a1e5c90f86ab0ace015434a84150bae051c78680051e2a15942ac85630bf6024c408924d05a20a9490883c10de6199433580bd01760bb4071870d035206b40d5958d08e207fc2ab8dc928f6) (q (ReplayFast.packedGroup 6 0x114a000c495212a126420a8aa1092a17b42f48aa7058a11e47028767266a208c7ea944106422a848b885af231a19840818eeb11563c3c43888690fae223423d85692332520c82784c3030600046ab44798206125424c841522e23f544f990e68803115c23c84012aa1126624a917b2bf212541628aa7212a46342f685e90cc2040c8b88f0f10d2223423c8457230612642f2933489330b1449a973a892b23dc55084991c0a1054a208823266a1d9c2f685e9058a1254190c8c106424b5224ac8f71542126470292610f1a1054b098aa70ca657a403582350bd23bac20988ab019e112c24a802c89335cec1628aa72bf217b42f484990bcb1794acd88c125aa49ec249806889330b1447b8aa701425e7c341878d09322a8484688e9048a22b411a85e90cc2040c4478fb10232045c0ff89e5184221d40658b9889335cec16288f7154e0284bcf95f90bda17a453a89350bca566c96a80cf093223e420c4a7585aa2fc447b841910eb57e44f7948f22aa21d48ab48f7ae7629d45f88237154e0b14a9480a126065464b5e893518423ec447b908693e3103c01648f7846e2a9c162952901424c0ca8c96bd126a308447485a711ee21c43d780371542040c46696cd20ce014c75497111aae420c94789f10711223e8439089111e422a53acc0d05aa040c53a90d8981b2a9c5f882c526065af411b95290142546449a8c0d18433bac4748aa71542011408c8117082a0204466969b005a06740a7858f071223fc8a2914310eb115c32d45fd90920e2204cc5fd0132115c43a95b6981b3ec45facfd505aa3f2a5f8d08d22b20b548c64bed8c1a0af25cccb69173230d41d78c4c97d30f2c2b08a1d067e5b52447c457111d2f4e3068150977f5fc45e44bbda27e420c16a914e97775dac8b84b51a10a457c7e5828116a12ee6842915f05023f2a5d9c1770dc22eb61898362974f02a416082bf033a194c47c4b99874e0ed46204b8992fe2d8a5b4c3b307720eb46be4b5d8f1a1ce25a8d08522be3f2c8aa85a3006a461259fd08521b23f2cb209152934317c414d49918b7a26822b3d0851322454a18fc567063d2cb676f82c71d352c8e212833f066d2b4684182c722250b3684682c72235075ea6181d705a60b3483a4aaba10a4efc8a946a58d4a0cca551c2c52a4a2a8a554d13f201e0b4c8414aa79d7a421480882d722c129b62fe8a6c954b420c732914092af1e344ab4aa39dbe531c7254aa181164f4254fc041206520ce419916a953b0d7c54b87590ed2483a54dc5a92f8d2a66840908f1066425a54bca1d06bd2a56acd844c9527080434383048c2318442b043e787ce0a4a548c48b09d92a3eaf784971a0d2a365b684fd193d29be2d88a6e95170f049424a8981024e8a543cb9d2e8e350a3c1c7830ef23832542c5ab0b5e4eec86643e78b920f9a541c42509c6136a53fc2fb052529f69d0802c8eeb18743ba4a7b9c0e14fc2988c64864b0c940164a71a4d2490251fc5c72fcd06ae0d58a3e906756e4419951694df159431f44ddaa561372535c7092c8929a64b9881e8b2318dc3138a1c8b0716442c1863e94cf10cc403443f8eae10fa531ca63052d299649983e694c7550c20d4a5baa8207d452d4a61a5a2126a52ec3830535296eb46858507cd2966a5b938e949f28740a849e9879a0c0483e8063149d279600d89e48197032c4f440178082005a52bc2ed00ee0f340a88305143a17441354a5585f20d8a528d001278240a2527c93304d5292e97a826a949308541088aea86a708a41c48353029d132626484cd218d28e62818a38948b132435c4a438d7213348f24a3b947636e2520c601147f1c0c2b049e58022279251ece550dba158251dcbcf09fa36c251cc4f9166d27e64fc8dbe946f10342ea4a119aa628446db4a3381b2012a4c9c9930a5e14c459a4a3184362ae2284c53b27050c36284830d0ad928b60c381851f5528ae2ab87012db928a62c68794944f5304acd451b8a36113a512cda717c20da46b14a239bd237bc29f8c5c944331cc29d8c6c943f130c26284bf23b9287636f86db0ac10cf6a96833c9437068c294460b8c16054250cc6e302a1285e7908300942b18142b04a1389c61582508c3711791283e1dc8bce941b1274b634a0b814a0402504c935089d281e62483ad1af1280e68d836917411fae1ec83db03ea1faa4fed37d2c1d27ee05089e70575027e04f80de93f335641b88bce9397001c478c1fd03ea23c40e849b9939626e24fac5650ac127b637081770a221c7a4f4c26b11ea163c0a749e5803a23e2447c5a7111e23da0eac1fd03ea07524edc1cd038e053a24ac48b092a155a4eac00701e6275400c49c193820ed41d98c5e93ab194c99a9441045e3b8a4e5c3b5263d27066d583b91889120614692fa84130284104946280f7060c240929d00f526e656883b91645159e32995e9008a23e41e680071dc6159c0ce858f027627bc1d087570d091796050860f1182179422044b7ac160ecc1da8c12859712dc9e04209814208240e48067059526d636083388f571eac43449b1864a15824d5c0cf0cfa50e24cec72f08491ab600386ac93371684b0649918b46178478b88d092df16c400385e90f2219e44b74987844e04824c2c34f2a8525f6394872f02a125d61c1954292e3014c2de8e1c863f011402f95c50142161418f82ba8d5b) (ReplayFast.packedGroup 6 0xbaa6c7c0010ca627940468d8d808a0baa6c4cd7900d10c86190844e9af3113c2208bbf8a8a114a0a2c69d02892a5e5df8d78948b2a5c11a835a896712cc52291da9b0f32d464e837716dd360e1ba8373174135f61ba837317b12efe5df837306f236da6bccca3198a0ddc5ba48e1ad7e23826b5c4e309dd358e85193c1236928466cc8a109ac30da46b042b385660b924d8c00713620e8a6afc40f2c9129f609f814e800329f406a80009ab322b413b8e269aa70c6c1cf4a7d800229f41754d0b86320e7228fd19f212e43a428f917299c75abc32543d38efe0f4a5d3d3b30ac12dfe6f58d8307563692550c6c30c9526c615889b10741137626e83369487162c27746118c96184224bcfd121c609cc84840298052125a25cd1e5148612e435c4a7d8c6a000251ec37719e928de1848392937f2e34687837719d1255e51e815080434ecc67f4001954200840009792929f354c5c1490da13242f485d907b0b0242aa46ec50318f921d63c6873c84970f2c33d862512f2287419f836283a742144a790d8828b1a6c0a2419599c633a205cd7c51f6100860e9824b0ca602e4b66819504de21d4be080110036008243ac64f0c9a1da41b1834704725ec433ec5ed0ac102e60ca867d02ee02e233ec24b0ca609bcae08769032a0d1c1b182392d0a192a125c24b023e033c0618021032918b670284188043000401080b919fe523c2079649246d0d9e3169084849700041258195082a21d2125c421049600047aa845706cd18b6776915288af174c20b41f9a2be40448429115012607e21b3ca370b99092e003843f0d020654137808704964e1499a8d97174e115c771826f270a4cd43408195087e021c6cb8ba708ae23041b3800701020f2c079855d2d0211346aa84168bcb29f45c143679dd6520492c867d0741092e340808701023d540ca96810496046408b80c31a15092eb6895f7068e2eb41b18561137e0c54301890c832b50740ca8001170633b4000850719d108b637f95b2832b065413783cf071223743c68001017208b467f83670bd21e34b0a80f324c2092c316436784de0f3c1c483671cd617946ac48dd8f1a09bc46e8e6b0e6d074e3188956832b0654000836704de173467f822d0bca585407993030ece4bcc20b85ed0bd20064b2588cd09e106560e9800119c606520e9c1d316fd356686b8cd9048e333a5bfc00119fd0d9e1b9836716fd06560008b8d1a1e33640ca8245048e4c0c6674d57983e0edc68a49d58dfa05422f2d27110b24a442f2850713aa2df22f2ccd119b6091c2f24d5397260eac5c04ce3ad0e3442632cc3b16a3141c6714b3f82a6055c0164a7d97260edc5a649d5970a31945bf49ab9f6654f47ed49339266426c8348279215d24ce6a9827f04e243fa490c38910eb523c2e644e789b2139c20c47bd8b4e43d430f41f9807607e2356c6ad19da0dcc5c846ad86ea0de45c145e599a218e467a4401848a099c1e4c8ad12650c7e4908eba81731734000c0010c6200041e4831f288219ec2d880b9283a17a44ea94b70d5a179400080b9079216c418f867b0bd22754a5b8aa10cc2040c88a915908023f2c8428e05167e09cc86c431f87920c7c99a81ff01720004022941d000e02042f48415088e159c06980c312f229f45cc4567a22a456486c91550132455a1e4c3c90172000455082c5087e51042b38605296e56b4050930313560e822b3c3c9288210fc05c941d1542198408193352f460e8c2b385e581a62e622b3d0851f962d442d180351c0a125486c43c987920c7e05c811900020b14a5b831f26050f262b38081017210fc08c8045283a034c0038b9907460e7c0fd83c88acf5e8c99a80b900022a843308103222a45642b38e050803111c8aa840122ad159e86c97f30b7a19842b340b9823e21d405c800103ae1814a0e8007058a57dc3de85b10cf619e42f485610bca08bc5cc47bdabee02e400081d70c0a507455082c5087e17945cc83a106260e2447f8aa888af0e8415a867c8173000431895f72da24564000862f03ae18145518007058a02e433d86790bd210542b095f922aa08bc289865b1182115c8ab40b983ae0004302901122be02e420b45e597ee5a349b540b9a10a168c8ac80010c5e00ec0038aa10cc2040c8a98f0f0bca15a4438915d0f7a110c7759157012a02e40d48d550a3e43626aac5d325ba4b6c45585611f0a124c2ab4d53a1d609d48d747b18f62155a65bccb71815346e189839c9a1b16d43654d0b8796163c016814f027e0d8a683c3892759340e8719189223e460404c917699f340ec86d979721d1327e5ee8bdf0a622f92546ca8d194531a61238bae98cb091c31c4c618a7a14ec60948498f0a3f62074c0e929a1046e424811a989b10943654c498a265f9c2b04a918b165a6cbf386d912f105c60b88a908dbb1b7451b4c41a1da427413a91b6986b09e413f906a986709c4887498f8682263a610c6532b813036702841694eb403c8a691410e6e3ddc86b49f3a106450473287370ece105a4cdd08b21be09c48a24971a11a45a482391eb11ef42348708271228d223e9518fcc911b404c84382c9222d21d6318800180021a02297c52f18d11f5e099824909b51796bdd96008a3f010c2de8275133511e62d1803508f112662c78388892b09ec4b8447b8af6161c365447985024612190c4410a3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x158c4be83890dae253c2e6806903ae020426b96d110c9253e1c486d7291e48dc0bb806110ca4d54702880090cb0e2443297cb26ea0452432cbad1e4107e61c483cb00261e4c5a88673071207e43b086e106aa0d442e6806915da5fcc51a8b992bee0e820fcc0132e3e1e4c33983890dae0f2c2b2863f0afe07e42e6806903ae020404396d1082e570c385832902aa0d8c0168e05015a119a385c337062a3db20fcc389079619cc08186d7291e48dc030870b008e0ca408a81390e820c7c3b984070aba057cb1e84d1089a566c0eb894f03f11c2e0bb801307961e4c2b2863f0afe166cb8f97cb20162eb43858865044629a4555cb99129f253cb2b4a69afe62aaa385c56502a23c8438581d72c7a33fa339c3890dae0f2c54886270b2218dc2ef86730e5e1ca436386bf02a201a48f6948e8ce70e2453497cb0ce52a461c483cb00261e4c5488b518b6a18fcad2856503ae1b842e64a91871225cc36b8a6903ae24842e68cff00c248dc3708177094a28d408a8367032a5f2c5d6894f96a2253a534c973071229a4ad98313066e011c2ef808d0ed2527a4c8d0571a25177e97c8a8288b3116416890db210e264482244598aea16f467c42d18b42177c1fc4013800225cc33080131b8600147aa845905a22a4254eccfb15f611bc6774a91800a105c6e1845900261894317867315210b4640f95b30ca648ac9ed8201175a0b42548c0050cc200046e1801308b20b449ed8651000e18bc3c881e100c20234b93804703ae33fc11596ae85a30e241684a8392e6011c04688e1065258d2339c8010927075c2e644598026370c0008973000e4be422c881f05f219cc249928d08125e146de80688927004c24986738002001421f8c2112e6370c0098459103e0be4ad986250c6218bc003844d100e19cc20b4209aa82082215cc23705711c7600d871c80af18dc02b4019800e0062488c00712211ee600387b894b70be452d4a0d80022832127c5a9049d156e239855a823b03bc08e4907aa02241a41dc6e1107508ae2c6822a8e4f001c39345c1800e170253acd591ded1e0e3818d528e0b1e043c144358e0a10d23b9c0f70ee519fe3c7867e92f3001c4bc4a6d88e24d1a52bc0890106001c01649e5800e15821e4c2450791157e2af947a939b08444e644e58a721392401c77b100520f6107883c8f970f0c3e5486580024ae2400d34b291d18663c086188d470ec4351471fad7e1c7a3d8c00710c919ce3b396c51aa91166002845926663032249c001000a25ccbb48493082d196e77685bf932a04ac8404493800e174c96d88ab092625e2289c4671c09120e819903f05923fd222cc001000a4be40098007082e174c455876712f21a6cbe542d191fe29d2002c0131b8600044b980070b6219e42f482d1000a0114a4e808d280e017402f824b071100161688001082a17a400986790b6219ec6e18973000e25e431888110906001422c844d0a260afc0eb8d908a270f1c4f2808d008e2a0c2898a17070227ba289d2090f6111662898001000e17a400989790cf219ec2d882d11022120c002897308b207c4a024513800e17a400989790cf219ec2d8841505a22044241928d03ea5012241c001000e0e241e58a1d062e1094b1a808d008e0cda168c001082a17a40098dc312e6001c1688045293a2a44536897885a3000420a85e9002619e42d8867b1b8625cc00382d1078e0f840f881f303ea4a344bc88110d1200142898425067e2a744f7922b057e11642e6865b23f62244012888d22fa16fc02183ea88b3110c400845885a3000420a85e9002619e42d8867b1b8625cc00389791022120c33982bf17d223fc1684673879a2794212833f011a011c19a44838cf616c433c8001000e17a44bc867312e6110cbb4880114ae0afc5f4848311fe173477b8e5494af0f344f28a5709c65c12339c4150bd2001c94686730402081cb468be91892120c2e64dc38c6a004a6d0c1cd1b4129b65368db18d8201a26d0c1c70ae529b60588339066607240e188ed0ae516fe84490670b7e422a34ad7cb05f2098434a4a09862e0cc2168d083201e45048a19147222645140498a6c80b3355c67640138d02016420a88cd0002001c0098045011a006c02e805b00be5a6ca4e922b05a25cec2e642d1aa3224d416881cd0895004e3408059082a23345538013141250140f984f10b99282633086ad1242420c807914f2282368488946ad8d5a5dea009c05900262822160c1f32809004e3408059082a17b42f488230002194c33989e5011a004c6d8858d05820c6c19083a09b63001c3ca4da18b5e3c3c922924c9b2317349798cfe936306744d84a1f943e3efa40cc68f10311e563ca85609b1f16347b6499baa560ac4a394611a112422c833908d0b7f026483a4455800e1842201d52b09b5016634085ed000e363c02c83a591d21934325940505d60b8c0f886d32aad016634084151b220e2447f8001000e016402288cd011a006cb4d82c52282420c8fd8eec80b336446c782c505ca1a0420a81ff071223fc86b91472282453c8419143201e01642df95471e1e0e94433899b0f2e183c0568403080a11542708d889b231a046c781ff082a23340008d91291e0b8c00382eb008a0284046858f003a58d41a3832b065236667b680689b2b554c2274d918d020f2c0ff88cd00020d840fd81f30ae6) (ReplayFast.packedGroup 6 0x54f480989bd22e5166e4ee9032875730e462f83ab188907e662c8c5509fa2d5a0d6c57f0c7d04860d681f90242117a2bdc46d114504860fc81ad044e505c99580130af623cc74680872bee0484958874101de1d5ca65956e8af707e40d68227265615ec9588757000e57dc09080ef2ade0e8418c80870e8115ee0fc81ad2656089c09080ef103e0f1cafb96d12ba6505c009971f0b06021c1f8855d83ae33fa1f8c1210e825b440aa95c309161f3c19584da8607409c8a686e522a106b60fc81ad258a5fec18192e306723d7c198430383f206b42cd83d903ea07cc1ed875b0eb20b140098303256a172420a8a3f10061b5c1b0846915da37ec19e8b2706de0de42398bae8607166c0fc82e10c0a06b418f8973078e175419c8331136a1574ab783f10af60c0a2aed3e70fd6157419345d58b3607e40d683d903e20f6c3ad8759063e25cc003804725f2023448380612ade1754369890a8b3707e40d68ad92ff6004c2cd8e512e3e3a344294ad992e60f1c40f95b30fd607dc2bd491ba12e449480e8e7b22e5214e009885312362c9c99993850e6e254248dc02519fd214e813846b19fd166e00981f9035a5fec74689730b36214c3f5881e90a71cdc429891b029928ee23a844c9237105c42ac40715d9166e00981f9035a5fecb8f8e8d12e6001c97c805f25ba09a40fb94812b66166c4298b271b7a105c813844d099e22aa429c0250dad166e2358802871757bc978890a845b5a6c03441b198a62b642378c6a829b2b9c655812f95ce053409741ad83f225cc116860507020c7c00383cf002606b4162863b0c7a166c51d92b52d6a10542e285870dae2154ab7838b0362011c04687a700b60cf46fd846918410eee5a88b2683631b5c2ac832b0d9612940d884431236118c59341b18cb616e40d883bb2a7a214c809800d2089246e2eb86130a5a110c267846309d60cf46fd867117d12156a438a93164e28fc19e8c0d1bf515662ac865b066e492c8058327071621548099087208a090c0d7891a94d3128c26b4a3b8b3606b41168605060527ce40a846893df1be41824855aa7a0fdc7fc903310e206bc42a83ba8ab315644b8d013007241122acd53d0ab10c0e16286d70bbe25cc009841700c20234017804706051b5e846953d22d10c0e20b863b000e0c0c48591ed0dba102457689f31bf50c0e20b8303164e521c203956f00d20c6c360833686070c0c36089510bba58fa181d00b0605166e0fc838108b31d9c4f78416835b07e44b9822d0702001c40f95b308b218dc3c781ad285e4da418d86f888b325cc40f80131d1a5c7cad292dd0b3616d4a43801308b2177c36b8c1d14751b5ea5897f5190d1166009891908b22c9a2acc03d1ff1116620b8061011a00bc023900b14d225c4181c55908b108b60fc82e1002608b43c781d707be07cc18192b5147e1732181c1f9045a075c00982e107020f1c3c783df03ea0c0c60294b10bbe312460e84430dae011c197808d0e7601843b18468845b07e41c082e100265c7c96e8e8d180a075c116863f0c063126a5885df0132307420385cc845b07e41c082e100263a34b8f92dd180a075ca5885b5045a177a60ecaff0bba053463d422d99fe264437284a5045930160128a3bafea5e4a4f9c5dd164d1566372822d8bba45ccb019096835b1e3c4b981ad045a1e3c18f83c725f2543cb2181ad27ce1564394833692e340641699092929f0c4c1d08761175922468428e6522a5196e842953d22a506c67fc9033210e42440d8865a8daf07642dc8c1d183e177460240998c2254f48b2916721b645a404c91168bbf45bca9e90928abb09844a741f98aba23fc0fc8a3a8abb004c2ae92b50b92171c2e285b12d6a07e4a47836104025b4418289730bbe25c436b86ef867a37ec2398a968daf2244401455d83f2157447f89f28abb07e436b805f046a0f2c37781f9010e105cb6885d31c0a4bd4079891112161574be58333062604dcbc09481005a22ac268844d015a075c548c6ad1005293650e88e08ddf07e437788ff14772aa4401d1412a7a420a2bdc31f00264be4a8792dd06620ce42bd85850b0e0c9c02b8a4d0c7d1bbe36b83cb12e6001c00992f92f96282419885b500ae0c4c1ac87930aca158431f82612add1b5e39b8f9115d907e6009838903f24ad42d896970b0e172440086d72da2538c1958329062a366236bc38903f2004c95a85c50bbe0f2cb4b85b1063e25cc2e488010b8e161cb5a85d706ca184c034833d1bf63664355832b0d8e2a441b1879305c208045498151053a11a4ab786ef126e37cc2968671150e191ca52880314751a568f7971b0a3f12fc822445988b21b9428f431f802a4b820fcc00703f20e2436b85b506560cbc1708605143a18f4624831f00d21b04b6884170ac2174c1b1431f8b6a001c91b8ebb063e1a54a974c4983f2004c1c486d705c218f400385b50c0a25f46fd8069067a2bb43608561082e174c20497f518432c9c606c47317d311c45a8cbd509fe37224bed48f246e3e14a97494f85f2244236bc389000e07e4315863b143a1c2c36b804705c20ca4b1a96d1082e0d8c70285d32c860aac4858747151e055403446d78c760e2431586d690cb29cc62c470b800e0e2450e85df0daf5f2c19b8801062e1c2c03446739c0a174c0c441f987120f2c36b867303f2189c2c88637093a)) (q (ReplayFast.packedGroup 6 0xcf221cc4652e0e1114534438ba6c221ac243838b09a257821ddc013008a0464046805f063e25cc0fa820d094a0944002881b04160b1420a806f09be11142328f6d08921544a47969b0d9a1da451488f9164e05341dd82c514520ce404c8439066e0d9c1b2829d061216ec6ae8dcf1cb634a22ddd17d0e2e1cdc20e8b428777141c066c76b08e62f5a03ec251002600145f3820b082a01142b987d7010225cc04685bb00ba062c06681c30b8a082c1628251000a105436b8dfb067a11c4239807d07be1d6c23483ba80fb09440098005008a023410582c51bf61b5c19e847308e2017c5f3841501621bbc40183890e162a0c2d8876926e210e42348dd31b3a31444a4807c8b8b21ac243969b071613443b486b8819b004c022820b04a215cc3eb800510361054116408181020332116cd99291e23ec1ef83370eb21d5c19392df2d35082e1288013000a105402288f30e3a082c08c8973293a132c1128a4d14fa16cc2f985c5045929f619b833907120d441164a4d84a2004c105811912e65274002871d1b420894022808d00be132c18f81f511e6206c5f3841509be13642d985f313de1e9c2e295c5094654dc2d9805f1a0e58d41958a4c8417004c0228251082a00144798a7d01861c742b98081005a0924435820b00d129f61288013000a1c74105881b082a01144b9831f011a52742dd805d033612842768068940f523c034457383fa045c2b9420b8026082c08b8081140e094400288f310362f9c20a8045018600b409982490fae13642d98445089227bcae2973b0131082e1288013000a23cc5f3804512e60c7c046949d0aa6082c38ec3c707960e242b3420b882a011438e820b09be066c2d987a72469281e1288013000a23cc022951100be4bec0ff808d0b6603cc3eb884a937b09244354737968e38342378dd6858f54148414251937a094404082c70e6e117c47f80070026046408b8ef7026601144254737858e004c1288117023202040228007137a0e241e38736937b0b1c003801304a2045c08c8081008a0f2c39bc1331095177eb13836d19b50b1e128801301aa0944163932b282e0f1c00980810e6e001c00981170232000402280c3005a04ec2ef89fb033a54622efd73b0bbe10e436b866913211cde003811702320204000804501861124016824902760cdc26c8e50827704ec53e45dfaefa177a2fec4e9082d0b1e128801301aa094404080130002011460682c7000e0cc42fe88ff229a451c89f8737229e030c334802d0632214e6708a072fb91cde89f91410662011419c90830b6a399450688030e6e2b44a8780a12b660c6447c45fd8662001c0098045062a212a163c2510102004c08b8119000201141c483cb000e030c2fe802d029e09240ce82c7246e26f4af8973b10a526f6128808107120f2c0098119022e01140038001018600b412492370bfa0b1c0a7819d10a65ceca8c82612866111404895c290a7177c21c86d70cd226f2163c045000e030c0168315022e0f2c08c814f033a092422484471dc60cdc2da8a0d02d241f44298ebb29c6104c16348538b6a000442993850c7e161c02b4c0d81a6004a602c36d1ae11ae622584690155159e1e5957c899701140e181c90b7512e69e0908287bb4f0c8b442518026011412842c78132159c6818611058e445c88c911d07ba4442259c4b90d72132c2594be98dfe0f025a8c5b50aca1ca431f492192423772592c5bd21b92bee14e94a495cf4214a82915295b3130c2549048957745a47818eec949f45044eac4c32081182e3c789d48c0f181c305497198b62b542398c5885cb110c2a2959b05c900f64b88041007a3fd20b6c46502da118a514d169211a463cb279046943f04dcbb3476b958a1dac55d498788ca118ca6081f504025cca2acc55920890fc61f88afa930711cc592491b86062c9a47dc3890671214e2c28d9727091d061e58a4e8d5b23d447d4617a282420c3a08eec8ac759cc0344559895a45aa1cbc49d0ac504be1cb8121aaea0c9a043c5850afa28a2009c0130eb6021c1ed86ac80271ab44298415010e0484009812f2c425b444c386170eb22f9c07784f11b1104be3568973000e04842ac82eb010e46fc429841500262f9c56c86e9025e260c15f412f8a3a246c2e685b308fe04ba429c0870242004c50f855910a61bac175845f15b32a9ca584a1f810e04848df49dd8dbe1b8481e8a1c925f4b5417346ad82420bac0908087237e2a9c356425184a20232490c9212ef22fe2490c4f91be9156649786d687e333ec2398cfc825f173467f84eb099e114a043c12105d6021a006c1af0019021e0978121154e33fc2e68381079e0f1c0038013089e2efc2ac80872bee5b44113898725e2574c1f880ef17ce11022acc121154e114c67f85cd002625cc18f8921080e38646c884cf09a215624c1c121154e33fc00985cd26565e144b989218dae35e44c18be70bbd10e684a953d22e104be1c4800702422a9c0978081010e248467f85cd082a113cb329237091610e47c2412f82422a9c36b8013124226442e694b1082a101c09785dd10a526f66898b8f09fe34124c1cc1d164d214ea5985de9037161c4c147cf83fa41f23a0d33d22a112362a2848d1215132650f953d206e132481c4143846e050ca9582af0059175640d84c1097a45b21f2c5d51ff2425c1f290868bab) (q (ReplayFast.packedGroup 6 0x180430b86d7296211cc1bc8b8c81c31064033979301c21732300c9c115f90386203800100ce03847028323152103867c880e12f51177e64188dd16c903867db85df01c22e421f0c6690ad907961e0856080cf019c21040b9a7823ec2033c1e5000e02e42d983e10b92181c300806900ce1b043ca87ec8c03091445685b30c01181e1f08245115a02e42d985c903ca001c35a80690d82192c2b0875310425cec33d8607083120862e48e9c8ea7172405092d508324b6c702929901211ad612288ad0b9216cc2e889bd0ace5cec2d985c90ba21a6c12288ad137a159c96a86b50ea6498235ac4cf08950f860b08aed03ca17a44a880b90b663e4425283e111fe5ea425c91408c0f001c03592db1c0a119c4ee8606866b2b1c4c18bfa81c30de41b78baf156a11bc5d440b983ca1ad4070833512a201a453a80b90bda18062f485d1137a2a9c2b3c653000e19ec3008a12866b038435a81e5000e159c57680b90bda17a403387ed066a021cb9b85608fdb194c2f4907d0fda08040318a4a80cf17a444982690036019c97a87ed103e2a9a3f6c5e912f214722b3c0e10d6a07942f685e90ace20844f487ed0ba20be4244801923fa1ba45bc818714591fb67c8922b0fda23fa4f4c5ed0bd2208405c85d105f2122400c8aa69043194c1e680070a3a41f43008201174d159e0f286b510fe0cd641c88fe81c31ad40f2800101620cd44a88069017217a44de80e105f2082419c40e18ca601a44a8800120fa4ccc07081f500c657ec1358a972c8e59fc1ba83731afa1e2c56392ef08de4e9219ac6b503ca00042b38aed017220849c089e905f2082419a89ed89b6137c2a2956893d317a45414821946a03aa2b3c0010bda17a41f088ff0ace21fc7c8825f13d20ce21f0c0070f220f840f993b3104127a6003815b02ba08a44f646b583ca001c77b8aa90bda17a435a895100d25ea42e889bd0ca627a45de85610cf6138a4f4c9bd1dee2ef4300c6530cf6180430285650dc227a235ac0070bda17a435a8561177a19e433d84e32b5d1ad63128bbc8cab05442b586e2834f006c00e81a700c9079621081e50d6a19542d992fb0171195632a86b50172079232acbe712e61ad42e48aa706720cccb9d8049026e56b432a83130412117c47f4a838312106253ec06b083129a694a8bee92f7061c0c28fa6817325ec05c4a2d9faa3ec416b8fa080eb00dc03a497d85da224a4a4c6270ac12426820914122a23e2c89946b583ca1ad407448a382760c9a35ac6b517791f5e46b873e8eeb383c27f8df88d7704ccb5646b58fae07922b8c6bb0ae21ad2289c51325b5079621081e512a22bb44848b7911461ba43ba86c7094a154451a963d16962dcc29991dd2782431a3bacb790dd225244a88aed1d1a2dec30e91a116f623cc5f385b30be611fc4be85c725e213ac9e688ff03f611f426784d316e64fbc3ba8b4a914724240f2895115da228c36384a50aa228d4b1e8b4b145a2dca451c90903ca25244a88e8d11462dea484c1e51292254457685071212061c53486c7094a154451a963d182232fc2998fb927823f92534c4a51d1a332c30e8fbb27823f9a484c1e50a0e25244a88aed12121b1c2528551146a58f46088cbf145b14cc6b149099d1a332c451c61d14d107962108b75198a2544576881b11461b1c51686e9152e0dc40c381851f5a1e3c648815d121248dc0f2873e945b2dd44a88aed11461b1c2a88a2d0c261cfa516ca6912e725cc95a48a3998633147468cc70c3a29a43748371030e28b464888a31fe129a625290a5278246e2526c5451bb5277e0ae89de93832c042838ab0937b21fc449498388de2f623ebc7d7256925ce2e3841892933dec6644909a56a0f8447dc1f325e123e640a81689147134c91b43d38c3a5f8c3a583d28ba348dc3b384eb09da1744b2547d78b925ea2132c87f04ca381413381752fcd1f16079968c8f4f20542314737998a11cc57742b5873e0e8415a87c48e175e0c1eb93151c1514be29b853b0a5d0c7e18f8d7b076236fa03ecc9f09fa01f20d6c58d03590eae38583ab1b560ec46ba470b87560edc1d48d8484eb168c13a85bd1d991bbeb2b8c3d08e62b3a35cc7370d722d0c2388dd28d7311b42398b2889e32dfc2788b308b8b37e427c8bfc8b7716ec2e284f709fe2f122e2cbcd09f236a22ddcdaf178e14146d145739836063466f452b8c8e191461144f188da260a265c4ab2055121e4e08d0119ce0edc60b44399bd64a546f043bb89fa376218fcc3f1895094618b975484171cbc394874084072f1c27d8bcc8233102429040c188de228a03ecde10a623762009c46f19c90016009820b01aa094403e876d082a080c27882070ee211a400284871e1101f60038013041603540098045011a016c128807d0b66082c0608005082a2f9c40d87a713e616ea040c6fd2e9901f60098081023201f40e4831e871718f4b65407d810201f4009811904a2001410582c500d2402c0fa81f326c228a4116cb3114e62422040c013041615cc11681330102132c18fc07d25c5030606089728347068c295422d84a2082c009857300fa10540228069045a03044de8080845b094400980051036082c20a8045063e08b203ec2510026001440d8be704161054022807d03e607d408c8973063e0eec1c584390b77082c1628251000a1b5c243cdfb1842) (ReplayFast.packedGroup 6 0x2a1cba38d3888bb10844b9838708b923c628085050ed51d76aa989868cbf2c6458e445d996e5c4c32f845d05c21814377c63d0842001c16285eb12161b04354c79304de12344e084192cce01a232fc42105c20aac22e8605000e16c42f5890b0d2e001c360832f00961aa2246cf012a8e3a6a22ec421051a117432f82e1000e17ac48592032aa6113421082e10c7a0a3422e865f000e17ac48592032ade0294aa9936304de0b1424686d78dae201c35c8b271b0e35c435784f08cbf0b843029363000e16c447882ab060a1c9c3b4865f298a1aa654780688cbf1da400388f1079a1064034802919b6012caf7445d8d52108431e82e10c0a001c13782c50bd6242c377875d0cbe113422e84188ebb1e4c6c38d070baa35c45b18d530e32138c0da84d718bd1bbe210863d05c21aa4146826f058a0aa4a43875d0d721bbc6238ae68ebb25fc41f8c6a8d53108417086050b6218f422182290f26001c13782c50bd6106448586a90dae12345b18a2a891b10841708605000e17ac48584190ed21d8cb338069045612343ae833694570b8430284190f26001c162833f164628ac52083a1165607f440386b91bf615ec32d9679076e2b5a515c2e1058a55bc052850b100e129435c86ef15cd1aa62f582e1000e0a341e682a9290e0aac6d087690ec61aa40258337151e08ac03446a986521aa40d384d11456249a6d0c3cd09c636445498ce695171ca43978a8a9b3b5d1426f4d9985e24ce266dc1570b16336a630cc6118a92cbe12682fe9447288c5974a839506383a6cbc25500592d0e6658cc50a7e3042511cb430a6a2cea510ca23144214f42a08e0e9b27419c77690da973713ec2838b9a9b234a641824d89a2a6551c8424d87a2a6458c2608ae69b0b54f46ba474785be0bec3a34d7d87562b9a6bcc03700823e923a3c74703b135d6843916f05023f326b8d0972a7a45ca6b5ccdb047d1d1e0a981570e8d35961d583668c531ca439786bf0c5125d64ba8e049ac7119423180fd2f813566aa391649aab425caa391729aa73fe4a8290129aa3094c14b41d183fa07d40e84d4ba4ba09b2253c4a722d534be846918b05023f3a689c24d20f9341e848954722d93416848919705023f42681d0d91f9653b48a94d01876e34ba58cc46d08e62c6267ec7671f0a4b6a67dc4711b391dae3b58bd508e22fe245dc64711751c16382877d0f0e3842496c0f9125933e68ea9505217d25ae3ad896a84570ca4115495f8eb2257a61ccc3915952b4e2368ad28c530f243144ce78eda13ba671c4731bd51d763ae86a899b7072c0e2814e996f25cc2104ad596362cd41db8ad4995731ac48695050b01327e057858a8d6716b4359824296c32f3460183b716c1314e1e092b492ff25fc623cc53188d1cee2cc873a98df0d042d685a323c131ae8558eed2389318e8599547239527267fe8109215512d64e484b4931328744c444b19fda3f8c2588fe898ab32dc6594c53897612f48e54c518712312691b8068988f473c26091c6988b177493f4c3f98de14d46314c3995e20ec45714581a25a469c8e8858123a52b5e0d88ad708e231423b6c7610ed21db44ab4b39af224e4425044f588e613d230fcb390c3d30b62a08c0e832b06546168db90772311a616c3b5076631ba44cd14f2282420c44c900e9847166439c4c2180ca053c052802c8f631e343d88682983b40448ac81091f95305e149806696c73c047328e9a802b0054b0f48dd88a623742274b538a22518a19ac3350841283e5078b6316a5283e1d98a0e981b0dc46a543358be20cd431a8066866b4e5419a4bfb9aca0da46d44bd786e20ddc6a8443d8efe10f25e9cd111b720e9c6c94b63876a2d8a352c6a512f52f3e0038ce2978f3f3c846918b0eca45a25e0ce651ff12ea68b48e6521192cc65988c82974f39948414b8995ca2b2c1db8af096ff54a45e995ac968f006c0758d78968302dc0eec1dd185a2d4c1b88c4a967349141fb4b3795ee2c041bb8ab0966311bc63d4b2b881a29044ab4b2981ba116a55dc21115852a4610f821515592a0e29c8e0094eb46c4732909e949746d473290a293ef14fc4fb4a3fa13639948d44a2d97de2ff427d8c028d871af4361856094270c9ca959030858f0b1c8a049e9947e158423f8d6a93bb16a471282428caf361c32b8bc506f236a224dc4e309352706212848489ef2cac27a8b3709ee2d024dec3ab12ff595c280831e92f70cccab38338866b00044bf883912f6591c47f806912a20dd41b98999066a1d4a4bdc97f107223fc4bd89bd15d925ee4bf883911fe106403388cd02c23814035865312f6057403389c102c238140358653009625ea4e0c0db01921c7c03588e0937b019c43f86e10ca6527c4bd815d1307036c025497f80ce0b14401497b8e3e008c3a342e5889e0b9422949098ca6241a46ec42f0aad13d628084f5167120feb2b837f0a0e0c7a1bfc97f17122f3c1d48bc0863f30fc18f422fa5aa08bc460424186fe20fc120484b92f648723f6d21d1211181e568913e8ba31944000980528c5159e846954722d1038655d908c80db103c03640678842181c07080670bd21734bc98a7502c216c413285670ba11e565c694d7171d1d4e8468fcf04fa451a070c0e10c0f23cc033979319fe17340b092fb0ba216cc24584190b9a103c303811f0d6b033c42546079322)))) (q (q (ReplayFast.packedGroup 6 0x295c05680a7012d050e137810a812f075c2e6899126c229942b3402f838a1134301826f000e0b1431e863b001a0b8405683390666050c09b8a5708420c7c20c82930532185ca39806b2a861a2418d86a1005a1d1c017809703bb0f640f981b589de01a204bc4b5036a0eac0ee86b3012d13ae2758b2711e208b2275d63f1632191427588e717b214045ea46d780ca1062359c6e918c5185e2d889b285a731ac278410b8baa0b4c67f936302150b4e448924b188e0b4c73283f32122420c43687190dd2230c2b842d385a6421a085c5d50216307c6aa86e90c2d150630285b10bd60a344a088ed28e60c1466d44eb97a237042838dc485572a0c6368c730a62319a0e5cd0f19a22c0438295648287135ca3985eb052a096c0ae8142838b1124221826f038a072c3248af9070e4c1cb55833907b21d640f982ab123212c644881b107721ae2155ccff2ca217320e5c1c5088609bc162800d15ae159c6b886170dd22c9a0e2c1c50892110c13780070396189c31b85550e6615443968cff154624640eb889111ae591c4ab83b3187a4d940d841cb838a112413782ab26c6072c6c38567032a179428394b0855733fc48c81d71122591c0348605076a2504a1a86b8839724640eb88910c0a06544dc8a0f128211cc28384171bf6101c59341c5801a18f4162826f038a0ccc6c386170ace20fc18982ae838b18f43c9800d06720ccc09b863b0c5611240038a350a9a072c0e2815719aa01a4155876d09d60a4c20a8294863f17ac20d85d3052d025e51f8b1714960eac49687190962042404b41dd863e26ac6318a3f03ba2c2c4e486d7292615043594c9f86ee353a501ca031a4931ae20583e485330a6418b890a95ff0f6c90583d895af2b5c1ed4af9870e5aac56bc3d90eb653da569caff14cb2be457e847119e129468eb8e65218125ae0fd8201193d05e6075815502f22d4a476c96b2d8d06c60d88ad708e606c45698ad6836b29446358a7519f206d40ee476f8ede3994169d15305a6404a3b7d085210e425c84890810e32131c347898e8d4b02c419c8333038607240a988ed0466053c016806305250066b8f81ad00310abe5088b0b08e6077a155c62b0c7620ec12288ad0ede00b417082ab055e1a945324d39a38a3994855410b82162b9c0da8d5295072a0c29f85331c113406301894099cf111c00a976e891b06a406c80c7005a049c4ca848c88bb11748464cdb8c0a5b4c9ef4c6f851a0a2c2104c4d859a4562623d09722c60b4c80e4a9184362a4261ec2fd2d192e6e9a982da965f093437c907c963f0e5414d4b17a14e551c8dd4adb8eb21db256ac4170842018497b4acf800a03a2533c0e925f60582102c2050841290652083a292d325a4a2b967b28e21d843b486050bde1d0204bcffb2046407c04b90209447287442342ab8556365a4c9c3270ee609b24b4d45704a60aac14983610112163a14cc5eb04b60a62496d75b159e2c5c1d48ada920f30045af83b717951b5e81281091fb9081e1038771100d1966204865908c5065e0cb80ae8cbf119c7028d628bff24b412ec815100d050e0a1825d28e502664c98a22801b0264006859f852200121a0cc6f068242e42cf90b48bb7471c9e090ac8b9757b4b6d448d9d72421a234c793091a3132006c00d082d0f96496846882bf40cc732904482174244a82916c801b0264045800d0bfe1da404c8005051618ec0859667005216fa085c007001a172c4858db1001a172c04c8007000a1904034833d1bf6042c22480c91b3a295a085c2c5000a09bc2b38473094a242c34486131aa6042c1378d5506ca0e1c1f2815f2cf116fe0448a5705562cba006c099011600322cdc50b2e52290a278c02d125a299a0d7d1731dda425a052c65f163d003604c8005070e09bc31e82c5014a0cac197800d05be06bc252844901ba032432d8a8709b2341c52b81410366049c1ce8995063e30f48b790870bb63ae2264d08722ce4114b9f9136835f0b7c2da82c50d9654bc06e87830b3635f2006c5b504de0b1401e865b16c613242528d53150e06bc00687fb047616fc84344c98f263132052c099000a0e1c13780610c7a0b1405282df089203740648a571b3a13c419b84c9063235f2278cd9d070e09bc0038329022a04d425a839d1af9057e37297e2814b0264002838707060a2c31e815f011209bc03082c505c20cdc0a18395232a136c36b956f2aa602945148d87100e13c236bc4db232a0b1418294911af90e56157831914ad057e04c800501120e1c145826f00c218f403782c506ca0ca4170890702be4d8c0a98a57014a0abc05686d682bf18ec1708007058a355432d815f13be0abc41f415f85c2181414e800707fa142c0af97292ade06741d08761148200a420485bb0956377456a81f9072a529468044ab895625a2595d16f2a8e424a483c2e10c0a0c14483820102aa04e431d80070f26339c0344b19ac7e3664b23408b81160012543d0331dda4112515c4cf2a5d166e2cd95470ab1261e82a81831fb51bbe9538fcc88ff425c87482731fad11768c79169012e461a04cc45d01ba117416f8421058a11fc1c39275256a111c2e3809888ff117406d80c9089218ac00382df0c7a10842d882c50832171c48592b50f0609bc23f81890dde175441f8ae688ff11fc547497f9f6204247fc4973950e25cc5cd8ba092e7) (q (ReplayFast.packedGroup 6 0x38da3a0c4a50d821cce2da832b065e11d42b084eb02be17d426493c100823dbc833472d8046122c52146c3a31643848b4908d0b7a2764a288f648d5327649e0839ba112072c8334305a1264f048b74207a2e64f0484b41cb919255fa060c0690182050c00381cb040e1cbc39485cd0c4e1b0c354856a840f08bc1258291010603040e5839b02f1072e117824b0522105a060c22f0496020c1488143000e105c06081ad2e3e104c18285b508ea5b1c1c38383040e072a182c17901831ccc117824b01060a4420b8f13087e1cb4044828b04de050c003832b0d820c142e6833d0c4a25e44488ba915ea10240608bd3076a59e2399c22f0496020c14884171e2610fc3968089051609bc0a18007067a189451a88911752065441f80c10812521c2788979063a2bd22f0c5e12afe2c92308c88d27821842354d525165a3bea339c253290d18ae313861689cf101c3d3424b849618ac11786bf0e521cbc2da80070c4e185c2b083c9052d124e5e090128497050c249822f0c560cbc1c18387000e1e4c33985b52d8e18fc0d6971f08ea343422680b11c8e092c27385648ce7050c249862b0b6a5694195863f244606b41178d0d070e09bc224855303ae1ccc4968d888c57124c017822e814b02946cf847319f5172e40e82da8a27087c51844e3876a4f72249d3d1045d0c1618280fb092513268a984c9222d135e26b916c817302e47e644d7a7824242117c005196e00141178679084108be002822e89270ad450b422f845e10842f4867b12f210941c28b62878f3f34084901287371e347898684845f0014117424b96461b8c4fa4013802633a2117c4210cf219ec2f485b1000e08bc125862510020e241e3940503e627a2125c5b1048a58b42e588ad13d108be21086790cf617a42d88007045e1064312897907360e241e5824b143a0c5c27182010e8e1d4422184d718a10e6e21085e90cf6106411786790c4a050c987940503e207d44b7839b088e03ac3a8841287373c84249422f884219e433d85e90b62050c0038245115a172c2b084e3083222ac3b38e050a2619cc3a09481073608ba2e5c245115a18142b28355104116fe26190468b035e545e144f58a8a51fa22bd18b211a09fc8a343cd98c230b466341438c7a050a17ec3c904d90bee01189b1058507764de865a828707743b68143000e1e8c22b84f512161a7419886990d2e1a6c4b483cd04de1dbc31a85b5058a1e4c0a8865d05f60b8422480dd088e148c2c082af036208b429b8a4a85f70f3417d82fd052616fc0998153045107763b68143000e1e8c22b84f512161a5c34d876f03b913d62f5846984ae0a5222bc8870286001c22b890b0d3a1a6c31584f50f4609bc3b7876d0c6a16d4162846905be036c06484470b0206fc157880288d31e4c34e83310d321a5c13782c5112e480cab786a9082a172c23446a9858a1aa244bc50b047e55dcab789c1136255b452b970b0525221e3b6814308ae18ac3d1876f0b6a0a6c14a808304da207e41d806888af1db43d180070c56161c22b44f58f4609bc315876f0eda18d40a185b5058a001c96283db07b21b2ca9795c90eb207c419886d30a1655bc16180db088e290c56b84f48f471dbc0a186350f4611ec95a47a3800a10823b7c76d0286001c360862b12161dbc22bc61708ae0a523b7c1430c6a16d4085476d8c6a00323a3d2372d3d050e31a81428e6720fc60e472d9e264f6a38cc2f914151c1649384188daf0dfc039892c89f33dfc19c44ed92d613b20cbc1d1032d13d62c0822d124213d43b584f92b0a28e2356c1d923ee054c3564581921a34e4a9e85808d67327c44b44898e2e12221e1c77b078518a611a8628825f02a409746a7800e27ba352c2cf11a503f607e943a8d43031c9b7460b878e182a31dc77f2f4117f60fe8a5a8acf022cb89455f8c1230f22a0c383000914be11c896689d708dc50a40cb8446032a274c7871299092e003824a89cb1aac4c744b18afe2a3a09ec5390279128e26187a2891b130c4cf44898b4a271a1e1c47113490d2e4ff8922863f0f0c2af4299842613920e5c1ad2dc21e4c50c41c598ae14bc61f4179805e001465b41438c7600bc085c0050409027e65f85331989025e6888d090a72306a017c1c504de00bc04b810b002a027cb568339070e33fc2ea8ba9112225c41d99646813f042c04b802f088e0714137861309be135c0ae9467013e050c57c96ab260e0e1c57f8757035a0e8c673897b1f2209140bc84b1175106661dc81b082f326445698a5114ea1ba40e5414389be057404f84d704de2d8c1148b5302860e0c0bc85fd09d20a4420c414386661a9ca31809d28ce00545b1822916a6050c5d4889115a20abc1ab8f91110e128c1a58b98828717344c8817726ca29943a68a74821700bc1378b63012e111c0e28007298a28d40638cff249617545d48891045a119c40f810b18de050c0e481c302a608cc36b802c828709bc862815f091a020c0cc410b8c92001c3528ad10b1e0aba053ca570831025e01781c50c5618ec00680dd01b6032419c83332f9a04dc26b8a57063e51ca017c1c504de00bc04b83870215025e01781c5089a184c0a1836518de025c67f81d709d6521c49a409784de00bc0e28143089a137c6ce84d702ba0ca404b85cd03ae1dbc49a824d0a81025e301826f000e122430b84210bfa) (ReplayFast.packedGroup 6 0x6fc1379441000e0a4c0e094b72b66095419283a08383040c9aa81c104d91c760458419000e16c42a885c70e750706026924b01720704b0d908683d7191c30e81ea87931914236898a84cf1d843ac83c904cd19eea108902867f17a4000871d0cf619e40148979067e1094199471d8be21c72443c05302065c4243cc27d23d51ede3dd9254802f060c00b40bd8126486c3db88d5290a02f41d88ee685b31bcc1d893ae821f043c16c48659eb2295a429cac317922e74a528bf890670be4171472dad361cb44f84327805a096419344f38eb213ca3fac14305d51f6e029827309c11ee61378ace8a431944203841708c64bcc2f685e90a411e8e0f1810703790d4683c906f06a1103632286471a590aae5ad82ab0a0e0dc420646238536019a0f2c78d0b661ca43118679133a079230fc6690c3d00be000802e8f37031c2c74797839e1aea3b3c76716991d0607987408f2b108c227478386e60f5a3b7c00500cd1d9e60d8507183d1d1e9c787328e83001409147058e0a1082399c005023d1c8e2fd82a68e1f55349968f648c1b269c9f845bf8efe1c8a1e6c3cd18a916ae3c688230e71162e1458004807700ec8fa457b85f20822270c03524c5132e2b08be92b59040602d8100850344ec7e38281210113260fe83a084cf0d5413344b39b02132c817440f99ca11b467543ab875610842c5811f088e11242d880d301860124a209713051a09bc0008329070e283425984c902d2279c207823f2e52106425a89272c8e33fc270855d074e1c3a207c0072d9a000425289df2e42103c2e68dfb189a15742bd8c3a8b1710841d5811f01865b34a209713051a0ca400384b313f65cec67f89df2e42103c2e644dd888a05a2259c0f31de21f6cb1243a990a60ea461d42bf857e0aec306961688bb183415f43ab8842162c9c7828d089200042d880d511da3bc4a5b844702d25104069826f07060e1c19b83ab0e1a4b2ca9584dd096622442d5845c87570cdc2d880010b7e54ac26e84b3075622422c5d38f0842034cb9c8007051a09bc0008387066e162c0348cff2c8e2ea4b1f900b0aba04c41d988648b17033c06189ed143e162c016470f95324f0489b883322e51b76050943c8d87034c4fe45bfae3e56942df458b881e162a202c4051b7e0ee462543a988da0ea43618c37074e310a361c3ad076635ca2c5c58b2e411aa600087948d4b566c1ce46638bf65e62265cd810995027e04f8c1087cf0f9c14d464f950a478a2d5cc3b2fae16ac67083a708da35fa2f0c23500d600b22e8d537205a155a2dfc007148116ae6cd846d1b4d0ea66728c15075233720e5c1cb1fa90e36911838c8abb42148a981d3278101d603a80372ae1144e299943e8993336cad244bf84e2440a256c5ab0f35126685891c91fc2565488044918ec21d5c5a8435186a241e2206cd6d186214e46b344059aae0ed41d98c72879716b493243a5953642da1c6c7830ac10d4686182712211025e60c80968683198c38742f185e2144a125c2f10496085c58e430da2e6445c89b86a522e108ae29c853f1979076e1078aba839b0ac417141a783fe18b2056c8df2dbd00be51a802f00521a042f883890796001420c80ad034e0ca40aa815d045207340bb923716a6134422941cd8bda17a400381cd01d6174449341cd88a613443ec82d325b623343a341a7805e00a434085f107120f2c00285ed0bd202b433084a509b65f2c19b8351062651cc2fa81db034e2e640e641a7834e5e4a017c30d00521e441c38007005e17b411541c7961e071c583422b800a1a0c20c864d179e08ac8f6430da80e00a43c88387015a00143419231083219345a38f1284970bc42898bc8845f1f1c08841cd91225f2c0e941a7834e223a0e3c24715dd030660d8d110762337a056c0ad02ba05541948029000e3d64466802d272e5a1400280c108320e2424c806b06c5069e77687bd21621b5c7dd40ad8496001c01486810bda03042f884df000a0e2420c83cb015a0bac06281cd038e035c19b8499143e3082056c0290d0217c400385ed01820e24b3b83cb000a106412585e909b6137c4c18229034e02b422780a1066e287c01640ada5aa02b4117424b80520b8a117c4910059072e7e28fcb1fae1a947e3415f977e566c22740c186460e92017c681005300bc2da822f04960a441cd8029018209bc0a18007070e0cac197815f1ca21afc20b840d1291057e2da84a50d8e1b04b8f863f2b4a11d42fa9223099222449e083f3210240cc83a908b10ce04ac4ca838d243e2da445e402f845e00bc014c22f04960a4414580c10e820224041826f0286001c1c381cb065e00a40af9045097e12b48b6956322d5057e261815e860b16fc8b44029865e0cac2da84e10cc20e6c1a0830d1eaa10fc18287330b1a1afc34d84b1005213bc48481f315ea22441d580c70f71072e125822f04de0a4414580c10cc21d047aa843f0112020c0a180070396175480583290b36073c47a8153074224249ef855c8737276484385a322dd0d061a0839b132e1fcc3fa87970f3217848bc840521c90e6e1cd90928683459486d840510f22344abf916e861b193c36e41cb868213843618305040e072c20386e5167a0c320e5c3050d5245940e590da8e830304117824b05160a4420b840d094a19841378007060a1d041a082070dca15b446789791186))) (q (ReplayFast.packedGroup 6 0x595209dc0f3048a094c12a88a7084e021659f813b067202141d5413b84462cfc4928337027600b2453c8a7076633fa453c00118b62d5c617878904320da41eb885d106e52d462e42ff81e63bc417f82df2d71228e36286bf0e4d16e607985b8912b35845ef485192aa34c23ffc8510ffd223630e933a90a32f14b23932b0a0e34c2427c0f304a60e0c2dccef10b720bfa3ffcda9265634ca3e2c7851622264a009c01315ed1e5e2d48f468c2f1d345a08b0a8bfb095c2fe45998ece084c1088af6897f310430b84be84e31664138827f22191666864827920e10e161c285988e070e1445146f7870a1e5a0f2c38503c9132e1c284ca87cf0e141f346bb870a314a353c385151519ee1c28d6a89370e1424d4655870a276a2f9c3850ca904ee1c2813a89230e142484397870a0e5a2b5c38512ad0d4e1c2835281970e140654565870a15aa29bc3850ac914561c285148a230e142884425870a1092293c3852ba50f061c283c084930e141244233870a08ca099c385026505461c28150829f0e140a745138a3a2b4a11bc08b25f1068e0c7851280cb0e140e18b3f0392019209ac421090a1a642d9952f2b9239642f9826f046e19ec16284f900920374ba8823f026a068c29385368cf70e14ad686d3240607c40fe86bb09f119c68d4909b112a46aa2f9c5b308f60cd42f94537838a341a0d1c557088a068a0e2c1c5297614dc6f2853f1bc518fe18488a68c2314fc10a93ed25163a522fed5150d4d015e1c280568b7f424c16a919c83571d840d545b9811629fa2b7c6bf0d8a158228bc9b509f113b655385b911cd125696a863f1269120e33a97b0854f1404589425d966637b42398de88233046412e4003909e214490f87f9047a08ec2b78003054d1196aa1923725b501ee39a8443099e1354252852d08920cfc24a826f0e8e184c2eb80290a6a050c30284ed082a01ec425846480f70094241888d092602e4084807a89db09bc0038419051e022427686110b99125644b8e8c88cb2e345c7867115611186a60893508c90bee003856105861c0c17d412d8a721bc40c7821310c2216c3f18857118a26ec0de93790a2e16fc096861d08c111e60248452873b316462e850716ad0dae1e288ba85770aa41ce81fd0cf50ae6a47967f12ea2eca08bc11717ae2eac1b58bc4822f2fec5f140efae7611e415c800101e60b143e280ef17ce0aec0fe89e7022e0a4c19583aa857303cc0fe973b058a03bc7c982bb0f8a03c42fe80cf057111e6162973b0f8a1614079811701de07d40fe8479211a425484986690b3a3e4c24a86f72eae17f224ac1171f62424c07880ef0206419c24a80cf006614bc8194479a3be045c5fa82c52e761f142c2811703ea26cc23c87ff00a626e487347ff8ffe26ca23cc2c5022e040c23c89c129de438223cc2d5006a0b143e2858501e603bc0fa81fd020619a424a84791f26455486c86f7130a0a6a4e0c7c50b0a07d44dcc6f714ba17f24d9d19d05aa457a3ffc1032f491fd653885e08d67038c3ff45818d6616045ec42e185c21fd24d6c1a928a5269e3b682ea934b406c084918c85cf0a7417344ad80821334256499f8e2e4f1a4ceca070711265e0c18fca932b2f845e88bc513c22f7a4c9c2131d01169638b85a513890c361869152811b022c046498f8d1e12b625695f292df0cfc1024969918224d471f8a2692cf38149c0841a83cf4a4441a81e685ef191c17b49498116019a3c1c36d048e0a1a2ccc5610b32159439e44b18b1a12c237bc7412649064e37b81928e3308643c14521800e148200fc01f12911176045813085e311749cd424b833a342a0edc2f1049504fe10a81da80c7018c38c412f827e04ba08ec08b02390b7e00082de819708d406544e9843e13a24a6c01b13251c2e938870a8b3709bc53345438a86166a2cac23519f912c62ca84b092930044635492d800e2cba493c38516a5248e0038c22856b001c15a45e5941e1792105c5b504152486217816885c3000417582df05c1243605893a8901b17bc4d942df8116243416f880d075632da406c56700ce2964302856700ce1f1409181f12b4a203412b84eb0da63b8c9c7490d8b621082484c4490e8d0b7e045890d0e5e1ca416f85b50c0a08dc31e8908921b16d42b395a4921354941e089ac85bf16d416f95a5046e242408f94b71dc65104b6b86f892130b7c2da95a50e5e1ca4a92899d02a213ac2e7841e85bf0b7c08f4903853e0eb4a3641eb8ef607aa33ac26f0009044e089929b0ce923d6677861d1b8d12fe25f90b491e3075422481d08c7f521c2e994c08a6b16d40a1863e813308b435c853b0a6a02646e684711bfd13860c3827d09c1239e0ec876691bf29ecb19435da5b60d7246bc3d91ed60f6a285c50b28c5234e19f817882e705cc1ad48cf814a1ae41da8ad2894f12ec25345978b4e165a464c8c916f632541b88cca919323246028c0291930de41b78bb4917b1294b9484b4915b001419a43859d360e147328f00870b09bc00283848a5314a497446f5867e1a0a185d5550585064e0c9945c83231bd41858190912f159c0a1477182561c760d98f188cf31dc43ad87690cf229ba2afc4c30976412a232c4630abe119230bcc35188107060e08325811610820e0c63d0116047c0458001196e022c38e875b000e189c3ab84a50bd6185c1d580cf0186) (q (ReplayFast.packedGroup 6 0x24640cbc46f0b0105ce17e87330e7a001c0018365032e056c0a98157065a11ec920817309e2570a0cbc7330e7a0d9414a829b000e0cc41ac8197008a031c2f1419786ca1cf439982951412096c003819708ea1a020cbc73d06ca1ccc19883132ce2000c0cb82bd26c639620cbc36506620c5439e87330536065c52b42fd85fa001c36086c90c950bf63a286530e661d8c3ad83650e7a0bf23a2c73d0e66193400187451a1a1a023a2c57f0d82207a3a1d3d516f60ddc653473d8be21cce1b288ac82e709640b9471994062e5468b44e38c3a138a356c245090519be87891c28caf09e4839462385be4d52303c14305d117f6372803f11164ffc3fc85751186547a2dccb85016e2d522aac0051fa5147e1d5829289fb2aac32d44eb8abe147a265c00709e1121e01a978e87cf0764543404b81ae012a1e4d141210645443769040877b21ec16342cba10a454c82182cb22b50e5e050949c870b1f7c2434101902a0402127d245049d0dae21887a686b700d43cb4267aa8e42520a7c0070c9501de17680770df1000e00194ab072e08840038005029e0794014862283cb1ca439781e50d75053e0018005072e52ac0a78003295600140338555218a504c0018005072e1b1435f800726520cac1c4836304ce1cf41c2896d2645099e1cb80030d8a1e3408541d9a066413c16a9042829f0cbc03340fb84ce120a001c0fb072e0dac39a82210006431401485b50d7e001c0a786271445053e394872f000e0bf431383c10f3e0862001c1d9072e132ca55835b0792001c99481a90392070c024832d065e053c3cd800286b703ec0ec839706d616d439a800703fa07d410081d5013a189c1978153144608cc1f340fb872e0dac39a800706b603dc07d8b3f03a90d6e0ec83c9072e0dac2da800709fa41f20ecc007072e0dac39a85b503b247e4275832d099652ac99481a9065e055c0018a4506b6180c12c86ac800709bc386874d12ca444c89f908300060ef217ec2950536017c17e44eb872e0dac39a84eb03b1132e1cb836b0e6a132c0ec81d709d70cb41b583970b6a1ca439794ab000e529c66d84eb02a213f635f86f889d718142da87690d2e17f427544cb89960e5c1b58221000e164406380d9005223840df80568997132c1b583c904424ca462682af0052181a265c63106d50f261cb836b0b6a1cbca558007296e3b8c30294a70d3a13ac265825706560a521b5c3970d8e0f22101d679040613f42838dae801f003c1b54341801e0d02292c00f0f9512860078962893f003c3f34487801e1fa20f7c00f03dd10a600787cc884f003c3aa441f801e22fa204c00f0fe11006536890d08510f26a568525295633fc1e48555072e52ac5f884010656529ca19973a88031554a0994ad29560884994973b177a0abca2c97032a310f26a558aa719fd0eee35f86c510290e761ce8a9f210d0e76021803f20890e5e73086311cc208840bc4369818e2cfa183c19b13190bfe254915a84930d3c20042198b6610942b041f989a65ca2065c5b50e5e189c2b28560817f1c5425e89e2810b11f4bb1407f883e3814241407d8ace01fc03e8b6f19e632ca03eccff0ffe01fc10c808500fa34c46f583b50c3a02fc6e08645130237a205fcbdf06e6247c42d881d1bd618741da80f301165304233865d0812102c21181f918b2385c05880bf01960b6c14e830683f32f7c1b9891f10c2215c6f5937b1242378a03ec0850ffe33fc10c836900fa0ecc0fc895b10b62314bc284390e8a4db41dd8bdc83f31ffc10c807d19fe02141b4885f118e216c4628861116a022c0fc93ed17ca371c1b9824883f3022c23688f51b8e24c43a582232ee101f604287ff19fe08640fc839701e60bfc03e43979a6a349c1da861d079107e604580f503f2584461241f9af0a07e21b4c7890e320f545f241f9844207e203ec0f3072e0e741b4978508720ed49a4892100f90da61b483c90442313a1cec0f30c82197417f836913160e5e30e936b18bd0da61e78221090d0bfe236936b189d09464d185d70649088604593ce810b022c9e787ff079e01fc32b800119fe0864042870b10be231c3c4808b044209442ee8c8f00ce0e244cc8177132a4bc42838c591b820ecc322866f0c261cfc0338001065e4a1482181831fbd09463ff83cf00fe195c10c8d3300d237a404597851b8a09264f082238bae1082110c07f0e6614b43ff83cf00fe195c67f82190162088c11081f50492323c22293648493177429683cf0cae1e240008995073a152c1d98f41031e141c6f142239bd22454034874314e508863ff83cf00fe33fc04580670712323c3709237072e520c07782510a960924250412381de048a10cc0012c7d0216110821917bd01fe3ff88511d1601fc0428223051a0c92111c08501160cac0798ef10ec64e3cb12944107410606243855c810b0214841813b84de4f048a04085909e021203fc74700ee1ffc4288e8b011601fc5fb813b04a651041d5800105fe060402497810446119ca40936d088a021496981c52295060603f83ab0276094c17f800106d2088c1d59785093e410c89f916322a6456c0c08fca86d30eac09d8253010a1fb217fc085228d088e89f83cf112a28942368bd106d2356a09dc3ab0b7102161e7811680ff03cc1e7813b05fe121c1118773010a16e403f83aa84470f3c24380f32c4a) (ReplayFast.packedGroup 6 0x254c14c8c1119320e2c64383ad02fa332410a89d10aa218cc65294af0b5a21845778857011618dc33e8cad08da1914128836500cd19f62a889288c6f0a646088cbf013e068c9c480b108461132319cc990716321c0be8cc9053230444e8878f004a1cdc2368227195a1d040458693191a4a9465f80b1120516b60be8cc9093f11cc012417d82fa18cc4e889510f1a16ac34186bd154106e60008aef08de48c4656417d80022bbc14c8c11190e02dc10a93d3195a039423794df0f82485c3ef88b30b5a32fc04f8ee5031e1d2424f817d03710a6631b8299199118de11086318e6e0092303ccad0bc31e4417e425184a232922e7c0dd05c10a662e78299194a000c6658c87076a224214cc00115de1e4414c80248b9f18d4a5444c581ba4d8c4a8429988de0bf4656417d82fa2de2083c18f0f160004577821f004e0edc9a48305139a11bc08384c5195a0a6465a8521197516fe662800115de16b466583b7269211bc6568651085e215423145ad8c62152c37e88748b472a0465645819992332c6528c11076e33145a197f915de4d242b5caed08da117465645138ace2bba284c64712ed13e619c849b2f9913c61dc82150a7e1874446874b275d048e091811e89db1e3c81686fb0e710b6e1d980b705b50bf632882fd246112de4ea9504894f129c8c884a922d905ae0b592b2884b48149ad8424895f48dc382449b80920b82100c20114a90a9e1538b14891717a433e446b90ae5d8a1cfc2b1073d115e303851288770b14a9e442d9f221fd4b4d43eb9422160423681de87cb00bc67f43dd8f0a1e046754369835e0f9c1b38717212a593c8b843058efe10ec4db42ef8eb65d220f7c2ef03dd082e2df915e82933864418848b07c9040e003836880eb06c40a480cc804b01d4012830522d2423404ac675278101d601290471f9e060c182916900ea463c846871122720cac4d7914680eb009482386ab098a42342d69169012a082c1ee8fcf178e4a1c0c1801714523e2c97581a9058a44e4005887700ea004400d89190206037a1eec6750417009482384c507b9025601286ab0671009604a9169211a00949e0826f000a34ba04acf03004a0cbc1054025804a461c04a84a922d102560129187211a02548a383eb231e1a342d686e90d6e23ac437845687d7423404a9147004a461c196913922d21c3c8ba89af082a3f3a04ad08d012a09bc9e09168812b4564846832f231e00948c3868d0b3e3f3c04a8917231a03862d8896e812b23ac437922122d100960129189012a12ec8b44095a11a02548ac93eb148d025604a832f027212dc00180290116047c0e096ac812b00948c4908d22d212ec9e0826f000a1d4a012c095085a11ac014918f211a451c003916900863c0c2d893c107d6038422488f70d1200942e48a1488d7022ca41811e885b0254846916900863c0c8c6918f1eca21c43fe846a812b4234216809522d110b634d84d12ac10256733917f231a17e4a89850f1e1e219c439842d012a520c80a446ba4be456222bcf6522d1082e22b8ba880f71cd403d8e5080af00a4bfd86bf08c21cbc39487350c6e189c00388150ac2015c3d3820b0ad60f04223842f09061b1c24d846b055e2ea2235d14b228e11ac8a09149095e0fc21d3c729074d12f613e8fca896f00a404584b7065e0eaa25bc74701aa00047468324895b2424318873502f10c760d88ad307660292126c68d095905160fe824d028a0c72080c0070df2040209dd083149e007409d97c2819b03343b54495808635e2020c041007e3ed2212c7850efe384216bc2eb09d905060a0969280770b5c01d440589221cbc21280ca80b3101402c447b896e581a234c6d327f2203221fc22d0a0a2c9a208d4c10eb90c7618e833687df17c400243d58be222b2089c21f02250ebe1db8a788593024c2d782c908210e9e397815086bb21bc957434d82f240b217ec33f0d090a7e37a868484830e04bfd4133848e24143a7834c8213012409985e0807704242d4803b24ca1fec00487b6843b33d45c2837719c9017e02f873d0da9055e10e82171705017e399873d02ae0d9402f829504b60ccc18b89790d0105ce92084130b9e0d720abc73306ca1cf4340817302ae480c234897882af05cc120836507de284400081db0e7a1a04309874d1616017c39980032902285c2c0825708de25e48c7918b0dce055c14f89f9075e1bcca1b8509270636cc08b852d2d510a7e1b283ef14220004585846f074e4d2429684bd145e045a0b9c36507de2844000873d0d0218bc312843f0e9a2c2c02f873304de001c38c82fd0b020f549ef86a124a22cfc14f81730cc24484892903f0ada2344437923d222d0a7e23d829f22421b9c892447bae7a0ddc60643d5a40648a424a869e85fb1d34237918f23161b9c17e9229296e246217ec7190e9a4f7c0b9911a84830d941f78a110e7a1a04317874d00022c2c02f80070ca6194432587190b02480c23796e7231e462c88d86e702e70a7c0abcd4d1af5017e39e868102e60d941f78a110002076c2da8b0b0e9a1ccc39e800300be055c2c088f109f21d44223936282af000c237904708de462c13783650536423403785a3007e493c90b86eb030a217c12083d51805017e0b9836507de28440008b0b0e9a0bf4399873d000e000c0ad815302ae0a5414d847b00be09b459f84f12bd2))))) (q (q (q (ReplayFast.packedGroup 6 0x2a9cb9d85850be200040e480eb072e50ac0c041c98c9a1a0c2f88791065600bc581979118a1060632686830f225cec0dd8aa7058a11dc195800128ce00bc805818083770b14553864d2e7611dc30780a10002072415f9467072e112c0dd833683935cec466922b03ea50142f88201071107062c695c52b5a48ac0fe86d283775cec55382c5065606ec2c686992b8a56b4264922a83772a9cb9d85b3029e23a4162832b0b6628ac05088cd0bd217c4b5084191b223e4c0fd979c832f00a43d8413d80521ec401485b3065e17c416b8a2b05d62a9c09e81718d8205c456c855882e30094000817105fa2a720b8c7912d4224ea09ec823119a16cc19785f105ae28ac1758aa7029e05443c896a10b9900a6006802882330bfc8a940fd8cd2009207dc26f17ce03ea070cd1b1555003619280fd011600341d580e0801b03f40008119001a1db4746400d8b620b7c07e832b0bd6062c1c3828d02320cbc0458001001a394436184a51556157208cc00700021a9c35f862a81fb03f431e80fd000204643ac87610d7604f435f80070c5504f607e81191212257a08cc11901fa12741d389490bd6188c09e826d0006070411f8338827b252407e849d074e022c28f411981fa022c000811911e649d408d859106c1046607e85b1011604643ac96bf0c4e046c42341198bd6046407e89090b62001c39d411981fa12741d380070b2103f63a380010ace5c7c95a826f01a6160c04582df2882117c2348aab1121034608c89f2814f05c4053402d805a180c0a18941082d00b62318143000e00b43cf8416805b15fc0d684ad11d9009e3308143029a084c0138cbd08e62ba2013c38b02862ca401380d1181e063c5248aeb0cc205340038cc70ef61bc401683b1192e4f9c0fb8c8b19220f1432380e3063e32e42038e1908fa5d8c45288a910ae209407e402d998e1dec3788b29181e084c115818f005a108c9bd88a51152227c42b88250fca213448081bb032e48340a386ab066e0c249368c9727ce07dc6458c91078a03f600782f7068a10a2016cb29181e084c115818f089e119c07e80b10192036c01689df037a04f464b87dd0d56210c51b833681a31984013814d02862ca42398acb07162bc4068844f08464dec454889f10ae1f94426890115e21bc456585330f0e072461c8ae32dca483431f839283934f9c0fb8adf03922b82068c14316522b2c1c58af10de229243c380070162032406d80d118724f9c0fb8adf15c200b4211937b10ae072600786d1013d00b607e8659005a277c0d0824b0632512c17d86c9066d0346378818f027a536c35587dd113e0344bb1842308fa03f44ef84da804f009c1c581c8804f050c5948473042a108c2258ca3181e15140138cbc842b11cc0a18b290cc205346518c0f042632f410a838b198d08569f8965926f5009e227844b016215440138cc68427151470a41c982862ca40e4842315ca2b2c1098661029a10bc5748ae515962bc45c4937b1152218c9ad41c995ca050c5948acb089e112c05885510a8a2bc40138ae881cb03940e4854518f9039607285de8393320c2818b6481cb154464087671912155c63f8c83042a14b40728add00023214641808b084211742eb8c7b11de19147e040e58392038c0728c752f0a31ea0e4cc8303924fb49598b310a4232120e4c18f1906085445788b9113e5d8c23e923718ee12845b241c397ce26220a9c5cd0e5a33fa032c153000e070c0e480c700ca08cc20c43278866113a188c03700863ec2055c0ab0d490b9e32884ca859f11cc35941ab8f0231120bac757035501b60ba806c85471b6425842998e0e0e7a138c043090d007e00e801e84a3168430f423984720c9a05ec2cf01790846333834083df008c4a641eb879e1c2a0dcc27114ed065e10887a28317001c1c6417d9616065c508416b919e224205bc66f016e09fc32b411d835a5c7c51d41118e060cda083c42f091e0a8c40a85ff149a1c04225844d01b65c7a05bcc332195027e6628299013e041c04f8ccb05323044088811d199200045778c87016e5284303411d813e332c14c8c110222321c1dc877d16860854278861d0e6e11b41138cad023a1d0404580f5254a1b7464680b1019e07ac7428c99197e24842178a6b01fa2202088c2991822027c6658b43022232640b58cc90a261bcc0c683b1269a4bf423980b10c260b9c91c416b82d60a6460881111932027c66582c513a6273c33087910c6a06e4a23416b813e0a64083cca50b020a6404f8b431996041c60841118532027c5a18ccb182204446528581020f041c2df8cbe8223273c4e98299013e2d0c1628111191a159c577816b199250140f889d102865a1447486d30c95044604f8ccb05322d0c60893e7055232942c083b700022bbc99985a2813f05f404f86311991027e04f8c87282e32940be82991822085412881110e162164948849d273e32341a5849d273e323442e883710c20444a0b8ca5077e2de414e92cb25fe5fac0c5830919260c440b381ee86971274a018cad1d6e2bb2088d41706ca23fcb8197eb0dbe1b6c1a5409f84a20a6460881110a7a027c65a8bdb15d90446128817d19920a646088215075a2bbc39b80b7256624ac45888b3194a1f7c90b811116f2078cbba8cb50d8e0d321d6c17d19920a6460883ad117215ac49c43ad90c64d74a0b8ca484a3) (ReplayFast.packedGroup 6 0x1e4414f41ff800e16cc0ff8387000a082410c806884130e1c00280070b662b6c104821504331b042458204842b16cc365952f10360b042774209800e15bc47d92b6840f171c2e1860b0ac507fe2cf800700c600a42d9816b04021b2c0ff85f100260e241a382e11eb2036c2c74201800e15bc2f585c7133907fe2d986cb06fe206c0e8c26f112105ae00385b30d82122c4068204817300a419780b903060f9a069c9a3081a1f142954063865e00a403180d308a6113c0e8854d26d6566c05d84570049034e03180d301ba07fc13785f1070e000c0b5802483ff03742d98013021502ee01482eb0025018e2cf85b3065e1b0c51984190b8e101c20580bb040a0b9c01180d70026018c17d80dd010d02ee014836504de17c414683872952521c44885cd1bf60cf4101897315f6448a004c009017507861b5880c83bb010481a40d78052035a0eac26f250907262f785b10e7e13ccb5c81c90afe15f42e494ab05d60b8c7ac955705f25a8c06a81d50d0e581419b867b0dee09ac120822883ab25eca4f97cb09361c7a0e4c5b12ec207fc11a857d0afe20343164111870204420cecbe1033a37b20e0c0e3285906ee10f88b6833b141c6f34199893a24820cbc1231321050e5dc8890815f00a41ec97fb03e607d444b876f033a02bc44b876f001a0f6c41c87592e3e06b40bc891100f60cb414a97351a9502be44b876f033a08940fa81f12ff600340038613032e050c26f84d90b6a01ec34d81bb2e3e5b1cad284750fa207043b78089000e295c16980af016206620e0c015089906ee3c881e0832f225cbfd8197107239420cbc8972ff608943b7819d04de050c80583c9032e081a0cec00d084201ec469419789ae1ba45104143800a0f6c0a184ad112e1e44b8f8443032e2b5cae14197882e1e443ac8089088600342568449080e065c302853502f1065e003896b09de041c2da8a2a82871e44006807b02f1041e48d8024814f157c275916c80f717c4014800d028617ac003807b033a065c29a8e51020e056ca6280c71606136405395690661029e6af80a6820f00340a185eb033a065c2f88e51035a14d422380b10922001c03d86130b6600540dd84d3020e48d4273819983320092083c0eb000e041c27a8435293a1c120ddc00d028617ac0ce81970be2394425285b32b4a14d422380b1000e01ec309826f0a461364a31832d0542066469c82cd195506660cc8ad2832f001c0cb41998d72066435c80cd164e06c43bc813f1d0a141c6ff8b3b078637320cec5f1001a050c03d85eb001a001c0a1811d2a9615ba0cbc6270add05c63c18809252220d4099415d8fc6215cad1937b01621e520a2c55301ba5b0209ecb7719860426283809e81b315f42c686030f4d035e171801281530bac17788e880c70cfc0e080210ca62a4c00980070be20bac17182ad091602a40328062815300040038013067e0b8c156848b1eb20bac1f785e90382008432984190152126c15192991b2208a408440a98ca62a4c2f8806387125f241a34021802618d4003801305c60bac0cb86530bd200843c8832b15260cbc03194bd0026065c3298a930656001c2f480210f220bac171832f00c60ab424586c10d360aec16286951ac9018e00382ad09161b0415d82c503ba035c0a286548043480410c4013867e06040318013004204f4227802f126a16ac22980250002155c28d88dd2a6e2a7408c84b301822b34281846f0b7100862f88005032e17c4009800100c603ac9c085ed0bd20cfc0c0841901520e243c883df24621a0c0f984130042053a054c0a90f2248c44088801082502a6bc981d3107e0ae42e6406380c60cfc0c0936319fd018e19f8181119a001c06c80c702a5004e0ce833f07de194c17685f1004a0704341878d00260c0483e882103fa018c4e580e080c73f2c8b091150f6a4042009c653067e1a0c3c688cd038206740c083ef152617c4054817105ae0394009838903a62eb441f401381520cfc0c085f1033a05c416b80e50ca61a0c3c683ef1f361ddc1b28025038200040ae80130b320f5c42e880b0cc2175c1228063050a17d415b89dd155645820b8c33f030205c2054c33f0302067422d8cfe80c705740008063067e17c40e0819d06a602a41904171865e0f920aec653067e1a0c3c68823033a17c4a609333290e119ca40929700d6183c3af82b511ba05740b8419d8382194c19f8181152617c4466819d07120d8c19583e4833b17b400086532bd206ec19f882308ee06042e481c90b1a067422a907d03fa0e8c222865b03aa20fa0e4c5f10002194caf481bb067e0604003848b2f921b0467f41c1867e0c8a0ddc06528c5067617c80a12f3e1a1c302860f056e060423b8323039213f20b8c3370be217240c080070b66158434d8170830317c400082c5154e5cec0c095c50646067419581bb0af65f220ddd73b154e0b140c080070382122a0ced73b154e0b140c095ad1c7e571432980a10be2000446688230d060c8c1a483a10ebe07c40fe819d28ce0e5c91581bb088a11044b48407246a145462841bb88ce112c2ab85f10bda165420c4181ae762a9c16285f1000216142be864d0c1e11dc0c081bb0d0e1a0c32f879100c608240ec820101d609ac134844b0676244c555913522a642147878867024a37dcb04915b1456458a100caa7039319542254181858a)) (q (ReplayFast.packedGroup 6 0x11b4006808b044e00a429f812319ed02463a380d5023e0094000813d0e8e035404888ef11225f8423682a881231d1c06a800d018600a407a80cf01ca1114048973a819f03440678199001a00a408d80a7065e1cfa08dccb31962302c29984d681a3033c00680292d95033e3a380d5019e000409e80b1001a00a40128cc718263224653846d01de068c6578cc12e0e03442038200819f1d1c06a811b2e2e1c3406783cd094a0824000813d0ef61d1c058800d00520d94012808b08f603444778c090c3a14fc651819519520b7414e864511ca3f2c3b28bba8237089c2b3811a81a300340148212819f1d1c0068029004a022c00080d10142033c11392890ace24d4b8681690541033e3a380d5037a000409e8025001a0d943a380b101a20a74b8b870d08f606542368669019d06f6000813d004a00341b287470162034414e97170e1a11ec0ca846d01421dec01481bd180e31e464d8e8501de02442178ca0837b1d1c058800d06ca49c442d85cb04d106563868ca3190608545cd88fc81a31d1c06a80d1023f089c08dc001027a009408d846d001a00a404596cd2882048c2938c7a8237022c113800d0052048c64140d18e8e02c400683652e2e03446518c0f076e23f443087e327e606f464b818f2a6e32f2068c0010e8e04f401280d508da022c11180cf8e1a11ecb8b8001027a00341b2826907a62a3422e8c9a80db1abc41e405981aa1d9a006c22108be016408d800d2e06033c15d806c801b0164006811b000e1b6c9b880d100b2046c22f808b00da258415d40d181ea034208dc059064a079422f8007056a0094000800d0bde0fac07a80d1093a1afc75b87d680b301640e881e4819f0c940f280070bde0794045811b25ea092c511406d856a022ca20811f03ca213c22f80070ace01b406780c30bc600348b0819506b23e4cb9d419581163f2c0f2826f21b2221c8a9405988be159c2f281950a0e016215dc5670573009400083a8856b45040f2826f174d0ab6ad6860916fd08261048cc113ee32f213ed141210e09f47e642a998120ecc64d42a781ea0a8e04592728543048c47741e58ace2522021c0430e2a131c0f240ad915e24e2020c007004602b40208b5c853f019428540c7818e08a4288429986e64c6a135d1710e2e45ca036c025000201b44df426980020094477845d18fd093e66c846d19ad092e21888f88487424c8339095210e09063348f6e846b4d9c1788bed28f908ce0c38596845716bc00b41e5849e0fea0dfc4d50cf50626011939482a7008c9ca80048137001c50d937f01d50186011868080bf1bcc04d403d800e01ec0f24023867e3d54312862f000e00a420b803d045609bc4d08295011201842e9856100be06fc01182e710764b6a02fc6250c5e000400385d30ac218d4aa1865300be174c2bd95e90546062202fc0af0052000431a823300be2aa4329800702a6173467f8023086e14842a98a951a2508ce01484930c2e2a92115c03d00022b5201ec6350456105c31a86250c5e0004014826f13420a5404480610ba602bc01e8025154a017c00a82e72b8620ec0be403d805209bc31a803d0cc208cc552839b0002198402f823507ee45bc80986eb030a4af211ac87110d21ff43cc95fd21261bac2b64233a0823fd4822904d2bfe1bac3d5422b80521dba04cc099045a02940668305087a140c3798d8a82cb0084241416382c605943ce4225914618a4419421980420eaa10acc830c3a331a104c50f2c6227dc2998c12840f28b4a668774840310e42e2850314d107f63c483dd19d907ee2d4824283ab0d7c52294131cb106d61cc83328343061c1be418b893614ba0bac89710c905ae2cd889880af001c1dd840500ad044e023823f0119042e138824281a71c5cb1540b9964e03341b885071ad235742388b0c80db2644236840f147a1aa2031c4730225015600380d08083001c3c6887d053d0086031832b00420104085826f05220e1c02a84a50d8e05ac14c855d0172179202ac021065616cc08585eb03160e1c14885f104de0104197800700c600a41b286ab0bae05d42c682991226183c30480552cc207ec0fe971700d2591cb1f8cff100e13bc0368aa70d9a068406980cf063a0b2a0bac0070ac21a6c34b86d303f606d2085c1750b66042a0bac04100420cac00380290b6617a40ba83a103e207ec46689ea8083008419585b3051a17240ea92fb03160aa400940218b66010414692fb0042075614681a6808301041048041070e075400385b30d8215842e38387000a10620eac0070b6601a456d82150ade1afc103404180820cbc031859f03aa05ac10089bd03ff265c821416b8b3e05aa0eac04100c607fc363883f0b0a167c19789872086060c4d58fb3058a399400981d483ff17d42cf8041065e0cac03180291cb21c340348ebb071209bc0ff82c504323e9c819835b209d08660c18fb11faa00fc3cb41ff99fe0764632899680830cac03181ff043208942cf8585065e018c01484a50d8e0dfc8218499008208ac009928504de340a115c5f5058a08ac33087bd13ba42a2115c2c50b0a4a141378ae6844b5c5c01483650bae01a4b238ebb071217c4b1f822505c2159c171920101620a7442989550c8e52944d18aad157a0a9c56385691091089667f973b154e1824a8c8ef1290e0334012421983fe08261c38be70c9a) (q (ReplayFast.packedGroup 6 0xb489f4057ab0a0802016c1c506ee033200cc023005a101c00c805703b6225c01486130b9a37ec1038221040625cc1da84250c8e59a442c85d7252251a414a401980461e4c02b88970032197404c4019804600f402b8897035a09bc01480cb28ae026c2d8807b0b82006412a80f705420f240be80248137015c0148897007a032ca2b80230f2606b4b8f826f094a026c14d808901b215f429b892d0dc60554903844903ad036601480230572041a065c0230c0a0ae40bc409b8e9a0b1a04cc023035a5c7c014802d080e4ccc07f94810ce617cc48881b480af00a444b876e805b00b406c82b8807b225c011802500ae089c057803d000606b4173809b0a9a026480592e902310266011854d112e000c173824b0c261aac2da84912b4a48a40ed80988137008c00181ad2e3e129c2ea80a70282124410a8528807b00940118057044e225c01e84470892005425385d5014e46cc2488049013500f6012802300ae02bc0d88219112e0b4c052820f044e184c065825d004611342ea803d1a01032e0128023015e06c410c889705a6029410784170546129c2ea84910d36032c08e42a38046184c12ec4ad049618ec42d88c50e4a071202bc025112e008c0148301062a015c2ea825d060616c415181ad005a3404b70840714c10a8e014889700ae008c01283150baa097418185b10bae02bc0ce80f3055a184c0018627045a086416d83b3080e0a8cb3486412f0d015e011805686030c0418ac4ad112e008c72881788603226c0578025112e008c01484a704ba06741568301060616c407982db045a000c0d68793005a19e4b708c490be50b6e2eb8023033a184c10c935d0766216cb34881d0c8e2144999829d05b603c2079c0f308e63692180c023112e015e02b8e50846b24d411a418b9eb2062a17fc6d32896279206bd7cb112502a601182e300424f5c05488e91336035a036c77900d90bf6199818b06710bee1e280e3085109c601180130d01074603083d50be217841c48021005e053e4cc806881af1934329814f03a20c6c05d955701ad077624a827103b90bc6805950505e1099e133917085e33f3486d86ef0fb500060008600853f000414f40c78002031a04cc0010131026e000809a80eb000403a40578002015a05cc0010171001e003872c83c3001c0f040d9800e0362083c001020d0476003811c82fb00040be42ef800e15ba016c0010059009e000802685cf000446742df8002115a16ec00708590526003814885af001c33e410180020402169c00106390b36000843e859700041cb42c18002142a065c00701950976000825c857f001c59f42bb800e203215cc0010a69076e00081da827f000409f42b580021b5a0e3c001038d029600080a4855f001c51142ad80020fc2154c00115a905e60008178854f000415740cd80020332151c00715b50a8600389de802b000400a42698002249a130c0011521097e0008b36849f0004a3340eb800203aa125c0010d7108b600089708453001c43541b1800206c2113c0010459088e0038a428443000419e414d8002053210cc001138508560038f66841f00045694209800e242a08ac007022907a600381e884030004a9641e5800e178a0e8c0070fb10726003890e838b000459341c38002489a0dec0070b1d037e00080de836f000411441a380022af20ccc0011589065e0008afc832b0004558417f80022c020b4c001156d048e0008af2823f0004584411b80022c12088c001159103d60008b3481e7000458d40f1800213da077c001155d03b60008ab281cb000458340e180022b0a06ac001157d03460008ab4819f000456340c380022d22048c0011559022e0008b4480fb000455c405980022c7200fc00116410036560800184420034045800104320c92000c091011601f403f874701aa00045f3800d004201643a3807d01165104003838900525714b9d865b0186038418a8313093a0ae400f86b4818701f40459441001a01643a3802913ce2aac15c849d09ba1cfa03ec08b2882001c006805907120bb4067834f04be030c9698e3f0da61dcc06880212f92277c9748557096a01f2068c00d00b20e24067834f0186244c00382610116510436985611c7e4b4c01480912cca155c0e28d048187003402c8389019e097c048874701ca030c06880d529020ae2061c00d069e022cb668007000200840e181c90185039600680590712033c1aa8747005200043c9856715560ab4b9d865a81a3022c5dc40cf81e6022ca2096cd001a01641c48747129e0354b1240c380022f9c9c095ad12890306a1c848280b303040459289044e0164544938080b300343a380d50182008402c808b251200045f395c51036030c0488381019e15441518747001a00a4077800113221294003800d0052009407a80f1049e277c6c98369048e334a067c00d0e8e00a42e880cf01de33fa067c227001a1bdc0884059811601640488497001a022c94480c10702224a060c08b2512089c048808b1512259c2414059a82e022c113800d0052048c3a380cf01820162067c74701aa025a060c0cf054e14b404592890e8e0354a51808b25121d1c05880d5171a33c466785730182083c1e280ed1f96060c0bf8385036d033e0458227282e4e34006808b044e1d1c014800101aa065c006874701aa022c1138029019e048c3b340cf804a) (ReplayFast.packedGroup 6 0x3d6004807505aa07fc4228138802b03d404d84df02860b14b9d80bd03c6005407a809b00ea1114012824b08ce1184ae284071b1d050e05e82c503c65cec16580eb01ea026c0ec84a503d200240a487171f96454c0a193c1097a074c4eb8bbd10ee44d20f1c0f50aa603d404d84de81eb03d404dc09b017903d6004807503c6067430e80f483d300248b182d5212d03d607a819d19c600920f1c1d900122dc416a93268367090c012417981fa06720b1d08705aa454a07fc2c5154e093cb9d40f38dd245ca053c3c7004901d600c8aa700060b1400a80eb00ea006405381e90895029e00182c501e60b0403a80a701fe1b1400182c501e60b0403a80190012067430d81d902c609bc13980230656050c1408d750ee234120b1c019058a000c07982c103b200240ce861b00ea135c0b1814305aa06cc84380171f61058e07f8003058a03cc160802110962d5c5e283b3112103fe00c80750e7d03ce03a80190fc101d605e82c5000615441608025003203cc113807503b103ce05e8445058a000c2a882c1002a02c42a580250a5a0064004846702c6091432f930701fe08b40ce885101e619ac33283b326ba3d0442c81e32efd058e05e85510032058c0128009033a19a4001822d058a5cec10582cb014204b42ae84ed076603ca0b1c0bd058a000c2a882c1002a152c07fcb3901f24652016c02d014902f600c8aa6812705e417b405188e61e1c77288b3118e485c4578843252222e40c78533043e0f1432380e305f60bdc95d82cf0f924fa4a86958d00a216f404980b50b3a058c05e40c38186000c707849f01fd030e00180c285731d640f241019fae3e9c91e8fcc81f31544156806926ca101c44d80f9082e1064231869b0b660402156c2ad0d7e1b142228735125e1cd4398872b088a0ae416342ad8e6a1114398872b05720ab4163c565082d0ab635f86c505590ae635f86c5078220bc156c2ef25aa10c428e8045841e0092009c013008900b6009802c80eb004c03a40b9802602e2154c01309010676009819c827b004c09e40fb802603ea153c01313210a8e009899482d7004c0b5427f8026237a139c0130b35029600980a4840b004c102427180260a9a133c013120d033600980cc83d7004c0f5424b8026092a116c01304590976009881a844f004c11341df8026077a107c013041d08a60098be68433004cb1f4215802637ea0e2c0130389081e00992fa8333004c0cc42038026348a100c013173d07f60098dd483db004c69541db80262ffa0ebc01317f107460098dba839f004c6da41b580262faa0d8c013176106b60098b5e8323004c6a3408b8026022a0c4c0131a8106060098c2882fb004c5f94153802635ba0a6c013179504e60098c0081ff004c70840bb802634f2054c7972a8e17e48b340959ab24222030c27f0bf901063348008806f038c10b8524805f11fc44783f9005e21b42bb86b0805f169c92383fa801345c40048fd5008200dc8d0802f095212ec8c991990d3604e402395dd03f100de260802fa12a002404a8fd4801301bc01780090536453cbf2919d0dd6027a004c037154e010419791a1006e406c84a8035005e01bcbf2919d24ae1fec3dd89a500120f2a01bc02f00de5f94020809b04cd00be0208061212a45c401b802f094a0fd443887fd1e72026e0328049058a070cb9d4061a2e200dc01784a507ea21c43fe901b013645c401784a5135e4252017d171006e0104017919908a612ec1fa909510e21ff40f6829e805f45c40178061134900be8b8804100c2406c227802f0722068c43881870ffa026e8a7802122c242541a191a080c301040e7909508760b02020c0610136467484a8021234245c4827964f154e018404d919d212a01047ea904f22e200848d086ed04e6439cb2782c50c9e060c00b8f8b035244f40758876813745c484a80411aee3992030c041209e3f548a7917110f24252020d171209e001413791eb212900be26084a92342399c8c9401380260182011c0210edd004e00981891159004e05d81530046018419a80ff0bd217b405480128047026c19a8061004200bc0e881890712008c0249729047e12ba011c335031201841c48023013600840178041066e0c4c0c0900b1ac9026e04d8334829342548428717212d02ae1378b2a80af03743b74045808a0cac107805700320334043c1d9030a2ef2022c20f00ae006419880210842021c02280ab04de0e1cb9d88910386000c17340ab884215040a684590905021e00c82df089e021c05588c080af0cbc02b81490321021e00c808705bd052602b801902fa1354154814908a6020c05182a083230a6c074814c80af05f4269801909aa114c0e28149014611e406684ff0a0e064411480572e55064601084d30032135422981910292028c20a829300d60a820c8c005029a1064455816082fb0b34066416389421ecca088163100905e602980bd8bf6024c018807914a61e943d4921f0af202f40c8872282972f2403e8b9712b225745db878709d20ffa0a4c019089505062038148825b008460b405f8762017a08ec66103f902ae71f80aa823302bc175403d807a40b2083c0211f9103fe011832281ef0edc09640d980322372065c6e105b9026e06e8270813313340a5403d895a19fa00cc019007a008c3638178803302bc0128019112e008c01480a505ce)))) (q (q (ReplayFast.packedGroup 6 0xfe0c880e51856347c6a4821f08e606ca01ec10f01de00f405180af000a0444bfd8123007e3e9a091c0a307b207cc1ed8759000a3f244aa89732936235c43f84d105563f42088c0af00263ec401f8fa7065e4cc4be7403f9f620024009803f03f61fec1ae8fcc821f173c0774107843e086c006403d807a046c10b8b9c807b028c0c4811b015e0b8c00480dd1a86177420e8d29173a00142aa83791f96041c11480cb1fae0b0c38b803d1a8903be0098ccf00260a9c24f812280b314e402c40a3820a03bc06e801f1a860dd408d85dd2b1e34a40028b9d09fe0a640518d3681df04140778025021b11cc04840ef803e03746c1800500262e840728cd100e60a6423980ef021d04160c4819101ef141c10040bba7e20edc43080f710a2057410980ba81ef140c10040ef8162269a076c01310050386282885081bb037464540df8716214206ec09f0a0e2d9a06ac6470bae2ebcac682cf0a5a151a02bc49b00ae00140b0813d01a65f34013c0270049034e2d9820480af015c00c82eb0edd03460108336817b04f405e837906de06c2052c6730e99003e0078b9280b31bc4bb1920d08fa1aac26d401f804a007c0e881cf0a0e053200fc05908e6007c048c5070019016602c8db70122029454b8bc900e613fc07a8dad014726641c440918122027c09e8b6d004a009c2828c9c813b04143d9817b025226a2048c01318f102160a5814c80bf012403280df014602bc0e1805f070e001414f8329065e129400980090cc6072c186865b01a606ba02fc76f2d56012403280df0146027405781c30eb6201c02f973b041d017e14f805f09a2019402480af0386043403ec8d70b99017e032804901be028c01cc0af0895003e68a85071a210036067805f001a044407080390a02068a006c19900fa0374007800d0122021407b93f0810b0374048807d076e003c00680cf2e2e0214357830480bf021402f819e810b003c00680dd012214cc070405f8026065402f81410222038406e81990f0e004c0ca805f27ce03b432383c5001e003404886f101aa033406781f701a21b4420f82211142021444d40d5801e003437880dd03321e1c0488ee51cfa22bc23e8409019e1b4436780d1246e035202fc0dd012204fc0b480390222004c06e809107620654057800f001a066417180e1053a06cc63881930d4651b423685188073004c1c58194801f0674007801901c2033410981430345003e070803902c604440cd819901ba024413081b302d21c240d283a3053a0e849f688af252222d429f877b01da191c49b80d101de0e1c06786d1001e017c389866d0bae2c7a02fc03902c604440cd80dd01224fb44579291033209840d981690e1206941d1829d126e0344077826f00be068c06e80910a7e15142ed40ef833203b432380ef048e0bca0d9d3ed116223143ef88af108614fc37983b107260fb431f920c8337037404883af00f9017e25281630222037404893ed1166231c45888c5003200e40768199019e06ac02f80ef02d20e1c17187091c7e4b7c17584f90632295c09a41278a96006416b9479024d00e601c811102c7058c1c581a28073038401c936d019900e606e8091075e01f406e809127da22c446287df115e210c29f826105da4f9c0b4861105b248e41f68393054a205c0cd803902561f520cdc0dd0122017c0674159833615249fb81f302b2072206ec013032a03749b1819f82c6068a0cec0130329058e07081438a02033a0a0c6ff2e9904b62ec86432b15049e21793730bce152ca81819f0fde55ea08ac7890c8e25dc48282830a9d03fe323842b07a209ec48240f5811e3f22065c0c9064d030e323853f2b1902b67ac804e8133006410c8215013202e4b3281408133006491b80cb099e1142030c08f0032004c8138009074a402c04c8eed22e645bc030904481330e7400990331d32424c84b9087030a5e5caf99343013215dc2ba868b10da1c5412882d1113a0844056850c811f00148a0808f04de12e2047d141095212ec52784a5003200141378083011e3994852408f800a09bc8a0808f14963994a4190a0811f45042d3887b2a7a011c8a090a11ff60454b94808f135902f60a9836d03b5028610e847104bd026e012801300460a9a043c023004901d600982a6809f0ae4b554023808245ba00ac2f7120a013a009c0190012021c30e809b01fe0764009819d0986058a009c09b01fe0b14b9d80a1002a004c26c869b0842112c011860f0575004e03a80bd058a0054222802508ce004a03ac09b058a028400480870c3a005403a84cf084210640968465080e085203ac009010e1874b9d8075058a08d413f915d05aa424204dc09b0012021c30e821903b206a40508009010e154c06182d50e364242061d0851f9608ac8a940a1817a0b14b9d82cb000a020c06180a114ae0024043861d043208542a99206818702f4b9d80a1057d021e05e973b01420b1404380050596020c15f8087000a09bc00480c305aa2242061c087000a09bc00a839d018600842c581b28187421c05e973b0142001452b812703b2128c5de4087802a02f4b9d800900ea0b140618021004609bc09a84a50136076404381390c3603d47d8908725d6002c2cb40f580120b548f59152818703d400a807501fe0cbc5de92c505361d0c06140f5801201d410581d901ea3ec40c180fd0271) (q (ReplayFast.packedGroup 6 0xb9201cd3c1001245cc2448366804719d47328027004600a401c80870cea3994009828b073a02ac13a90da80c70a9c05280a0804719d47328023003200e404d40238cea00e4732806f01ea0184013808900320094011809880b3006403780f5005a09c4065816f14ad00e633a802705220ce40318675004e0a3c148802500b205bc20a8039005a57b452b4039851e0a440b78025002600e40ba820e80b300940318675004e09c405c803985225fec2d98059007210c428b82ba80c719d40138013052212dc8a0405985224b142d9841502da078421786c10aad010e009953c807f00f402c87870032041c013800d08e64fa4959852d007e010c471403f80b20034239803d004e041c3c393e9256614b400c803f104e010e3e38547059d00fe02c800d08e6009c01e878724fe175c32386ad120900be02c803d020e009c00f806306ca5e0c430885910be1f1c94888c7005e003423980fe805f009c031801900120014009803f0086091424180212776223c188953d0a0605240174043804a007c083805900c60d94bc1885d1016009c00c8041050a1e1c3e98009007a191c42c929105e617ec17b80e70c7201e4010807f21d24a8c13182c90086437c802844521c501fe0d3807880c7007c0138063001a0dcc03f90d704ca088203fc03f003e018c12281c71f220882031c03d00b2191c083802708e6038c03189a32f0603d413d885925220bda031c0e308e6191c08a827704f2018a02cc215007a00fc02c8027020e01fc04581c10f8620dc3df929101022214a4783fd2486101c0fe40818116009c05e815302ce04ca03fc059007e00f401381c5011601cc4cc9435017a054c2eb816702e101660ed803f804a141c0668059007e0d9403a8019007a009c10a8219080e266444d9435028a084c20c81b108fa175c0d6817d00de091c1c58287027211ac407403f8a0e033402c803f011e04c410a403f8a0e03340068059017a266401f4079804e001403f4059821a016401385dd007a191c00c810703563f0452f88e311b6141c296801f0f8e4a44006867725760b3c14e80b1259254dc5ad4059821a041c01e8647004e17740d58a5f11c6236c28384fb0a02007c3e3929103ce0164038406d8906009a02cc03d001a0b3c0588647120a09140838fc10a5a006402c8ba501aa5b043f0915f169e0ec45da40598a5a006472196c10fc22d6429f8bee80a34f9c01e402780a2004c09e81091906027c28280271965014609e800d093e2dd201fc473042900ae13783c72a8e25fa003c055000e00f40098b91001a01d43868b8d0ab6252c4a38019007e000c3b380510a7a2e2c5c38127170a29b4211802a80ab001c01e800d00ea004c5c68b93128e252c5c8810700aa1d9c01f852d0a7614c45c38307171500fe32383e3007e573a02ac53f00aa0ec4018405588e61e1c07183c50a7e4fb401887c9037622bc0c680b50166027411840318c8e038c1f187c92b9e4acc30a8031115e4a4417b82f500a64afcb178078807f038c32392b32b1a1f24457859d0bb24a4442180932575001e01e800716ea00fc4a88943127e04f400682c501022dcc0288003169500fe003813d16ea041c01e8b7b001a11cc4a1893f058a13145a593ed036613a45b54007800e003401e80e3003204641c3810f05c602c41ec9557053a08340fa857d0b1a4aec02a8827019a08ba003c1d72d5604640ed8759000e1404038400783ae032406d81db000e13ec0da403d812203bc01e80dd00b2348401f80a300320b8c1588b9d070e07dc7398d1903e20dc404786d301f5016602c80911739016604880a30026333c02c806d0716038202cc091020a028c49e886110b61f8c42b8889118a02ec6138505076e214404280591a75021608d8019020a084c2a28084817702440518013199e051407040a38122350a036c06d1a890246051806c810b100469440598a7226ec0a3805880db02ec06f403f807e01b45ce403f807e01b40488d4480db039405180de807f004c042806d007e309a036c0f70de600f406e818d076200fc6678d4300da21444b996ab02321d6406480db000d03de68f80f70176347207bc0a31a39037e01f8d488147028c5d080df01ed028e28380a30716255206fc50301bd02ee01f80ba81cb00fc04880bb8a0e2e8a048c03d260e037201fc03f0122039201fc03d01ba00fc32480ba81ef004c66840bb92e6255405d8d25032200fc10f81591a7e14c437884e3028a334205dc03f0a02141c42881450147004c5be4085807a192406e403f807e127c0c0403f803200fc0428203075e02ec0514085807e0444bfc8d2508e6280429f812d256622bc42188b1118a03dc6928473058a087c28380848223004c15397f9199903de29f877d0de60ec4308923905b20e4c3908619103100fe3868111007e127c07b4111807a0374087811103224ec466841118026141c5be410f870e0064b5581cd0eae39cc0f883a10da60c640ba80fb85760a6a051c473014500f6137803c81df004c66740a388de07b201ec0a301de02bc06e82e3007a1e3c08c97fb02220324aab93fb2e3203ec0a8403d81ba00f405180af021e048c037811f071e16cc1394123807a028c06e806f015e047c010807e823f004c0a4953d04d6196a088c0a3015e03743c7942f2ff640b437f824902c9043e08f80731745) (ReplayFast.packedGroup 6 0x167401b8033000212940c1804507f2005c97588710352002c3d7891d002a2ee202ac2ed00a900fe176803e805f0bb4017407b85da035a03cc2ed061500f657f803c80ef1fac01e4075ace200f2035d4870079019ebb0803c80cb0bb4aab40638e4e00f2000c0012125017e000907280970be401e404980020a22022c001210d010e00090328077000484840398002420201bc0011f6100d6000909680630004838402d8002419a015c00120d1008e000908a803b0004847401b800242fa00ac2670bba2d82008c0012109003e1c38026800f100c19b40018032000403c80068003004c000800f00460024008832f000e005402191371f9a45cc8a9803524be1fe43fb88c311aa02fc2d288cb04ba45b425585f911b2459a008c0090b52004c0078023005a008400840158026008c6c2401182161fec409886f0202402c7768a87035e20ac89b4007804e0006011800104de39947e640018032002400e826f0056008c7328013000e017c0538000800f006c1378013000e399400e802500c64502003c01b00460a6c00e826f005600dc008805f000e061c00a40118036008c01a826f2f1a1fec3d68013054e00f432383c50526091473287f3024a16a4007811d22a6164c0189137002200e427095431052109c005833b0d220c3a01bc01b00460a4c1378e65006a5e343fc88410ff61eb4009803700610076175801b0046003c199829300563d64171801d04aa08941508134803b006c01582eb003a008c007833305260b8c7ac85b3009200ec035954302e60a840de813501f2075201dc023083100e62fb87130f2d00deaa1833b0b2603cc0d040318b263abc04a402b8036003c198401d8036008c14d401b80360074137802300563f2c16a971c803b0074015c02b04de00d401b402b806a00c4015804900ca00e422280290062004c197826f023e02a201cc03100260cbc014826f117a00e201bcf1f2f1900c600780d1005b008c210402ba02609bc01d8024803b008c7e6401b8052002200ac5b3004605aa008c6470029003e0098023001e09bc03c802906520cac327810b0ff621bc8058f65111e4a5c20c400f804e004c007832b0052193c00d828d0652008c178400f8036004c00780230526095c1298011065a1a742d9807b13ca007490097232a5604ec03e80130e99004600c801b001e008c1498257002217bc00e4011801e008c14982532a560ce4015801300fa003c011829304a6004c327823d0ff2230c19c802b0e9a0042015c00f00460a4c12a80190315006e013800f00460a6c14b80290656095c2db801b003b0c6c4f28077056e1f3c9fc401b801e008c14d832b065200a46a880132a56465401c401192f654ac34486710b125414048400f801e00a4011832b0652193c00980112016006c06b8eed111e0bc200dd00b0026008c7768d75004d0046009800f00520cac3278329004609bc1c18011051a0bc2008c02314c5003e00780230022173c0334011801e00442e7815b010900460118293048a0a6c00792c50006004c137803d067201ec00880750012191c425800d17062e4c0ab8905252221649ad83e90e3600c45c6401180460a6c19c807b0b660a4c2e4800f00960044043812f05c500461ac835703ca0abc06282b2801f003c008832d0046019c009802709f200b42528eec8023003c0408338801f004c011826f0536003c196869d00225fec2428055094a541403f40118046003c14d82930b921a742d989e500f609bc009801b04da07bc008801d04720734075874d1131006e009826f0046003c19681dd04761fdc46a829b0526172434e85b313ca17d403d83090626006c3b38009109616a45c18b810c1a188200dc023001e0cb4149869d0089003e19c802305360a4c2e48013005602bc045826d003600dc02f800e806f02bc09b8036811709bc0098339005602bc327823d0ff221041e7802305260a6c19d82590316017c2f7816b06f6004caa380f280570ce409b802305360a4c2e4826f002600ac136801b047e129400c803701d61d341de403785c617bc09782ff024100ae19c802305260a6c1378013007a0c5c12c83570032193c11e87f711aa062c03a800900261d9c2eb826f036e09a415d88990bea097c4df80c30c41003e2eb803d0612022c8168037053a175c01182a70002191c95d929111b600ac441800e806f1474a9b82a70ece000404b86472b1a33646878b8d1a12063c01b408b8bae09bc01e830912f6161c2c6857f01160af4003851d054e1d9c000800f018633646878573006d02468dc89172375022e3c78922810f09b417f801d2e45011612d8313004608244c180450192365417440818046009c0b080e90b66081a03fd0531f9206147d44079802654f4016404586b20792016c27d004700b400980230cea009c0418079260e192402f807f01b2011203fc6751cca006403f40798cea39940138083005a008c0408087228201e400982a1018e1d340bb85cc810f0064009802d004619d41978085094a00e2040c02d010202160098cfe810319d4732802701060064016807f80460a84193802502be1e84107407982060b02016c675004e225c7328023005a05d40aa8675004e0a440438218805b008c0238675004e225ca54808300f25ca4012802d11ae01a2016c06f01ea00b40a7827080f3225c15080c90196))) (q (ReplayFast.packedGroup 5 0x2e001800b0bd609bc0048007002a5fec2d9889702320f64171813503ea1b0403192d500aa212c26a844a8017000c0698014801300240018025000e002c147805880170014004c8970006001c7ac8011002a16cc139800b093652a40fc8009006e011400e8233095201341508c49022d002e0038003002a16cc1398011112e002401b80450086169c246800b046500560018007067200541498056802b001c44b8f5914fa0bf2008c0ed000f000c2cf80030042225c00b8011001e000c010900b000e01c400a8021066e0e1c03d82a900a25812003c011001e0e1c1c080030042225c1c5800700ce25f400a803f18d22ff4018802b0e2e017a008c0030b3e225c00880030042005e1948045006a047c01c83110982263a008c5cf0022000c44b82e30bde17ac0108383066e266c0218045006a047c126801c8023000c114802106ca175c44b900b004e0e24b3b97c905c60b84032806b00220a8c00ad28f006d00461c48003004259dc0139717003e0d942eb81eb10ba202c024801107160ad2001c003002a005c9624015802a008c0238003112e00bcb5581750eb205542a18068805f00bc0478047046e02340898027037224cc02e805b094a00cc19686c7037e28141a8871b119100ce0dc83a5060602dc38b857111d621bc1f984be805f0e1c0024015802e000c44b801500460184198869d05c60f6c6c680050eb202b41ca8a1300d1008e00b829b002e1ee401340158006005c44b8023002a0b8c0178005010602241988f59009e0e5403c402f802e0a6c00b801500463d5c20d4023802e000c01e80770096225c3dc89b52cca018c013401780060e041c3800f000a0302001c003000200cc375802306ca0054122802f053601bc44b800904de126ca54803b2e525e0400e8039002e0cec9208df701e216ec41687990ada0f842844017912e005c004403b80060d940198023005e0a6c0aa81748067000c0118365005e225c14d806f06ca005412280090002010c3758185179a076c06786470cd225da017c027003e00bc1b997f08047000c1b28897001200043dc802700ea005e07e81de802b0a54036400381da005444b803300063d6400b849b065e5ca4279822300d1005e008870d112e44bc0228009058a0e740218017065600e409592110e3a17e401d82ad0045005e0008897002e0022019c0450002005444b8033065e00d408f86e5098237ba019c043002a225c00480450002130c0bc40178086011401a899f002100561c580ed094a225c00a832f065200d401c811f0d1e13940224015912e00240008043002a00142c5826f005a01141ce82410049005644b80090002) (q (ReplayFast.packedGroup 3 0x5c005850700290066000801307b61d641ec81f3258a5fec00f802109de526c93386c91456009c011801a800f006408f40038026000a000c0070002004c00f83891332008c012400380060a9a013c003012d008e001820e8043000c67f401f8006173200ec003032d005e0018d10802b000c68a4011800605fa005c003172500260018b8c8003001c014826f000200841468291008a00d401680372442014c43887af123a005c02140018006001c0148013054e00040208024800f03b4001801304be0a9c24f89be8007000c00580050bde17ac04480070012023c20a88972d5602b40ba82e30eae00944d884110171) (ReplayFast.packedGroup 1 0x4c000801d001a141c00840018002000c0098007070e003c002803700e6127c004400780260004bfd8019000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36383 : (runProg 6 (evenMask 217) (s36383,get4 s36383 0) p36383).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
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
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h24 h44 h76 h82 h88 h90 h94 h98 h100 h102 h104 h108 h112 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36383 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,(R (R Z6910 u82 82) u104 104),(R u1 Z3 1)⟩,⟨(R u79 Z751 79),Z4327,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1787 u36 36),(R Z5055 u76 76),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2731 113),(R (R Z5864 u112 112) u124 124),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3665,(R (R (R Z7202 u24 24) u82 82) u88 88),(R u100 Z174 100)⟩,⟨Z986,Z4684,Z986,Z986⟩,⟨Z2107,Z5203,Z2107,Z2107⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6130 u98 98),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z349,Z3873,(R Z7351 u94 94),Z349⟩,⟨(R Z1177 u88 88),(R Z4797 u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u44 Z2254 44),Z5402,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3162 127),(R (R (R Z6362 u24 24) u88 88) u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z579,(R (R Z4116 u76 76) u124 124),(R (R Z7542 u24 24) u88 88),Z579⟩,⟨(R u90 Z1421 90),(R Z4940 u76 76),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2528 113),(R Z5683 u112 112),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3269 63),Z6588,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3536,Z6976,(R u65 Z27 65)⟩,⟨(R u15 Z768 15),Z4460,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108),Z5087,(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1870 u98 98) 100) u104 104) u108 108)⟩,⟨(R Z2778 u38 38),(R Z5964 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z226 65),Z3735,(R Z7232 u82 82),(R u65 Z226 65)⟩,⟨Z1026,(R Z4720 u112 112),Z1026,Z1026⟩,⟨Z2134,Z5263,Z2134,Z2134⟩,⟨(R u113 Z2953 113),(R Z6184 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3978,(R (R Z7408 u24 24) u88 88),(R (R Z403 u88 88) u104 104)⟩,⟨Z1274,(R Z4857 u124 124),Z1274,Z1274⟩,⟨Z2339,(R Z5460 u112 112),Z2339,Z2339⟩,⟨Z3200,(R (R Z6399 u24 24) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z658 79),(R Z4174 u112 112),(R (R Z7566 u24 24) u88 88),(R u79 Z658 79)⟩,⟨(R Z1496 u94 94),(R (R Z4964 u76 76) u124 124),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2544 49),(R Z5730 u124 124),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3327,(R (R Z6717 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3585,(R (R Z7083 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R Z888 u26 26),Z4512,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1923,Z5137,Z1923,Z1923⟩,⟨Z2806,Z6028,Z2806,Z2806⟩⟩,⟨⟨Z276,Z3774,(R (R Z7277 u82 82) u104 104),Z276⟩,⟨Z1074,(R Z4746 u76 76),Z1074,Z1074⟩,⟨(R u44 Z2150 44),Z5306,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u90 Z3001 90),(R Z6232 u82 82),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4054 u76 76),(R (R (R Z7502 u24 24) u88 88) u98 98),(R u65 Z450 65)⟩,⟨Z1356,(R (R Z4899 u112 112) u124 124),Z1356,Z1356⟩,⟨Z2367,(R Z5503 u112 112),Z2367,Z2367⟩,⟨(R Z3229 u94 94),Z6470,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z697,Z4224,Z7685,Z697⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5001 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2619,(R Z5819 u112 112),Z2619,Z2619⟩,⟨Z3393,(R Z6772 u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3618,Z7162,(R u65 Z118 65)⟩,⟨Z961,Z4638,Z961,Z961⟩,⟨Z2022,(R Z5179 u112 112),Z2022,Z2022⟩,⟨Z2859,Z6095,Z2859,Z2859⟩⟩,⟨⟨Z300,Z3830,(R (R (R Z7313 u24 24) u88 88) u104 104),Z300⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),Z4771,(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2189,Z5360,Z2189,Z2189⟩,⟨(R u127 Z3063 127),Z6300,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z512,(R Z4092 u76 76),(R (R (R Z7520 u24 24) u88 88) u94 94),Z512⟩,⟨Z1392,(R (R Z4919 u76 76) u124 124),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5634 u112 112),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),(R Z6540 u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4268,(R Z7767 u98 98),(R u15 Z730 15)⟩,⟨(R Z1657 u88 88),(R Z5039 u76 76),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2670 u36 36),Z5842,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3455,(R Z6837 u94 94),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3508,(R Z6935 u94 94),(R u1 Z8 1)⟩,⟨(R u79 Z755 79),(R Z4362 u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z1797 100),Z5065,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2739 113),(R Z5868 u124 124),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3686,(R (R (R Z7206 u24 24) u82 82) u88 88),(R u100 Z183 100)⟩,⟨(R Z996 u24 24),Z4692,(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2112,Z5207,Z2112,Z2112⟩,⟨Z2912,Z6148,Z2912,Z2912⟩⟩,⟨⟨Z366,Z3877,Z7392,Z366⟩,⟨Z1235,Z4812,Z1235,Z1235⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z5408 u112 112),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u127 Z3166 127),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z586,Z4124,(R (R (R Z7548 u24 24) u88 88) u104 104),Z586⟩,⟨(R (R Z1445 u76 76) u124 124),(R Z4946 u76 76),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R u113 Z2532 113),(R Z5696 u124 124),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3273 63),Z6608,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3543,(R (R Z6994 u98 98) u104 104),(R u65 Z31 65)⟩,⟨(R (R Z810 u76 76) u112 112),Z4468,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1893 u38 38),Z5099,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2788,(R (R Z5976 u24 24) u88 88),Z2788,Z2788⟩⟩,⟨⟨(R u65 Z237 65),Z3741,(R (R (R Z7238 u82 82) u94 94) u98 98),(R u65 Z237 65)⟩,⟨Z1051,(R Z4730 u124 124),Z1051,Z1051⟩,⟨(R u44 Z2138 44),(R Z5288 u112 112),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2961,(R (R Z6195 u82 82) u98 98),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z408 1),Z4002,(R Z7440 u94 94),(R u1 Z408 1)⟩,⟨(R u90 Z1317 90),Z4882,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2345,(R Z5484 u112 112),Z2345,Z2345⟩,⟨Z3208,(R Z6412 u98 98),Z3208,Z3208⟩⟩,⟨⟨Z671,(R Z4182 u124 124),(R (R Z7633 u94 94) u98 98),Z671⟩,⟨Z1503,(R Z4983 u76 76),Z1503,Z1503⟩,⟨(R u49 Z2548 49),(R Z5736 u124 124),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3353,(R Z6738 u98 98),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3594,(R (R Z7089 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z925,Z4534,Z925,Z925⟩,⟨(R u102 Z1970 102),Z5145,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u63 Z2824 63),Z6044,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u102 Z283 102),Z3793,(R Z7290 u82 82),(R u102 Z283 102)⟩,⟨Z1082,(R Z4750 u76 76),Z1082,Z1082⟩,⟨Z2154,(R Z5310 u124 124),Z2154,Z2154⟩,⟨(R u90 Z3011 90),Z6244,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z472,(R Z4058 u76 76),(R (R Z7506 u24 24) u88 88),Z472⟩,⟨Z1363,(R Z4903 u124 124),Z1363,Z1363⟩,⟨Z2381,(R Z5508 u124 124),Z2381,Z2381⟩,⟨(R u63 Z3236 63),(R (R Z6495 u94 94) u98 98),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z708,(R Z4240 u112 112),(R (R Z7695 u94 94) u98 98),Z708⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5008 u76 76) u112 112),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2624 113),(R Z5824 u112 112),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3399,(R (R Z6794 u24 24) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3633,(R (R Z7177 u82 82) u94 94),(R u65 Z129 65)⟩,⟨Z966,Z4648,Z966,Z966⟩,⟨(R Z2028 u104 104),Z5186,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2871,(R Z6104 u82 82),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z315 15),Z3847,(R (R Z7319 u24 24) u88 88),(R u15 Z315 15)⟩,⟨(R (R Z1127 u82 82) u94 94),Z4779,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2230,(R Z5369 u112 112),Z2230,Z2230⟩,⟨(R u44 Z3087 44),(R Z6312 u98 98),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4096 u76 76),(R (R (R (R Z7524 u24 24) u88 88) u98 98) u104 104),(R u15 Z519 15)⟩,⟨Z1400,(R Z4924 u76 76),Z1400,Z1400⟩,⟨(R u44 Z2465 44),(R Z5647 u112 112),(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u127 Z3257 127),(R Z6548 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4286,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5043 u76 76) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2679 100),(R (R Z5848 u112 112) u124 124),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3462,(R Z6847 u98 98),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3517,(R (R (R Z6948 u24 24) u88 88) u94 94),(R u65 Z19 65)⟩,⟨(R u15 Z760 15),Z4426,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1808,(R Z5071 u124 124),Z1808,Z1808⟩,⟨Z2750,(R Z5872 u124 124),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z195 1),Z3697,(R (R (R Z7211 u24 24) u82 82) u88 88),(R u1 Z195 1)⟩,⟨Z1016,(R Z4704 u124 124),Z1016,Z1016⟩,⟨Z2119,(R Z5243 u112 112),Z2119,Z2119⟩,⟨(R u49 Z2927 49),Z6168,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z377 u24 24),Z3881,(R (R Z7398 u24 24) u88 88),(R Z377 u24 24)⟩,⟨(R Z1260 u26 26),Z4838,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2300,(R Z5414 u112 112),Z2300,Z2300⟩,⟨Z3183,(R (R Z6380 u24 24) u88 88),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z630 15),Z4142,(R (R Z7553 u24 24) u88 88),(R u15 Z630 15)⟩,⟨Z1465,(R (R Z4950 u76 76) u124 124),Z1465,Z1465⟩,⟨(R u113 Z2536 113),(R (R Z5703 u112 112) u124 124),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3299 127),Z6666,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3559,Z7026,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4486,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1900 102),(R Z5123 u112 112),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2793 102),Z5996,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z247,Z3759,(R (R Z7246 u82 82) u94 94),Z247⟩,⟨Z1058,(R Z4735 u76 76),Z1058,Z1058⟩,⟨Z2142,Z5293,Z2142,Z2142⟩,⟨Z2986,(R Z6204 u82 82),Z2986,Z2986⟩⟩,⟨⟨Z429,(R Z4036 u112 112),Z7484,Z429⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),Z4886,(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨Z2351,(R Z5490 u112 112),Z2351,Z2351⟩,⟨Z3215,Z6428,Z3215,Z3215⟩⟩,⟨⟨Z689,Z4190,(R (R Z7645 u98 98) u104 104),Z689⟩,⟨Z1510,(R Z4988 u76 76),Z1510,Z1510⟩,⟨(R u113 Z2568 113),Z5742,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3365,(R (R (R Z6750 u24 24) u82 82) u88 88),Z3365,Z3365⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3602,(R (R Z7094 u24 24) u88 88),(R u1 Z90 1)⟩,⟨Z943,(R Z4546 u124 124),Z943,Z943⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5168 u112 112),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z2840 127),Z6054,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z287,Z3799,(R Z7296 u94 94),Z287⟩,⟨Z1086,Z4757,Z1086,Z1086⟩,⟨Z2169,(R Z5325 u124 124),Z2169,Z2169⟩,⟨(R u63 Z3025 63),Z6260,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4070 u76 76),(R (R Z7511 u24 24) u88 88),(R Z485 u26 26)⟩,⟨Z1371,(R Z4909 u76 76),Z1371,Z1371⟩,⟨(R u102 Z2391 102),Z5601,(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 Z3242 63),(R Z6510 u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4246 u124 124),(R (R Z7741 u98 98) u104 104),(R Z718 u94 94)⟩,⟨(R Z1628 u24 24),(R Z5029 u76 76),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2635 113),(R (R Z5833 u112 112) u124 124),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3413,(R (R Z6802 u24 24) u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z147,Z3641,(R Z7186 u82 82),Z147⟩,⟨Z972,Z4662,Z972,Z972⟩,⟨Z2040,Z5191,Z2040,Z2040⟩,⟨(R Z2882 u24 24),(R (R Z6114 u24 24) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u79 Z331 79),Z3858,Z7339,(R u79 Z331 79)⟩,⟨Z1142,Z4783,Z1142,Z1142⟩,⟨(R Z2240 u108 108),(R Z5393 u112 112),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3127 63),Z6343,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4105 u76 76) u112 112),(R (R (R Z7529 u24 24) u88 88) u98 98),(R u79 Z551 79)⟩,⟨Z1404,(R Z4931 u76 76),Z1404,Z1404⟩,⟨(R u49 Z2511 49),(R Z5652 u124 124),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3261 127),(R Z6564 u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4298 u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5047 u76 76) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2692 100),(R Z5853 u112 112),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3467,Z6883,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3525,(R (R Z6956 u24 24) u88 88),(R u65 Z23 65)⟩,⟨(R u15 Z764 15),Z4450,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108),Z5083,(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1866 u98 98) 100) u104 104) u108 108)⟩,⟨Z2764,Z5959,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z213 1),Z3706,(R (R Z7220 u82 82) u104 104),(R u1 Z213 1)⟩,⟨(R Z1020 u82 82),(R Z4712 u112 112),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2128,(R Z5256 u124 124),Z2128,Z2128⟩,⟨(R u113 Z2943 113),(R (R (R Z6177 u24 24) u82 82) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z390,Z3907,(R (R Z7403 u24 24) u88 88),Z390⟩,⟨(R u90 Z1267 90),Z4851,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2319,(R Z5439 u112 112),Z2319,Z2319⟩,⟨Z3196,(R (R Z6391 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z647 79),Z4164,(R (R Z7562 u24 24) u88 88),(R u79 Z647 79)⟩,⟨Z1491,(R Z4959 u76 76),Z1491,Z1491⟩,⟨(R u113 Z2540 113),(R Z5707 u124 124),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3320,Z6672,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3577,(R Z7052 u82 82),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4500 u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1907 102),Z5131,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2797,Z6007,Z2797,Z2797⟩⟩,⟨⟨(R Z269 u38 38),Z3764,(R (R Z7256 u82 82) u98 98),(R Z269 u38 38)⟩,⟨Z1069,(R Z4740 u76 76),Z1069,Z1069⟩,⟨Z2146,(R Z5299 u112 112),Z2146,Z2146⟩,⟨(R Z2990 u26 26),(R Z6220 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z441 65),Z4046,(R (R (R Z7494 u24 24) u88 88) u104 104),(R u65 Z441 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),(R Z4892 u124 124),(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨Z2358,(R Z5497 u124 124),Z2358,Z2358⟩,⟨(R Z3225 u94 94),(R Z6454 u98 98),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z693,Z4206,(R Z7650 u98 98),Z693⟩,⟨Z1520,(R Z4995 u76 76),Z1520,Z1520⟩,⟨Z2594,(R Z5749 u112 112),Z2594,Z2594⟩,⟨Z3376,(R Z6760 u82 82),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3614,(R Z7131 u98 98),(R u1 Z104 1)⟩,⟨Z951,Z4628,Z951,Z951⟩,⟨Z2001,(R Z5174 u112 112),Z2001,Z2001⟩,⟨(R u127 Z2849 127),Z6078,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 Z291 102),Z3823,(R (R (R Z7309 u24 24) u88 88) u94 94),(R u102 Z291 102)⟩,⟨Z1096,Z4765,Z1096,Z1096⟩,⟨(R (R Z2184 u98 98) u108 108),(R Z5348 u112 112),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨(R u127 Z3056 127),Z6283,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z503,(R Z4077 u76 76),(R (R (R (R Z7515 u24 24) u88 88) u94 94) u104 104),Z503⟩,⟨Z1382,(R Z4915 u76 76),Z1382,Z1382⟩,⟨Z2401,Z5607,Z2401,Z2401⟩,⟨(R u127 Z3249 127),(R Z6527 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z722 u94 94),Z4252,(R Z7755 u98 98),(R Z722 u94 94)⟩,⟨(R (R Z1653 u88 88) u94 94),(R (R Z5034 u76 76) u124 124),(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨Z2652,Z5838,Z2652,Z2652⟩,⟨Z3434,(R Z6822 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3649,(R (R Z7192 u82 82) u98 98),(R Z165 u36 36)⟩,⟨Z979,Z4672,Z979,Z979⟩,⟨(R (R Z2053 u36 36) u38 38),Z5197,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2886,Z6120,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z341 79),Z3863,(R Z7345 u94 94),(R u79 Z341 79)⟩,⟨Z1167,Z4791,Z1167,Z1167⟩,⟨(R u44 Z2246 44),Z5397,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3151 127),(R (R Z6356 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4110 u76 76),(R (R Z7536 u24 24) u88 88),(R Z562 u76 76)⟩,⟨Z1414,(R (R Z4935 u76 76) u124 124),Z1414,Z1414⟩,⟨(R u49 Z2524 49),Z5660,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3265 63),Z6572,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4306 u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1736 u36 36),(R (R Z5051 u76 76) u112 112),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2706 49),(R Z5859 u112 112),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3493,(R (R (R Z6903 u24 24) u82 82) u88 88),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,Z6917,(R u1 Z4 1)⟩,⟨(R u79 Z752 79),Z4342,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1788 u36 36),(R (R Z5056 u76 76) u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2732 113),(R Z5865 u112 112),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3668,(R (R (R Z7203 u24 24) u82 82) u88 88),(R u100 Z177 100)⟩,⟨Z990,(R Z4686 u124 124),Z990,Z990⟩,⟨Z2108,(R Z5204 u112 112),Z2108,Z2108⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6132 u98 98),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z353,Z3874,(R Z7359 u98 98),Z353⟩,⟨(R Z1179 u88 88),Z4798,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u44 Z2255 44),(R Z5404 u112 112),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u127 Z3163 127),(R (R (R Z6363 u24 24) u88 88) u98 98),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4118 u76 76),(R (R Z7544 u24 24) u88 88),(R u44 Z580 44)⟩,⟨(R u90 Z1422 90),(R Z4941 u76 76),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2529 113),(R Z5689 u112 112),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3270 63),Z6591,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3538,Z6981,(R u65 Z28 65)⟩,⟨(R u79 Z786 79),(R Z4462 u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1871,Z5094,Z1871,Z1871⟩,⟨Z2781,Z5968,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z227 65),Z3737,(R Z7234 u82 82),(R u65 Z227 65)⟩,⟨Z1027,(R Z4722 u124 124),Z1027,Z1027⟩,⟨Z2135,(R Z5264 u112 112),Z2135,Z2135⟩,⟨(R u113 Z2955 113),(R Z6188 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3982,(R (R Z7409 u24 24) u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨Z1277,Z4858,Z1277,Z1277⟩,⟨Z2342,Z5461,Z2342,Z2342⟩,⟨Z3201,(R (R Z6400 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z659 79),(R Z4176 u112 112),(R (R Z7581 u94 94) u104 104),(R u79 Z659 79)⟩,⟨(R Z1497 u94 94),(R Z4965 u76 76),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2545 49),Z5732,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3328,(R Z6720 u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3589,(R (R (R Z7084 u24 24) u88 88) u94 94),(R u1 Z45 1)⟩,⟨(R Z889 u26 26),Z4522,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u102 Z1958 102),Z5140,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z2811 63),(R Z6035 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u102 Z277 102),Z3787,(R Z7287 u82 82),(R u102 Z277 102)⟩,⟨Z1075,(R (R Z4747 u76 76) u112 112),Z1075,Z1075⟩,⟨(R u44 Z2151 44),(R Z5307 u112 112),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3008,Z6236,Z3008,Z3008⟩⟩,⟨⟨(R u65 Z452 65),(R Z4055 u76 76),(R (R Z7503 u24 24) u88 88),(R u65 Z452 65)⟩,⟨Z1357,(R Z4900 u112 112),Z1357,Z1357⟩,⟨(R Z2369 u38 38),(R (R Z5504 u112 112) u124 124),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3232 63),Z6490,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z702,Z4232,Z7686,Z702⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5004 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2621 113),Z5820,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3394,Z6776,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3619,Z7169,(R u65 Z126 65)⟩,⟨Z962,Z4640,Z962,Z962⟩,⟨(R Z2024 u104 104),(R Z5183 u112 112),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2860,Z6096,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z308 15),Z3831,(R (R Z7316 u24 24) u88 88),(R u15 Z308 15)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),Z4772,(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨(R u44 Z2191 44),(R Z5361 u124 124),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3068 u124 124),Z6302,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4093 u76 76),(R (R (R Z7521 u24 24) u88 88) u94 94),(R u15 Z513 15)⟩,⟨Z1393,(R Z4920 u76 76),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5635,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),(R (R Z6544 u98 98) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4270,(R Z7768 u98 98),(R u15 Z732 15)⟩,⟨Z1659,(R (R Z5040 u76 76) u124 124),Z1659,Z1659⟩,⟨(R Z2671 u36 36),(R Z5843 u112 112),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3456,(R Z6842 u98 98),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3510,(R Z6936 u98 98),(R u1 Z9 1)⟩,⟨(R u79 Z757 79),(R Z4364 u124 124),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z1798 100),Z5066,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2743 113),(R (R Z5869 u112 112) u124 124),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3688,(R (R (R Z7207 u24 24) u82 82) u88 88),(R u100 Z186 100)⟩,⟨Z1004,(R Z4694 u112 112),Z1004,Z1004⟩,⟨Z2113,(R Z5218 u112 112),Z2113,Z2113⟩,⟨(R u49 Z2914 49),Z6159,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z368,Z3878,Z7393,Z368⟩,⟨Z1254,Z4827,Z1254,Z1254⟩,⟨(R u44 (R Z2264 u36 36) 44),Z5411,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3175,(R (R (R Z6375 u24 24) u88 88) u104 104),Z3175,Z3175⟩⟩,⟨⟨Z618,Z4126,(R (R (R Z7549 u24 24) u88 88) u104 104),Z618⟩,⟨Z1447,(R Z4947 u76 76),Z1447,Z1447⟩,⟨(R u113 Z2533 113),(R Z5698 u112 112),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3274 63),Z6623,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3553,(R Z6995 u98 98),(R u65 Z32 65)⟩,⟨Z811,Z4470,Z811,Z811⟩,⟨(R Z1894 u38 38),(R Z5100 u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2789 102),Z5980,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u65 Z238 65),Z3746,(R (R (R Z7241 u82 82) u94 94) u104 104),(R u65 Z238 65)⟩,⟨Z1052,(R Z4732 u124 124),Z1052,Z1052⟩,⟨(R u44 Z2139 44),Z5289,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2965,(R (R Z6196 u82 82) u98 98),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z414 1),Z4006,(R Z7442 u94 94),(R u1 Z414 1)⟩,⟨(R u90 Z1318 90),Z4883,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2347,Z5485,Z2347,Z2347⟩,⟨Z3209,Z6416,Z3209,Z3209⟩⟩,⟨⟨Z676,(R Z4184 u124 124),(R Z7637 u94 94),Z676⟩,⟨Z1504,(R Z4984 u76 76),Z1504,Z1504⟩,⟨(R u49 Z2549 49),Z5737,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3355,Z6746,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3595,(R (R Z7091 u24 24) u88 88),(R (R Z87 u82 82) u98 98)⟩,⟨Z934,(R Z4538 u112 112),Z934,Z934⟩,⟨(R (R u102 (R Z1971 u98 98) 102) u104 104),(R Z5146 u124 124),(R (R u102 (R Z1971 u98 98) 102) u104 104),(R (R u102 (R Z1971 u98 98) 102) u104 104)⟩,⟨(R u63 Z2826 63),(R (R Z6046 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z284,Z3794,(R Z7291 u82 82),Z284⟩,⟨Z1083,Z4751,Z1083,Z1083⟩,⟨Z2155,(R Z5312 u124 124),Z2155,Z2155⟩,⟨(R Z3012 u124 124),Z6248,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4059 u76 76),(R (R Z7508 u24 24) u88 88),(R Z482 u26 26)⟩,⟨Z1364,(R Z4904 u76 76),Z1364,Z1364⟩,⟨(R u102 Z2382 102),Z5587,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3238 63),(R (R Z6496 u94 94) u98 98),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z710,Z4242,(R (R Z7696 u94 94) u98 98),Z710⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5009 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2632 113),(R Z5826 u124 124),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3405,(R (R (R Z6795 u24 24) u88 88) u94 94),Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3635,(R (R Z7178 u82 82) u98 98),(R u65 Z130 65)⟩,⟨Z967,Z4650,Z967,Z967⟩,⟨Z2029,(R Z5187 u112 112),Z2029,Z2029⟩,⟨Z2873,Z6107,Z2873,Z2873⟩⟩,⟨⟨(R u15 Z318 15),Z3848,(R Z7332 u94 94),(R u15 Z318 15)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R Z4780 u112 112),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨(R Z2236 u108 108),Z5370,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u44 Z3091 44),Z6319,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4098 u76 76),(R (R (R Z7525 u24 24) u88 88) u98 98),(R u15 Z524 15)⟩,⟨Z1401,(R Z4925 u76 76),Z1401,Z1401⟩,⟨Z2478,(R (R Z5648 u112 112) u124 124),Z2478,Z2478⟩,⟨(R u127 Z3258 127),(R Z6555 u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4290,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5044 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2683 100),(R Z5849 u112 112),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3463,Z6870,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3521,(R (R (R Z6949 u24 24) u88 88) u98 98),(R u65 Z20 65)⟩,⟨(R u15 Z761 15),Z4428,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1817,Z5072,Z1817,Z1817⟩,⟨Z2753,Z5918,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z200 1),Z3701,(R (R (R Z7212 u24 24) u82 82) u88 88),(R u1 Z200 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4706,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2121,(R Z5245 u124 124),Z2121,Z2121⟩,⟨(R u49 Z2930 49),(R Z6172 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z378 u24 24),Z3882,(R (R Z7399 u24 24) u88 88),(R Z378 u24 24)⟩,⟨(R u90 Z1262 90),(R Z4845 u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2303,(R Z5415 u124 124),Z2303,Z2303⟩,⟨Z3186,(R (R Z6387 u24 24) u88 88),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z634 15),Z4146,(R (R Z7555 u24 24) u88 88),(R u15 Z634 15)⟩,⟨Z1470,(R Z4951 u76 76),Z1470,Z1470⟩,⟨(R u113 Z2537 113),(R Z5704 u112 112),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R (R Z3316 u112 112) u124 124),Z6667,(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3560,(R (R (R Z7039 u24 24) u82 82) u88 88),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4494,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1901 102),(R Z5125 u124 124),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2794,Z5998,Z2794,Z2794⟩⟩,⟨⟨Z249,Z3761,(R (R Z7247 u82 82) u94 94),Z249⟩,⟨Z1059,(R Z4736 u76 76),Z1059,Z1059⟩,⟨Z2143,(R Z5294 u112 112),Z2143,Z2143⟩,⟨(R Z2987 u26 26),(R (R Z6208 u82 82) u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z434 65),Z4038,(R (R Z7489 u24 24) u88 88),(R u65 Z434 65)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),(R Z4887 u124 124),(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨Z2352,(R Z5492 u124 124),Z2352,Z2352⟩,⟨Z3217,Z6444,Z3217,Z3217⟩⟩,⟨⟨Z690,Z4192,(R Z7646 u98 98),Z690⟩,⟨Z1514,(R (R Z4989 u76 76) u124 124),Z1514,Z1514⟩,⟨(R u113 Z2569 113),(R Z5745 u124 124),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3370,(R (R Z6753 u82 82) u94 94),Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3603,(R Z7108 u98 98),(R u1 Z91 1)⟩,⟨Z948,(R Z4548 u124 124),Z948,Z948⟩,⟨(R (R u102 (R Z1976 u98 98) 102) u104 104),Z5169,(R (R u102 (R Z1976 u98 98) 102) u104 104),(R (R u102 (R Z1976 u98 98) 102) u104 104)⟩,⟨(R u127 Z2841 127),(R Z6062 u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 Z288 102),Z3810,Z7305,(R u102 Z288 102)⟩,⟨Z1093,Z4760,Z1093,Z1093⟩,⟨Z2172,Z5326,Z2172,Z2172⟩,⟨(R u63 Z3031 63),Z6264,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4072 u76 76),(R (R (R (R Z7512 u24 24) u88 88) u94 94) u98 98),(R u90 Z491 90)⟩,⟨Z1375,(R Z4910 u76 76),Z1375,Z1375⟩,⟨(R u102 Z2392 102),(R Z5604 u112 112),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 Z3244 63),(R Z6512 u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z719,(R Z4247 u124 124),(R (R Z7748 u98 98) u104 104),Z719⟩,⟨Z1629,(R Z5030 u76 76),Z1629,Z1629⟩,⟨(R u113 Z2636 113),(R Z5834 u112 112),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3417,(R (R Z6803 u24 24) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z158,Z3642,(R Z7187 u82 82),Z158⟩,⟨Z973,Z4664,Z973,Z973⟩,⟨Z2050,(R Z5192 u124 124),Z2050,Z2050⟩,⟨(R Z2883 u24 24),(R (R Z6115 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z334 79),Z3859,Z7341,(R u79 Z334 79)⟩,⟨(R Z1151 u24 24),Z4784,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2241,Z5394,Z2241,Z2241⟩,⟨(R u63 Z3128 63),Z6344,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4106 u76 76) u112 112),(R (R (R Z7530 u24 24) u88 88) u98 98),(R u79 Z555 79)⟩,⟨Z1411,(R Z4932 u76 76),Z1411,Z1411⟩,⟨(R u49 Z2514 49),Z5655,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3262 127),(R Z6566 u98 98),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4300 u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5048 u76 76),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2695 u124 124),(R Z5855 u124 124),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3488,(R Z6884 u82 82),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3527,(R (R Z6957 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R u15 Z765 15),(R Z4454 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R u100 (R Z1867 u98 98) 100) u104 104),(R Z5084 u112 112),(R (R u100 (R Z1867 u98 98) 100) u104 104),(R (R u100 (R Z1867 u98 98) 100) u104 104)⟩,⟨Z2766,Z5960,Z2766,Z2766⟩⟩,⟨⟨Z218,Z3726,(R (R Z7227 u82 82) u94 94),Z218⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z4714 u112 112) u124 124),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2130,Z5260,Z2130,Z2130⟩,⟨(R u113 Z2946 113),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z400 u88 88),Z3911,(R (R (R Z7404 u24 24) u88 88) u104 104),(R Z400 u88 88)⟩,⟨(R u90 Z1268 90),Z4852,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2326,(R Z5441 u124 124),Z2326,Z2326⟩,⟨Z3197,(R (R Z6392 u24 24) u88 88),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z648 79),Z4166,(R (R Z7563 u24 24) u88 88),(R u79 Z648 79)⟩,⟨Z1493,(R Z4960 u76 76),Z1493,Z1493⟩,⟨Z2541,Z5725,Z2541,Z2541⟩,⟨Z3324,Z6713,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3578,(R (R Z7054 u24 24) u88 88),(R u1 Z41 1)⟩,⟨(R Z885 u26 26),Z4502,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1911,(R Z5134 u112 112),Z1911,Z1911⟩,⟨(R u102 Z2798 102),Z6008,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R Z270 u38 38),Z3765,(R (R Z7265 u82 82) u104 104),(R Z270 u38 38)⟩,⟨Z1070,(R Z4743 u76 76),Z1070,Z1070⟩,⟨(R u44 Z2147 44),(R Z5301 u124 124),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z2991 u26 26),(R Z6223 u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4050 u76 76),(R (R Z7498 u24 24) u88 88),(R u65 Z446 65)⟩,⟨Z1341,(R Z4894 u112 112),Z1341,Z1341⟩,⟨Z2360,(R Z5499 u112 112),Z2360,Z2360⟩,⟨(R Z3226 u94 94),(R Z6456 u98 98),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z694,Z4208,(R Z7651 u98 98),Z694⟩,⟨(R Z1521 u26 26),(R Z4996 u76 76),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u49 Z2597 49),(R Z5750 u124 124),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3378,(R Z6762 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,(R Z7133 u98 98),(R u65 Z115 65)⟩,⟨Z952,Z4630,Z952,Z952⟩,⟨Z2002,Z5175,Z2002,Z2002⟩,⟨(R u127 Z2850 127),Z6079,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 Z292 102),Z3826,(R (R (R Z7310 u24 24) u88 88) u98 98),(R u102 Z292 102)⟩,⟨(R Z1100 u24 24),Z4767,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R (R Z2186 u98 98) u108 108),(R Z5350 u124 124),(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u127 Z3057 127),Z6284,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4078 u76 76),(R (R (R Z7516 u24 24) u88 88) u94 94),(R u90 Z504 90)⟩,⟨Z1388,(R Z4916 u76 76),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5625,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3250 127),(R Z6532 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z723 u94 94),Z4262,(R Z7758 u98 98),(R Z723 u94 94)⟩,⟨(R (R Z1654 u88 88) u94 94),(R Z5036 u76 76),(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨Z2658,(R Z5839 u112 112),Z2658,Z2658⟩,⟨Z3437,(R (R Z6829 u94 94) u98 98),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3651,(R (R Z7195 u82 82) u104 104),(R Z166 u36 36)⟩,⟨Z980,(R Z4678 u112 112),Z980,Z980⟩,⟨(R (R Z2056 u36 36) u38 38),Z5200,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2896,Z6123,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z343 79),Z3864,(R (R Z7346 u94 94) u104 104),(R u79 Z343 79)⟩,⟨Z1168,Z4792,Z1168,Z1168⟩,⟨(R u44 Z2248 44),(R Z5399 u112 112),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3152 127),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z567,(R Z4112 u76 76),(R (R Z7537 u24 24) u88 88),Z567⟩,⟨(R Z1416 u26 26),(R Z4936 u76 76),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u113 Z2525 113),(R Z5661 u124 124),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),Z6579,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4308 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1737 u38 38),(R (R (R Z5052 u76 76) u112 112) u124 124),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2707 49),(R Z5860 u124 124),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3495,(R Z6905 u82 82),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,(R (R Z6918 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z753 79),(R Z4354 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1789 u36 36),Z5057,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2733 113),(R Z5866 u124 124),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z179,Z3680,(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),Z179⟩,⟨(R Z992 u24 24),(R Z4688 u124 124),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2109,Z5205,Z2109,Z2109⟩,⟨(R (R Z2910 u88 88) u104 104),Z6135,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z354,Z3875,(R Z7360 u98 98),Z354⟩,⟨(R Z1180 u88 88),(R Z4809 u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2258 44),Z5405,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R u127 Z3164 127),(R (R (R Z6364 u24 24) u88 88) u98 98),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4120 u76 76),(R (R Z7545 u24 24) u88 88),(R u44 Z581 44)⟩,⟨Z1425,(R Z4944 u76 76),Z1425,Z1425⟩,⟨(R u113 Z2530 113),Z5692,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3271 63),Z6595,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3540,(R Z6988 u94 94),(R u65 Z29 65)⟩,⟨(R u79 Z787 79),(R Z4464 u124 124),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1886,Z5095,Z1886,Z1886⟩,⟨(R u102 Z2782 102),Z5970,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u65 Z232 65),Z3738,(R Z7236 u82 82),(R u65 Z232 65)⟩,⟨Z1046,(R Z4724 u124 124),Z1046,Z1046⟩,⟨Z2136,(R Z5266 u124 124),Z2136,Z2136⟩,⟨(R u113 Z2956 113),(R (R Z6191 u82 82) u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3986,(R (R Z7410 u24 24) u88 88),(R (R Z405 u88 88) u104 104)⟩,⟨Z1280,Z4876,Z1280,Z1280⟩,⟨Z2343,(R Z5462 u124 124),Z2343,Z2343⟩,⟨Z3202,Z6402,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z660 79),Z4178,(R Z7584 u94 94),(R u79 Z660 79)⟩,⟨Z1499,(R Z4979 u76 76),Z1499,Z1499⟩,⟨(R u49 Z2546 49),(R Z5734 u112 112),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3351,(R Z6731 u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3591,(R (R (R Z7085 u24 24) u88 88) u98 98),(R u65 Z62 65)⟩,⟨Z917,Z4526,Z917,Z917⟩,⟨(R u102 Z1959 102),Z5141,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2814 63),(R Z6036 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z281,Z3791,(R Z7288 u82 82),Z281⟩,⟨Z1076,(R Z4748 u76 76),Z1076,Z1076⟩,⟨(R u44 Z2152 44),(R (R Z5308 u112 112) u124 124),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u90 Z3009 90),(R (R Z6238 u24 24) u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z455,(R Z4056 u76 76),(R (R Z7504 u24 24) u88 88),Z455⟩,⟨Z1361,(R Z4901 u124 124),Z1361,Z1361⟩,⟨(R u102 Z2379 102),(R Z5505 u112 112),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u63 Z3234 63),Z6492,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z704,Z4234,(R (R (R Z7690 u94 94) u98 98) u104 104),Z704⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5005 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2622 113),(R Z5821 u124 124),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3395,(R (R Z6779 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3620,(R Z7173 u82 82),(R u65 Z127 65)⟩,⟨Z964,(R Z4644 u124 124),Z964,Z964⟩,⟨(R Z2025 u104 104),Z5184,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2862,Z6098,Z2862,Z2862⟩⟩,⟨⟨(R u15 Z309 15),Z3832,(R (R Z7317 u24 24) u88 88),(R u15 Z309 15)⟩,⟨(R (R Z1125 u82 82) u88 88),Z4773,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u44 Z2193 44),Z5365,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u44 Z3085 44),(R Z6307 u94 94),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4094 u76 76),(R (R (R Z7522 u24 24) u88 88) u98 98),(R u15 Z517 15)⟩,⟨Z1394,(R Z4921 u76 76),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5636 u124 124),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),(R Z6546 u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4282,Z7839,(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5041 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2672 u36 36),Z5846,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3458,(R Z6844 u98 98),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3512,Z6944,(R u1 Z12 1)⟩,⟨Z758,Z4422,Z758,Z758⟩,⟨(R u100 Z1799 100),Z5068,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2744 113),(R Z5870 u112 112),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3690,(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R Z188 u76 76)⟩,⟨Z1005,(R Z4696 u112 112),Z1005,Z1005⟩,⟨Z2115,(R Z5220 u124 124),Z2115,Z2115⟩,⟨(R u49 Z2920 49),Z6163,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z374 u24 24),Z3879,Z7395,(R Z374 u24 24)⟩,⟨(R Z1257 u26 26),(R Z4834 u112 112),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u44 (R Z2268 u36 36) 44),(R Z5412 u112 112),(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,⟨Z3177,(R (R (R Z6376 u24 24) u88 88) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z621 15),Z4138,(R (R (R Z7550 u24 24) u88 88) u104 104),(R u15 Z621 15)⟩,⟨Z1452,(R (R Z4948 u76 76) u112 112),Z1452,Z1452⟩,⟨(R u113 Z2534 113),(R Z5700 u124 124),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3292 127),Z6628,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3555,(R Z6999 u98 98),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4482,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1896 u38 38),Z5116,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2790,(R Z5992 u98 98),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z239 65),Z3756,(R (R Z7244 u82 82) u94 94),(R u65 Z239 65)⟩,⟨Z1053,(R Z4733 u76 76),Z1053,Z1053⟩,⟨(R u44 Z2140 44),(R Z5290 u124 124),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z2976,(R Z6200 u82 82),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z415 1),Z4018,(R (R Z7446 u98 98) u104 104),(R u1 Z415 1)⟩,⟨(R u90 Z1324 90),Z4884,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2348,(R Z5486 u124 124),Z2348,Z2348⟩,⟨Z3211,Z6420,Z3211,Z3211⟩⟩,⟨⟨Z682,Z4186,(R Z7639 u94 94),Z682⟩,⟨Z1508,(R Z4985 u76 76),Z1508,Z1508⟩,⟨(R u49 Z2550 49),(R Z5739 u112 112),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3357,Z6747,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3596,(R (R Z7092 u24 24) u88 88),Z88⟩,⟨Z935,(R Z4540 u112 112),Z935,Z935⟩,⟨(R (R u102 (R Z1972 u98 98) 102) u104 104),Z5147,(R (R u102 (R Z1972 u98 98) 102) u104 104),(R (R u102 (R Z1972 u98 98) 102) u104 104)⟩,⟨(R u127 Z2834 127),(R (R Z6048 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z285,Z3795,(R Z7292 u82 82),Z285⟩,⟨Z1084,Z4752,Z1084,Z1084⟩,⟨Z2156,Z5316,Z2156,Z2156⟩,⟨Z3018,(R Z6252 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R Z483 u26 26),(R Z4060 u76 76),(R (R Z7509 u24 24) u88 88),(R Z483 u26 26)⟩,⟨Z1366,(R Z4905 u76 76),Z1366,Z1366⟩,⟨(R u102 Z2383 102),(R Z5596 u124 124),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3239 63),(R Z6500 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z712,Z4244,(R (R Z7705 u94 94) u104 104),Z712⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5010 u76 76) u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2633 113),(R Z5828 u112 112),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3408,(R (R (R Z6796 u24 24) u88 88) u98 98),Z3408,Z3408⟩⟩⟩,⟨⟨⟨Z139,Z3637,(R (R Z7181 u82 82) u104 104),Z139⟩,⟨Z969,(R Z4658 u112 112),Z969,Z969⟩,⟨Z2038,(R (R Z5188 u112 112) u124 124),Z2038,Z2038⟩,⟨Z2880,Z6108,Z2880,Z2880⟩⟩,⟨⟨(R u15 Z320 15),Z3849,(R Z7333 u98 98),(R u15 Z320 15)⟩,⟨Z1129,Z4781,Z1129,Z1129⟩,⟨(R Z2237 u108 108),(R Z5371 u124 124),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3093,Z6326,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z531 15),(R Z4100 u76 76),(R (R (R Z7527 u24 24) u88 88) u98 98),(R u15 Z531 15)⟩,⟨Z1402,(R Z4926 u76 76),Z1402,Z1402⟩,⟨(R u49 Z2509 49),(R Z5649 u112 112),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3259 127),(R Z6562 u98 98),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4294,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5045 u76 76) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2685 100),(R Z5850 u124 124),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3464,Z6873,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3522,(R (R (R Z6952 u24 24) u88 88) u104 104),(R u65 Z21 65)⟩,⟨(R u15 Z762 15),Z4438,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1854 100),Z5080,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2755,Z5939,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z201 1),Z3703,(R (R (R Z7213 u24 24) u82 82) u88 88),(R u1 Z201 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4708,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2122,Z5246,Z2122,Z2122⟩,⟨(R u49 Z2932 49),(R Z6175 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z379 u24 24),Z3885,(R (R (R Z7400 u24 24) u88 88) u94 94),(R Z379 u24 24)⟩,⟨(R u90 Z1264 90),(R Z4847 u124 124),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2304,(R Z5417 u124 124),Z2304,Z2304⟩,⟨Z3194,(R (R Z6388 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z645 79),Z4158,(R (R Z7556 u24 24) u88 88),(R u79 Z645 79)⟩,⟨Z1471,(R Z4953 u76 76),Z1471,Z1471⟩,⟨(R u113 Z2538 113),(R Z5705 u124 124),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3317,Z6668,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,(R (R Z7043 u82 82) u98 98),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4496,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1905 102),Z5127,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2795 102),Z5999,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨Z258,Z3762,(R (R Z7254 u82 82) u98 98),Z258⟩,⟨Z1063,(R Z4738 u76 76),Z1063,Z1063⟩,⟨Z2144,(R Z5296 u124 124),Z2144,Z2144⟩,⟨(R Z2988 u26 26),(R Z6212 u82 82),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4042 u124 124),(R (R (R Z7490 u24 24) u88 88) u94 94),(R u65 Z437 65)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z4888,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2354,Z5493,Z2354,Z2354⟩,⟨Z3220,Z6448,Z3220,Z3220⟩⟩,⟨⟨Z691,Z4202,(R Z7648 u98 98),Z691⟩,⟨Z1515,(R Z4990 u76 76),Z1515,Z1515⟩,⟨(R u113 Z2572 113),(R Z5747 u112 112),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3372,(R (R Z6754 u82 82) u98 98),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3604,(R (R Z7118 u94 94) u98 98),(R u1 Z92 1)⟩,⟨Z949,Z4550,Z949,Z949⟩,⟨Z1977,Z5172,Z1977,Z1977⟩,⟨(R u127 Z2846 127),(R Z6063 u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u102 Z289 102),Z3813,(R (R Z7307 u24 24) u88 88),(R u102 Z289 102)⟩,⟨Z1094,Z4761,Z1094,Z1094⟩,⟨Z2181,Z5341,Z2181,Z2181⟩,⟨(R u63 Z3036 63),Z6272,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4074 u76 76),(R (R (R Z7513 u24 24) u88 88) u94 94),(R u90 Z495 90)⟩,⟨Z1376,(R Z4913 u76 76),Z1376,Z1376⟩,⟨(R u102 Z2394 102),Z5605,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3247 63),(R Z6519 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4248 u124 124),(R (R Z7750 u98 98) u104 104),(R Z720 u94 94)⟩,⟨(R Z1630 u24 24),(R (R Z5032 u76 76) u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2645,(R Z5835 u124 124),Z2645,Z2645⟩,⟨Z3418,(R (R Z6804 u24 24) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3644,(R (R (R Z7188 u24 24) u82 82) u88 88),(R Z163 u36 36)⟩,⟨Z974,(R Z4666 u124 124),Z974,Z974⟩,⟨(R (R Z2051 u36 36) u38 38),Z5193,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z2884 u24 24),(R (R Z6116 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u79 Z335 79),Z3860,Z7342,(R u79 Z335 79)⟩,⟨(R Z1153 u24 24),Z4787,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u44 Z2243 44),(R Z5395 u124 124),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3137 63),(R (R Z6352 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4107 u76 76) u112 112),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u79 Z556 79)⟩,⟨Z1412,(R (R Z4933 u76 76) u112 112),Z1412,Z1412⟩,⟨(R u49 Z2515 49),Z5656,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3263 127),(R Z6568 u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4302,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5049 u76 76) u124 124),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2700,(R Z5857 u112 112),Z2700,Z2700⟩,⟨Z3489,(R (R Z6887 u24 24) u88 88),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3528,(R (R Z6958 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u15 Z766 15),(R Z4456 u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R u100 (R Z1868 u98 98) 100) u108 108),Z5085,(R (R u100 (R Z1868 u98 98) 100) u108 108),(R (R u100 (R Z1868 u98 98) 100) u108 108)⟩,⟨Z2768,(R Z5962 u82 82),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z221 65),Z3729,(R (R Z7228 u82 82) u98 98),(R u65 Z221 65)⟩,⟨Z1023,(R (R Z4716 u112 112) u124 124),Z1023,Z1023⟩,⟨Z2131,Z5261,Z2131,Z2131⟩,⟨(R u113 Z2947 113),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z401 u104 104),(R Z3974 u76 76),(R (R Z7405 u24 24) u88 88),(R Z401 u104 104)⟩,⟨(R u90 Z1271 90),(R Z4855 u112 112),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2328,(R Z5450 u112 112),Z2328,Z2328⟩,⟨Z3198,(R (R Z6395 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z656 79),Z4170,(R (R Z7564 u24 24) u88 88),(R u79 Z656 79)⟩,⟨(R Z1494 u94 94),(R (R Z4962 u76 76) u112 112),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2542 49),(R Z5728 u112 112),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,(R Z6714 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3579,(R Z7058 u98 98),(R u1 Z42 1)⟩,⟨(R Z886 u26 26),(R Z4506 u124 124),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨Z1912,Z5135,Z1912,Z1912⟩,⟨(R u102 Z2799 102),Z6022,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R Z272 u38 38),Z3769,(R (R Z7272 u82 82) u104 104),(R Z272 u38 38)⟩,⟨Z1071,(R Z4744 u76 76),Z1071,Z1071⟩,⟨(R u44 Z2148 44),(R Z5303 u112 112),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z2997,(R Z6227 u82 82),Z2997,Z2997⟩⟩,⟨⟨(R u65 Z447 65),(R Z4052 u76 76),(R (R Z7499 u24 24) u88 88),(R u65 Z447 65)⟩,⟨Z1343,(R Z4896 u124 124),Z1343,Z1343⟩,⟨Z2361,Z5500,Z2361,Z2361⟩,⟨(R Z3227 u94 94),Z6460,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z695,Z4210,Z7677,Z695⟩,⟨(R Z1525 u26 26),(R (R Z4998 u76 76) u112 112),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2598 49),Z5751,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3380,Z6764,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,(R Z7136 u98 98),(R u65 Z116 65)⟩,⟨Z953,(R Z4634 u112 112),Z953,Z953⟩,⟨Z2015,(R Z5176 u124 124),Z2015,Z2015⟩,⟨(R u127 Z2852 127),Z6080,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u102 Z293 102),Z3827,(R (R Z7311 u24 24) u88 88),(R u102 Z293 102)⟩,⟨(R Z1102 u24 24),Z4768,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R Z2187 u98 98),Z5355,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u127 Z3061 127),Z6292,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4079 u76 76),(R (R (R Z7518 u24 24) u88 88) u94 94),(R u90 Z505 90)⟩,⟨Z1389,(R (R Z4917 u76 76) u112 112),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5628 u112 112),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3251 127),(R Z6536 u98 98),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4264,(R Z7765 u98 98),(R u15 Z726 15)⟩,⟨(R Z1655 u94 94),(R Z5037 u76 76),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2665,Z5840,Z2665,Z2665⟩,⟨Z3451,(R Z6835 u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3661,(R Z7198 u82 82),(R Z167 u36 36)⟩,⟨Z984,(R Z4680 u112 112),Z984,Z984⟩,⟨Z2083,Z5201,Z2083,Z2083⟩,⟨(R Z2906 u104 104),(R Z6127 u94 94),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z344 79),Z3866,(R Z7349 u94 94),(R u79 Z344 79)⟩,⟨Z1171,(R Z4795 u112 112),Z1171,Z1171⟩,⟨(R u44 Z2249 44),Z5400,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3153 127),(R (R (R Z6359 u24 24) u88 88) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4113 u76 76) u124 124),(R (R Z7538 u24 24) u88 88),(R u44 Z569 44)⟩,⟨(R Z1418 u26 26),(R Z4937 u76 76),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2526 113),Z5662,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3267 63),Z6580,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4310,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1765,(R (R Z5053 u76 76) u112 112),Z1765,Z1765⟩,⟨(R u49 Z2719 49),(R Z5862 u124 124),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3496,(R (R Z6906 u82 82) u94 94),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3506,(R (R Z6932 u24 24) u88 88),(R u1 Z6 1)⟩,⟨(R u79 Z754 79),(R Z4356 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1796 100),Z5062,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2738 113),Z5867,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3684,(R (R (R (R Z7205 u24 24) u82 82) u88 88) u98 98),(R u100 Z180 100)⟩,⟨(R Z995 u24 24),Z4690,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2110,(R Z5206 u124 124),Z2110,Z2110⟩,⟨(R (R Z2911 u88 88) u104 104),Z6136,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z357,Z3876,Z7375,Z357⟩,⟨Z1181,(R Z4811 u124 124),Z1181,Z1181⟩,⟨(R u44 Z2261 44),(R Z5406 u124 124),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u127 Z3165 127),(R (R Z6368 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4122,(R (R (R Z7546 u24 24) u88 88) u104 104),(R u44 Z585 44)⟩,⟨(R u90 Z1431 90),(R Z4945 u76 76),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u113 Z2531 113),(R Z5694 u112 112),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3272 63),Z6600,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3542,(R Z6990 u94 94),(R u65 Z30 65)⟩,⟨(R u79 Z792 79),Z4466,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1892 u38 38),(R Z5098 u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u102 Z2787 102),(R (R Z5974 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3739,(R Z7237 u82 82),(R u65 Z233 65)⟩,⟨Z1048,Z4726,Z1048,Z1048⟩,⟨(R u44 Z2137 44),Z5267,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u113 Z2958 113),(R (R Z6192 u82 82) u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z406,Z3998,(R (R Z7437 u94 94) u104 104),Z406⟩,⟨Z1287,(R Z4881 u124 124),Z1287,Z1287⟩,⟨Z2344,Z5481,Z2344,Z2344⟩,⟨Z3203,(R Z6408 u94 94),Z3203,Z3203⟩⟩,⟨⟨Z669,Z4180,(R (R Z7590 u98 98) u104 104),Z669⟩,⟨Z1502,(R Z4980 u76 76),Z1502,Z1502⟩,⟨(R u49 Z2547 49),Z5735,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3352,(R (R Z6734 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3593,(R (R (R Z7088 u24 24) u88 88) u104 104),(R u65 Z63 65)⟩,⟨Z922,Z4528,Z922,Z922⟩,⟨(R u102 Z1960 102),(R Z5144 u112 112),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z2815 63),Z6042,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 Z282 102),Z3792,(R Z7289 u82 82),(R u102 Z282 102)⟩,⟨Z1081,(R (R Z4749 u76 76) u124 124),Z1081,Z1081⟩,⟨Z2153,(R Z5309 u112 112),Z2153,Z2153⟩,⟨(R u90 Z3010 90),(R (R Z6240 u24 24) u88 88),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z459,(R Z4057 u76 76),(R (R (R Z7505 u24 24) u88 88) u104 104),Z459⟩,⟨Z1362,Z4902,Z1362,Z1362⟩,⟨Z2380,(R Z5506 u124 124),Z2380,Z2380⟩,⟨(R u63 Z3235 63),(R (R Z6494 u94 94) u98 98),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z706,(R Z4238 u112 112),(R (R Z7693 u94 94) u98 98),Z706⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5006 u76 76),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2623 113),Z5822,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3397,(R (R Z6793 u24 24) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3632,(R (R (R Z7174 u24 24) u82 82) u88 88),(R u65 Z128 65)⟩,⟨Z965,Z4646,Z965,Z965⟩,⟨(R Z2027 u104 104),(R Z5185 u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2870,(R Z6103 u82 82),Z2870,Z2870⟩⟩,⟨⟨(R u15 Z314 15),Z3842,(R (R Z7318 u24 24) u88 88),(R u15 Z314 15)⟩,⟨(R (R Z1126 u88 88) u94 94),Z4776,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2229,Z5366,Z2229,Z2229⟩,⟨Z3086,(R Z6310 u98 98),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z518 15),(R Z4095 u76 76),(R (R (R Z7523 u24 24) u88 88) u98 98),(R u15 Z518 15)⟩,⟨Z1399,(R Z4922 u76 76),Z1399,Z1399⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5643 u112 112),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),(R Z6547 u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4284,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5042 u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2673 u36 36),(R Z5847 u112 112),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3460,(R Z6846 u98 98),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3514,(R (R Z6947 u24 24) u88 88),(R u1 Z18 1)⟩,⟨(R u15 Z759 15),Z4424,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1800 100),(R Z5069 u112 112),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2745 113),(R (R Z5871 u112 112) u124 124),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z194,Z3691,(R (R (R Z7209 u24 24) u82 82) u88 88),Z194⟩,⟨Z1006,Z4698,Z1006,Z1006⟩,⟨Z2116,Z5236,Z2116,Z2116⟩,⟨(R u49 Z2921 49),Z6164,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z376 u24 24),Z3880,Z7396,(R Z376 u24 24)⟩,⟨(R Z1259 u26 26),(R Z4836 u124 124),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2295,(R (R Z5413 u112 112) u124 124),Z2295,Z2295⟩,⟨Z3182,(R (R Z6378 u24 24) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z622 15),Z4140,(R (R (R Z7551 u24 24) u88 88) u104 104),(R u15 Z622 15)⟩,⟨Z1464,(R Z4949 u76 76),Z1464,Z1464⟩,⟨(R u113 Z2535 113),Z5701,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3294 127),Z6658,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z35,Z3557,(R Z7000 u98 98),Z35⟩,⟨(R u49 (R u1 Z827 1) 49),Z4484,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1899 102),Z5120,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2791 102),Z5994,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z244,Z3758,(R (R Z7245 u82 82) u94 94),Z244⟩,⟨Z1057,(R Z4734 u76 76),Z1057,Z1057⟩,⟨Z2141,Z5291,Z2141,Z2141⟩,⟨Z2977,(R Z6203 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z426 1),(R Z4034 u112 112),(R Z7451 u98 98),(R u1 Z426 1)⟩,⟨(R u90 Z1330 90),(R Z4885 u112 112),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2349,Z5487,Z2349,Z2349⟩,⟨Z3214,(R Z6424 u104 104),Z3214,Z3214⟩⟩,⟨⟨Z688,Z4188,(R Z7640 u94 94),Z688⟩,⟨Z1509,(R (R Z4987 u76 76) u112 112),Z1509,Z1509⟩,⟨(R u49 Z2551 49),(R Z5741 u124 124),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3359,(R Z6748 u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3598,(R (R Z7093 u24 24) u88 88),(R u1 Z89 1)⟩,⟨Z941,Z4542,Z941,Z941⟩,⟨(R (R u102 (R Z1973 u98 98) 102) u104 104),Z5165,(R (R u102 (R Z1973 u98 98) 102) u104 104),(R (R u102 (R Z1973 u98 98) 102) u104 104)⟩,⟨(R u127 Z2837 127),Z6052,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u102 Z286 102),Z3797,(R (R Z7293 u24 24) u88 88),(R u102 Z286 102)⟩,⟨Z1085,Z4756,Z1085,Z1085⟩,⟨Z2168,(R Z5323 u112 112),Z2168,Z2168⟩,⟨(R u63 Z3024 63),(R Z6256 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4062 u76 76),(R (R Z7510 u24 24) u88 88),(R Z484 u26 26)⟩,⟨Z1369,(R Z4908 u76 76),Z1369,Z1369⟩,⟨Z2384,Z5600,Z2384,Z2384⟩,⟨(R u63 Z3241 63),(R (R Z6507 u94 94) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z715,(R Z4245 u124 124),(R Z7729 u94 94),Z715⟩,⟨Z1606,(R Z5011 u76 76),Z1606,Z1606⟩,⟨(R u113 Z2634 113),(R Z5832 u112 112),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3412,(R (R (R Z6799 u24 24) u88 88) u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z141,Z3639,(R Z7184 u82 82),Z141⟩,⟨Z970,(R Z4660 u112 112),Z970,Z970⟩,⟨Z2039,(R Z5189 u112 112),Z2039,Z2039⟩,⟨(R Z2881 u24 24),Z6112,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z328 79),Z3854,(R Z7336 u104 104),(R u79 Z328 79)⟩,⟨Z1141,(R Z4782 u124 124),Z1141,Z1141⟩,⟨(R Z2238 u108 108),Z5390,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3124,Z6328,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z550 79),(R Z4104 u76 76),(R (R (R Z7528 u24 24) u88 88) u98 98),(R u79 Z550 79)⟩,⟨Z1403,(R Z4930 u76 76),Z1403,Z1403⟩,⟨(R u49 Z2510 49),(R Z5650 u124 124),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3260 127),(R Z6563 u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4296,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5046 u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2689 100),(R Z5852 u124 124),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3465,Z6880,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3524,(R (R Z6955 u24 24) u88 88),(R u65 Z22 65)⟩,⟨(R u15 Z763 15),Z4440,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108),Z5081,(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108),(R (R (R u100 (R Z1865 u98 98) 100) u104 104) u108 108)⟩,⟨Z2757,Z5955,Z2757,Z2757⟩⟩,⟨⟨(R u1 Z206 1),Z3704,(R (R (R Z7214 u24 24) u82 82) u88 88),(R u1 Z206 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4710 u112 112),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2125,(R Z5254 u112 112),Z2125,Z2125⟩,⟨(R u113 Z2940 113),(R Z6176 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z380,Z3886,(R (R (R Z7401 u24 24) u88 88) u98 98),Z380⟩,⟨(R u90 Z1265 90),Z4848,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2318,Z5432,Z2318,Z2318⟩,⟨Z3195,(R (R Z6390 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z646 79),Z4160,(R (R Z7561 u24 24) u88 88),(R u79 Z646 79)⟩,⟨Z1490,(R Z4955 u76 76),Z1490,Z1490⟩,⟨(R u113 Z2539 113),Z5706,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3318,Z6670,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3575,(R Z7049 u82 82),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4498 u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1906 102),Z5130,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2796 102),(R Z6002 u104 104),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z261,Z3763,(R (R Z7255 u82 82) u98 98),Z261⟩,⟨Z1064,(R Z4739 u76 76),Z1064,Z1064⟩,⟨Z2145,Z5297,Z2145,Z2145⟩,⟨(R Z2989 u26 26),(R Z6219 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4044 u124 124),(R (R (R Z7491 u24 24) u88 88) u98 98),(R u65 Z440 65)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),(R Z4890 u112 112),(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨Z2355,(R Z5495 u112 112),Z2355,Z2355⟩,⟨Z3224,(R Z6450 u94 94),Z3224,Z3224⟩⟩,⟨⟨Z692,Z4204,(R Z7649 u98 98),Z692⟩,⟨Z1516,(R Z4991 u76 76),Z1516,Z1516⟩,⟨(R (R Z2593 u82 82) u98 98),(R (R Z5748 u112 112) u124 124),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨Z3375,(R (R Z6757 u82 82) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,(R Z7127 u94 94),(R u1 Z100 1)⟩,⟨Z950,Z4624,Z950,Z950⟩,⟨Z1978,Z5173,Z1978,Z1978⟩,⟨(R u127 Z2847 127),Z6071,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z290,Z3816,(R (R Z7308 u24 24) u88 88),Z290⟩,⟨Z1095,(R Z4764 u112 112),Z1095,Z1095⟩,⟨(R (R Z2183 u98 98) u108 108),Z5344,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u63 Z3037 63),Z6280,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4076 u76 76),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u90 Z502 90)⟩,⟨Z1381,(R Z4914 u76 76),Z1381,Z1381⟩,⟨(R Z2397 u112 112),(R Z5606 u124 124),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u127 Z3248 127),(R Z6523 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4250,(R (R Z7753 u98 98) u104 104),(R Z721 u94 94)⟩,⟨(R Z1631 u24 24),(R Z5033 u76 76),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2647,Z5836,Z2647,Z2647⟩,⟨Z3420,(R (R Z6805 u24 24) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3647,(R (R Z7191 u82 82) u94 94),(R Z164 u36 36)⟩,⟨Z978,(R Z4668 u124 124),Z978,Z978⟩,⟨(R (R Z2052 u36 36) u38 38),Z5195,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R Z2885 u24 24),Z6119,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u79 Z340 79),Z3861,(R (R Z7343 u94 94) u98 98),(R u79 Z340 79)⟩,⟨(R Z1154 u24 24),Z4788,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u44 Z2245 44),Z5396,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3140 63),(R (R Z6354 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4108 u76 76) u112 112),(R (R Z7535 u24 24) u88 88),(R u79 Z557 79)⟩,⟨Z1413,(R Z4934 u76 76),Z1413,Z1413⟩,⟨(R u49 Z2518 49),(R Z5659 u112 112),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3264,Z6571,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z745 79),Z4304,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5050 u76 76),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2705 49),(R (R Z5858 u112 112) u124 124),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3491,(R Z6901 u82 82),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3531,(R Z6972 u98 98),(R u65 Z26 65)⟩,⟨(R u15 Z767 15),Z4458,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R Z5086 u124 124),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R Z2776 u38 38),(R Z5963 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z225 65),Z3733,(R (R Z7231 u82 82) u104 104),(R u65 Z225 65)⟩,⟨Z1025,(R Z4718 u112 112),Z1025,Z1025⟩,⟨Z2133,Z5262,Z2133,Z2133⟩,⟨(R u113 Z2952 113),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z3976 u76 76),(R (R Z7407 u24 24) u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨Z1273,Z4856,Z1273,Z1273⟩,⟨Z2330,(R Z5452 u124 124),Z2330,Z2330⟩,⟨Z3199,(R (R Z6398 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z657 79),Z4172,(R (R Z7565 u24 24) u88 88),(R u79 Z657 79)⟩,⟨(R Z1495 u94 94),(R Z4963 u76 76),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2543 49),Z5729,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,Z6716,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3582,(R (R Z7068 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z887,Z4510,Z887,Z887⟩,⟨Z1913,(R Z5136 u124 124),Z1913,Z1913⟩,⟨Z2801,Z6023,Z2801,Z2801⟩⟩,⟨⟨Z275,Z3773,(R (R Z7274 u82 82) u104 104),Z275⟩,⟨Z1072,(R Z4745 u76 76),Z1072,Z1072⟩,⟨(R u44 Z2149 44),(R Z5305 u124 124),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u90 Z2998 90),(R Z6228 u82 82),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4053 u76 76),(R (R (R Z7501 u24 24) u88 88) u94 94),(R u65 Z449 65)⟩,⟨Z1355,Z4897,Z1355,Z1355⟩,⟨Z2364,(R Z5501 u124 124),Z2364,Z2364⟩,⟨(R Z3228 u94 94),Z6464,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z696,Z4212,Z7682,Z696⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5000 u76 76) u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2610 49),(R Z5752 u124 124),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3392,(R (R Z6765 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3617,Z7159,(R u65 Z117 65)⟩,⟨Z960,(R Z4636 u112 112),Z960,Z960⟩,⟨Z2016,Z5177,Z2016,Z2016⟩,⟨Z2855,Z6094,Z2855,Z2855⟩⟩,⟨⟨Z294,Z3829,(R (R Z7312 u24 24) u88 88),Z294⟩,⟨Z1112,Z4769,Z1112,Z1112⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z5359 u112 112),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R u127 Z3062 127),(R (R Z6294 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4080 u76 76),(R (R (R Z7519 u24 24) u88 88) u94 94),(R Z507 u76 76)⟩,⟨Z1390,(R Z4918 u76 76),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5630 u124 124),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3252 127),(R Z6539 u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4266,(R Z7766 u98 98),(R u15 Z728 15)⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z5038 u76 76) u112 112),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R Z2668 u36 36),(R Z5841 u124 124),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3452,(R Z6836 u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z173,Z3663,(R Z7200 u82 82),Z173⟩,⟨Z985,Z4682,Z985,Z985⟩,⟨Z2104,Z5202,Z2104,Z2104⟩,⟨(R Z2907 u88 88),(R Z6128 u94 94),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z346 79),Z3868,(R Z7350 u94 94),(R u79 Z346 79)⟩,⟨(R Z1176 u88 88),Z4796,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2252 44),(R Z5401 u124 124),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3154 127),(R (R (R Z6360 u24 24) u88 88) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4114 u76 76) u124 124),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u44 Z574 44)⟩,⟨(R Z1420 u26 26),(R Z4939 u76 76),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u113 Z2527 113),Z5680,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3268 63),Z6587,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4312,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1786 u36 36),(R (R Z5054 u76 76) u124 124),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2727 113),(R Z5863 u112 112),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3498,(R (R Z6907 u82 82) u98 98),Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36383 ok36383)
