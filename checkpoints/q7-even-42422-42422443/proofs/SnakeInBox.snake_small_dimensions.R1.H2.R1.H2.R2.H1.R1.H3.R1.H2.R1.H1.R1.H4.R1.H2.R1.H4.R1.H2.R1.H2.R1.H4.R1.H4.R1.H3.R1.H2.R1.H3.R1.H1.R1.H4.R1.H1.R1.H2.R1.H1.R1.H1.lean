import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s36201 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3482023) (lf 8117450199120411656248) (lf 57349)) (node (lf 1368227) (lf 1008905283517022260) (lf 1368227) (lf 1368227)) (node (lf 50033081294923) (lf 8043645206227906461748) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577781927) (lf 778328) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731907719) (lf 3506491) (lf 8707773037675025088580) (lf 9731907719)) (node (lf 63225610002451) (lf 7379481334988652527632) (lf 63225610002451) (lf 63225610002451)) (node (lf 63228026200147) (lf 963875879145603136) (lf 63228026200147) (lf 63228026200147)) (node (lf 7584210991) (lf 990866690986934280) (lf 7584210991) (lf 7584210991))) (node (node (lf 10035172900632860393480) (lf 3440993) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524816023607) (lf 8265042150715703230492) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357961242) (lf 1135039055815180400) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 134706416615604) (lf 990889780730806308) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 12550627467) (lf 981891930814890000) (lf 12550627467) (lf 12550627467)) (node (lf 614467) (lf 113262583201856) (lf 614467) (lf 614467)) (node (lf 106390194929471084095537184) (lf 860288695843356722) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 114852675792889672658288700) (lf 120957419880486) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1597573) (lf 3375389) (lf 8117513249515194957880) (lf 1597573)) (node (lf 819750800901554310) (lf 1080969474624847936) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058124478226456770) (lf 927840484922605620) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 131957033582820) (lf 134153237332056) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 11476770955) (lf 3293509) (lf 8707908145663846449220) (lf 11476770955)) (node (lf 8929061900174174208146) (lf 7600977371862391160848) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51133264076883) (lf 9298077857433082495048) (lf 51133264076883) (lf 51133264076883)) (node (lf 13577380161132323242088) (lf 6789203536828359393292) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1466515) (lf 3178861) (lf 1466515) (lf 1466515)) (node (lf 67623924883483) (lf 9298167905236374257692) (lf 67623924883483) (lf 67623924883483)) (node (lf 68725987057755) (lf 74773166751752) (lf 68725987057755) (lf 68725987057755)) (node (lf 66528440393785) (lf 134148203708452) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 121506572230797) (lf 1080953531236483100) (lf 121506572230797) (lf 121506572230797)) (node (lf 8412634141899923931268) (lf 138551887888456) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 106994141370981130044981282) (lf 945857083193573432) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1153060609204256988) (lf 127554758180906) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 4630618117) (lf 3162407) (lf 1044942872669356092) (lf 4630618117)) (node (lf 15771984011) (lf 123158389325908) (lf 15771984011) (lf 15771984011)) (node (lf 12249124504285601153092) (lf 900819989085880374) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15906726059) (lf 6789203534629336137736) (lf 15906726059) (lf 15906726059))) (node (node (lf 86321394720907) (lf 3457357) (lf 127556905664586) (lf 86321394720907)) (node (lf 11363716799950966136868) (lf 119857237147676) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 103367511432038939215151126) (lf 981896874993287244) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852679219) (lf 107761535320076) (lf 7852679219) (lf 7852679219))) (node (node (lf 3691175955) (lf 3309941) (lf 3691175955) (lf 3691175955)) (node (lf 68723570860085) (lf 100067638165556) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718556701) (lf 1044940126306500620) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389615731) (lf 14764703780) (lf 8389615731) (lf 8389615731))) (node (node (lf 1319063) (lf 13422362691) (lf 1319063) (lf 1319063)) (node (lf 118211393151111) (lf 16107044948) (lf 118211393151111) (lf 118211393151111)) (node (lf 1876069) (lf 127556167467068) (lf 1876069) (lf 1876069)) (node (lf 2023615) (lf 107764085456946) (lf 2023615) (lf 2023615)))) (node (node (node (lf 10134560903) (lf 3162419) (lf 1098993765584617532) (lf 10134560903)) (node (lf 16040452267) (lf 8855139796094808195088) (lf 16040452267) (lf 16040452267)) (node (lf 8707854107422429315212) (lf 1008908577555513402) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091627) (lf 7748515291257270468616) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3154255887) (lf 3424599) (lf 134155183489116) (lf 3154255887)) (node (lf 93696104730989123407855638) (lf 7084387479601361141788) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882121) (lf 1008919574282502222) (lf 66526426882121) (lf 66526426882121)) (node (lf 68727597867093) (lf 1044912086343942156) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1515681) (lf 3383707) (lf 1515681) (lf 1515681)) (node (lf 1581247) (lf 112162400469046) (lf 1581247) (lf 1581247)) (node (lf 1008927827197264028) (lf 778276) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 16846250171) (lf 801731999043043366) (lf 16846250171) (lf 16846250171))) (node (node (lf 6510092321) (lf 983075) (lf 6510092321) (lf 6510092321)) (node (lf 57730333745161) (lf 8264952088618760306734) (lf 57730333745161) (lf 57730333745161)) (node (lf 16443547845) (lf 13289119814) (lf 16443547845) (lf 16443547845)) (node (lf 17249050849) (lf 1098976173398622258) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 548869) (lf 3227913) (lf 108863999754296) (lf 548869)) (node (lf 1315106070263537698) (lf 1135014320561684532) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 99740291233317385855918146) (lf 7527172400960118521908) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 66528037642343) (lf 15570108511) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13490004101) (lf 3350935) (lf 120959433146436) (lf 13490004101)) (node (lf 92487031301390908245950482) (lf 7896017190651223769104) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102158438002440724053245970) (lf 963875881427320896) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194319) (lf 9003056017858387312648) (lf 16175194319) (lf 16175194319))) (node (node (lf 1224996691971768328) (lf 3539297) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1405189058262908980) (lf 8043699236229295472668) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 121510733439131) (lf 860285394489851912) (lf 121510733439131) (lf 121510733439131)) (node (lf 8121147479) (lf 909828284765110308) (lf 8121147479) (lf 8121147479))) (node (node (lf 1286173) (lf 1135014318145765392) (lf 1286173) (lf 1286173)) (node (lf 1663171) (lf 123158187999296) (lf 1663171) (lf 1663171)) (node (lf 123709958095008) (lf 12819251250) (lf 123709958095008) (lf 123709958095008)) (node (lf 139105067245805) (lf 9003001991155533185062) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1597575) (lf 3490077) (lf 1044936275599753272) (lf 1597575)) (node (lf 8486322024707295297670) (lf 109964249694280) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 981883680853753908) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131957033566408) (lf 1099008064269221996) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 11476885643) (lf 3227975) (lf 115462009143366) (lf 11476885643)) (node (lf 31339638579237) (lf 918813496874467344) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327672045651) (lf 1008916274136907848) (lf 64327672045651) (lf 64327672045651)) (node (lf 1657395039200706664) (lf 7231952416195958210572) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 12013756563) (lf 3309933) (lf 12013756563) (lf 12013756563)) (node (lf 138001260109995) (lf 100067235512366) (lf 138001260109995) (lf 138001260109995)) (node (lf 51133398294557) (lf 1062954524547579912) (lf 51133398294557) (lf 51133398294557)) (node (lf 70926621122665) (lf 107758045659172) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14832345229) (lf 11677491246) (lf 14832345229) (lf 14832345229)) (node (lf 47834058006599) (lf 123158993305676) (lf 47834058006599) (lf 47834058006599)) (node (lf 1876163) (lf 1044936275599810616) (lf 1876163) (lf 1876163)) (node (lf 1007727) (lf 828760191998033970) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13221568645) (lf 3326247) (lf 13556596796) (lf 13221568645)) (node (lf 1941675) (lf 1008926174237950042) (lf 1941675) (lf 1941675)) (node (lf 112713566560397) (lf 864793388674187322) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846250155) (lf 801715506368626696) (lf 16846250155) (lf 16846250155))) (node (node (lf 13758472331) (lf 3440975) (lf 1098989367538155594) (lf 13758472331)) (node (lf 16443187381) (lf 138548935098396) (lf 16443187381) (lf 16443187381)) (node (lf 118211661586583) (lf 1135019264605585484) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577896691) (lf 111060070252556) (lf 16577896691) (lf 16577896691))) (node (node (lf 1237127) (lf 3424633) (lf 1237127) (lf 1237127)) (node (lf 68723839311901) (lf 112162266251316) (lf 68723839311901) (lf 68723839311901)) (node (lf 105181121531399715726917660) (lf 105015306240036) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8255332443) (lf 115454627168292) (lf 8255332443) (lf 8255332443))) (node (node (lf 1269903) (lf 13825761358) (lf 1269903) (lf 1269903)) (node (lf 8486466154191170060422) (lf 131955757547606) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258149) (lf 909834883244310596) (lf 7047258149) (lf 7047258149)) (node (lf 2105473) (lf 108863597101106) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355835527) (lf 3375413) (lf 134148203937852) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 102264245534736) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920488879339945998) (lf 9298167921729048674362) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175177957) (lf 108860778528776) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731956871) (lf 3293529) (lf 990907372917162066) (lf 9731956871)) (node (lf 135802102669491) (lf 8855274910680699322396) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526963769417) (lf 1135024762163740756) (lf 66526963769417) (lf 66526963769417)) (node (lf 68727329169461) (lf 11140382756) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1269787) (lf 3506559) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 12214796342) (lf 1581121) (lf 1581121)) (node (lf 1135030266232406172) (lf 120959097602084) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 68727732084845) (lf 828753596807315494) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 15100813469) (lf 16912769148) (lf 15100813469) (lf 15100813469)) (node (lf 12101532535098123517960) (lf 9298059828740921819182) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7986815079) (lf 990900776048754758) (lf 7986815079) (lf 7986815079)) (node (lf 17248821441) (lf 909828284765143096) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 155659) (lf 3195149) (lf 8707773031077955321912) (lf 155659)) (node (lf 1368103) (lf 927843788759089210) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 9298059832039456702516) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13282196226605860044900) (lf 16376127604) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1006739467) (lf 3473729) (lf 945863679793578052) (lf 1006739467)) (node (lf 133602945179827) (lf 7379517363785671557136) (lf 133602945179827) (lf 133602945179827)) (node (lf 120410953375891) (lf 9298239982621621616704) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040911055) (lf 882782497342259212) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715085) (lf 3309923) (lf 10805715085) (lf 10805715085)) (node (lf 12953526455) (lf 963856087936303132) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029675210) (lf 882780300131205128) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577880279) (lf 990893079265738788) (lf 16577880279) (lf 16577880279))) (node (node (lf 10478020867438799962124) (lf 837759151358033948) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 97926681115943860034904130) (lf 112163608428616) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 843877) (lf 1044940128856637490) (lf 843877) (lf 843877)) (node (lf 141304224719069) (lf 11408998442) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1335443) (lf 3490079) (lf 9003002001051137835064) (lf 1335443)) (node (lf 10994736881380318601250) (lf 963882483530252364) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 42336231399437) (lf 8043744285419708792884) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742795) (lf 828737101985251336) (lf 7315742795) (lf 7315742795))) (node (node (lf 1155085) (lf 3424585) (lf 129755660517446) (lf 1155085)) (node (lf 64324987412517) (lf 100066027552796) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327403610181) (lf 8043744296414825070664) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175177961) (lf 828739303156154380) (lf 16175177961) (lf 16175177961))) (node (node (lf 1482899) (lf 3441009) (lf 1482899) (lf 1482899)) (node (lf 1126004372998078634) (lf 112161863598126) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332555767885) (lf 860285394758287372) (lf 53332555767885) (lf 53332555767885)) (node (lf 66528305946681) (lf 13288128548) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 270351) (lf 12214255651) (lf 270351) (lf 270351)) (node (lf 98531217821732469624815622) (lf 13825114190) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892547) (lf 108864469516348) (lf 1892547) (lf 1892547)) (node (lf 2105591) (lf 8707691962986127622194) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1105927) (lf 3309867) (lf 14093533244) (lf 1105927)) (node (lf 1433647) (lf 123156242038880) (lf 1433647) (lf 1433647)) (node (lf 130306960629957) (lf 9298023806540972556346) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930667) (lf 9002839845076273135624) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13758505101) (lf 3162451) (lf 127557442535506) (lf 13758505101)) (node (lf 31339772796951) (lf 7379508363183486566428) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108007568553951382) (lf 9298140910026889052236) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880275) (lf 9395961868) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429642899) (lf 3219847) (lf 14429642899) (lf 14429642899)) (node (lf 11658900736126696767516) (lf 119858847760436) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 139103053766861) (lf 6375833636) (lf 139103053766861) (lf 139103053766861)) (node (lf 8255135803) (lf 129749620555812) (lf 8255135803) (lf 8255135803))) (node (node (lf 1564823) (lf 14362632278) (lf 1564823) (lf 1564823)) (node (lf 57729259987013) (lf 131956025983066) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 945863686705791044) (lf 7852564549) (lf 7852564549)) (node (lf 8658067521) (lf 115460666966066) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 7305658333200028598407) (lf 3424567) (lf 1099005860212703292) (lf 7305658333200028598407)) (node (lf 1581201) (lf 113259361976336) (lf 1581201) (lf 1581201)) (node (lf 113813078204559) (lf 900825484228100160) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980484325) (lf 115457848393736) (lf 16980484325) (lf 16980484325))) (node (node (lf 13892706443) (lf 3539291) (lf 1062970465587003480) (lf 13892706443)) (node (lf 7010591510958326464662) (lf 7527136358968959959068) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691900403601495457864) (lf 123153356161108) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 112434528969722038816768052) (lf 909820588183601188) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3959644179) (lf 734172510832263184) (lf 3959644179) (lf 3959644179)) (node (lf 96718788228421268288241696) (lf 112162668904506) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 778319) (lf 12819152934) (lf 778319) (lf 778319)) (node (lf 70926889558077) (lf 91265371176998) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 12953329809) (lf 864790095440904244) (lf 12953329809) (lf 12953329809)) (node (lf 128106595131529) (lf 7527109350565335220276) (lf 128106595131529) (lf 128106595131529)) (node (lf 6912794663) (lf 13556768842) (lf 6912794663) (lf 6912794663)) (node (lf 3195139) (lf 990893079265771576) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1106053) (lf 3375377) (lf 127555697705016) (lf 1106053)) (node (lf 10847144912192639614982) (lf 1135009371618508858) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129207314784459) (lf 8043699249423435006004) (lf 129207314784459) (lf 129207314784459)) (node (lf 13282196226605860028488) (lf 1044950569250971730) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 2885902347) (lf 3178821) (lf 1044942872669519940) (lf 2885902347)) (node (lf 133603213598867) (lf 900799095949033488) (lf 133603213598867) (lf 133603213598867)) (node (lf 981902380672499858) (lf 8043699260418551283784) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1974385) (lf 6567788564747913576460) (lf 1974385) (lf 1974385))) (node (node (lf 5570224147) (lf 3228009) (lf 5570224147) (lf 5570224147)) (node (lf 33539064487979) (lf 1134992876326518812) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956382669815962) (lf 9127583752) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16577650871) (lf 491556) (lf 16577650871) (lf 16577650871))) (node (node (lf 10478164998020038606860) (lf 927831143905607708) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 125907840344261) (lf 119860189937736) (lf 125907840344261) (lf 125907840344261)) (node (lf 876647) (lf 12348547128) (lf 876647) (lf 876647)) (node (lf 1153060609606975724) (lf 111062083518506) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 872488965) (lf 3227941) (lf 13153894460) (lf 872488965)) (node (lf 11745452171) (lf 117660831105108) (lf 11745452171) (lf 11745452171)) (node (lf 59929625468997) (lf 9298167918430513791028) (lf 59929625468997) (lf 59929625468997)) (node (lf 7181262891) (lf 74772696563720) (lf 7181262891) (lf 7181262891))) (node (node (lf 9887797105876965343236) (lf 3244363) (lf 9003056051943247773766) (lf 9887797105876965343236)) (node (lf 64325524299813) (lf 112160655638556) (lf 64325524299813) (lf 64325524299813)) (node (lf 12544308438262711230532) (lf 1080973869785677896) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1990771) (lf 76971720015884) (lf 1990771) (lf 1990771))) (node (node (lf 1482885) (lf 3539313) (lf 1482885) (lf 1482885)) (node (lf 35738222026805) (lf 123156980039726) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332555702301) (lf 909832137485139980) (lf 53332555702301) (lf 53332555702301)) (node (lf 113643749955258445950943288) (lf 111056580591652) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 516111) (lf 12886237248) (lf 516111) (lf 516111)) (node (lf 113812943986823) (lf 13825409102) (lf 113812943986823) (lf 113812943986823)) (node (lf 1925283) (lf 778300) (lf 1925283) (lf 1925283)) (node (lf 2056439) (lf 97862440943666) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4764803079) (lf 3440943) (lf 15838576700) (lf 4764803079)) (node (lf 11142328850567594852366) (lf 1135039058432458864) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1062970472097464516) (lf 9298059835337991585850) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13429734148749317144652) (lf 990866690986704904) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 7526974222789667537028) (lf 3342675) (lf 15838576728) (lf 7526974222789667537028)) (node (lf 65424767508503) (lf 7896017197248293535772) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106603593) (lf 1135019264605880396) (lf 48934106603593) (lf 48934106603593)) (node (lf 16309182643) (lf 134149814779916) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237129) (lf 3441021) (lf 1237129) (lf 1237129)) (node (lf 532543) (lf 138550545711156) (lf 532543) (lf 532543)) (node (lf 123709890863261) (lf 111063492804644) (lf 123709890863261) (lf 123709890863261)) (node (lf 16980598971) (lf 1099005860212703268) (lf 16980598971) (lf 16980598971))) (node (node (lf 4362346525) (lf 15033172003) (lf 4362346525) (lf 4362346525)) (node (lf 57729259986953) (lf 138553498501216) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443580645) (lf 1044942878508122180) (lf 16443580645) (lf 16443580645)) (node (lf 8657969249) (lf 129754318340146) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 9740205138888510980100) (lf 3277113) (lf 9002902928456405270596) (lf 9740205138888510980100)) (node (lf 1466419) (lf 123154966773776) (lf 1466419) (lf 1466419)) (node (lf 1071978770998018190) (lf 9298059838636526469184) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1957999) (lf 129751499767816) (lf 1957999) (lf 1957999))) (node (node (lf 7600842263877932630150) (lf 3342685) (lf 1099008059235991640) (lf 7600842263877932630150)) (node (lf 9076653868811560468630) (lf 864776898415689756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398278219) (lf 9298167939321234718810) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664461493) (lf 828760191729549348) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12550643867) (lf 864780748316999696) (lf 12550643867) (lf 12550643867)) (node (lf 17248559289) (lf 12483231802) (lf 17248559289) (lf 17248559289)) (node (lf 1827023) (lf 12819185706) (lf 1827023) (lf 1827023)) (node (lf 68727329235005) (lf 9002893904764476096550) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 303139) (lf 927848737702264884) (lf 303139) (lf 303139)) (node (lf 1044945627757707400) (lf 7527136372163099492404) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638257831) (lf 14094426194) (lf 15638257831) (lf 15638257831)) (node (lf 3285391) (lf 7453367412465659838520) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 90117) (lf 3383707) (lf 8560172056890246201400) (lf 90117)) (node (lf 1400995) (lf 1008913530995081268) (lf 1400995) (lf 1400995)) (node (lf 58829174317131) (lf 8265006135112823734324) (lf 58829174317131) (lf 58829174317131)) (node (lf 15503777959) (lf 1826904) (lf 15503777959) (lf 15503777959))) (node (node (lf 110510650499207) (lf 3522875) (lf 9002920942854914785348) (lf 110510650499207)) (node (lf 63225878437907) (lf 6715425569931664982032) (lf 63225878437907) (lf 63225878437907)) (node (lf 63228026183699) (lf 1008911876090396736) (lf 63228026183699) (lf 63228026183699)) (node (lf 7449731119) (lf 1044909887320686600) (lf 7449731119) (lf 7449731119))) (node (node (lf 1224988445433233416) (lf 3473761) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 66524816023605) (lf 900805695434719260) (lf 66524816023605) (lf 66524816023605)) (node (lf 104576584825608357357895706) (lf 108864469721158) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1135041812513980596) (lf 1098976173398310948) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14698111115) (lf 1008895936393117712) (lf 14698111115) (lf 14698111115)) (node (lf 680003) (lf 12885590080) (lf 680003) (lf 680003)) (node (lf 12987084341976450695200) (lf 882810542271004722) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852675792889672121417788) (lf 129753513033766) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1138823) (lf 3391773) (lf 8707809059874974351416) (lf 1138823)) (node (lf 1035927981531652258) (lf 1135012670153392192) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8043708269824413548682) (lf 8043708256622689763380) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1080992019110461640) (lf 1098999268176199772) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624254603) (lf 3342661) (lf 9003056050843736145988) (lf 13624254603)) (node (lf 8929061901273685835922) (lf 918813494458548240) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48933972369477) (lf 927851480038883400) (lf 48933972369477) (lf 48933972369477)) (node (lf 1657386792662171752) (lf 801717703512834060) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1728659) (lf 3195245) (lf 1728659) (lf 1728659)) (node (lf 94905178124558541550665754) (lf 9298239962830412316700) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555816989) (lf 990896930509520904) (lf 53332555816989) (lf 53332555816989)) (node (lf 66528440295513) (lf 891820483057057828) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 10805813389) (lf 1134996726765027356) (lf 10805813389) (lf 10805813389)) (node (lf 1026930679425286276) (lf 113263388508236) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892581) (lf 105015709204536) (lf 1892581) (lf 1892581)) (node (lf 1056891) (lf 129753781469226) (lf 1056891) (lf 1056891)))) (node (node (node (lf 4630814725) (lf 3211559) (lf 1098986069003108412) (lf 4630814725)) (node (lf 129204361715851) (lf 13087211604) (lf 129204361715851) (lf 129204361715851)) (node (lf 12249124504285601103884) (lf 1135007169977974838) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16040943819) (lf 7231925392399170682888) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731940491) (lf 3490125) (lf 129755928952906) (lf 9731940491)) (node (lf 12416622771) (lf 123155772080156) (lf 12416622771) (lf 12416622771)) (node (lf 103367511432038939215052822) (lf 1008918473160163404) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986896947) (lf 8117450174931155845132) (lf 7986896947) (lf 7986896947))) (node (node (lf 3691175943) (lf 3342709) (lf 3691175943) (lf 3691175943)) (node (lf 68723570860061) (lf 102266661453876) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718491165) (lf 1062954524816015372) (lf 68725718491165) (lf 68725718491165)) (node (lf 8389615723) (lf 15570108452) (lf 8389615723) (lf 8389615723))) (node (node (lf 1319055) (lf 13423370312) (lf 1319055) (lf 1319055)) (node (lf 8486466157489772093634) (lf 983124) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315726437) (lf 129755190755388) (lf 7315726437) (lf 7315726437)) (node (lf 1958111) (lf 882803389405626418) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11208302727) (lf 3227955) (lf 120952453791804) (lf 11208302727)) (node (lf 11745419407) (lf 95667175669776) (lf 11745419407) (lf 11745419407)) (node (lf 1062970472097415308) (lf 102262635135034) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175177963) (lf 882780299661443080) (lf 16175177963) (lf 16175177963))) (node (node (lf 5301739535) (lf 3178841) (lf 129757942218856) (lf 5301739535)) (node (lf 93696104730989123407757334) (lf 7379535384781250838556) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287332425) (lf 981902372551442516) (lf 53332287332425) (lf 53332287332425)) (node (lf 68727597867061) (lf 1098955282677694476) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1515657) (lf 3408255) (lf 1515657) (lf 1515657)) (node (lf 1564859) (lf 12214501430) (lf 1564859) (lf 1564859)) (node (lf 1135030266232520860) (lf 1826852) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16846119099) (lf 8707664934791293583398) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319069) (lf 1335416) (lf 1319069) (lf 1319069)) (node (lf 12101532535098123534404) (lf 9297969756748374245422) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1099008067021611204) (lf 13288333382) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 17249050817) (lf 9003001997752602951730) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 90119) (lf 3293449) (lf 891813887195267128) (lf 90119)) (node (lf 1315106069256880132) (lf 864793393975787578) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 99739700883462732043010058) (lf 900818887158333492) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642341) (lf 15838576703) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13490069641) (lf 3375425) (lf 127556503011396) (lf 13490069641)) (node (lf 92487031319405306755432466) (lf 8264952072126085890064) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102158438020455122562727954) (lf 8855446067257749012544) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16175194287) (lf 801717702841630732) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956877) (lf 3162467) (lf 9731956877) (lf 9731956877)) (node (lf 1405189058732695604) (lf 8265060165114212745244) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 138003542139083) (lf 860288693024784392) (lf 138003542139083) (lf 138003542139083)) (node (lf 8121147447) (lf 12348489764) (lf 8121147447) (lf 8121147447))) (node (node (lf 33537051025421) (lf 10469269532) (lf 33537051025421) (lf 33537051025421)) (node (lf 1728707) (lf 131954281152576) (lf 1728707) (lf 1728707)) (node (lf 1153045214564941984) (lf 11946156082) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139105067245789) (lf 97867943788586) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 1204363) (lf 3522845) (lf 1062950674377670712) (lf 1204363)) (node (lf 1400875) (lf 981894683016511560) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1008905279020630068) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 630578717038575624) (lf 1925227) (lf 1925227))) (node (node (lf 13624369291) (lf 3260743) (lf 13288276038) (lf 13624369291)) (node (lf 64325255864371) (lf 927820693713305616) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135158341) (lf 1080973869248577608) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507192107241) (lf 7453313345080875483148) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161240211) (lf 3342701) (lf 14161240211) (lf 14161240211)) (node (lf 138001260109979) (lf 102266258800686) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718605901) (lf 1098983321566609416) (lf 68725718605901) (lf 68725718605901)) (node (lf 70926621122617) (lf 1044942872669356068) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 990879889489084556) (lf 12080021539) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 98531217821735768226848834) (lf 131955086458956) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1876131) (lf 1062954527768805432) (lf 1876131) (lf 1876131)) (node (lf 974959) (lf 7231952437086679138354) (lf 974959) (lf 974959)))) (node (node (node (lf 1155205) (lf 3162411) (lf 111056580591676) (lf 1155205)) (node (lf 15906201741) (lf 1008926176385433690) (lf 15906201741) (lf 15906201741)) (node (lf 130306960629963) (lf 8265006138411358617658) (lf 130306960629963) (lf 130306960629963)) (node (lf 15772246187) (lf 8560090965708674318344) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731940485) (lf 3457359) (lf 8707854105766852788298) (lf 9731940485)) (node (lf 134152768102578) (lf 7379481341585722294300) (lf 134152768102578) (lf 134152768102578)) (node (lf 135804116164759) (lf 8265105227498765598796) (lf 135804116164759) (lf 135804116164759)) (node (lf 16846332147) (lf 8117477196528920117260) (lf 16846332147) (lf 16846332147))) (node (node (lf 1499287) (lf 3449251) (lf 1499287) (lf 1499287)) (node (lf 68723570810909) (lf 113261777895476) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890977997) (lf 97862910623780) (lf 123709890977997) (lf 123709890977997)) (node (lf 8255332411) (lf 1098993765584617508) (lf 8255332411) (lf 8255332411))) (node (node (lf 1564827) (lf 13825065027) (lf 1564827) (lf 1564827)) (node (lf 8486466157489704943750) (lf 14362280022) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852630117) (lf 13153894463) (lf 7852630117) (lf 7852630117)) (node (lf 8658067577) (lf 891810588660383794) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11208417415) (lf 3391797) (lf 1044956066809086012) (lf 11208417415)) (node (lf 1581231) (lf 105562780467216) (lf 1581231) (lf 1581231)) (node (lf 12322920488879339913230) (lf 9298239979323086733370) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104396091597) (lf 891787498916200456) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11745239183) (lf 3359067) (lf 1062964968028831826) (lf 11745239183)) (node (lf 101717107859607) (lf 837755300651417628) (lf 101717107859607) (lf 101717107859607)) (node (lf 103972048137830297584173128) (lf 1008926169741606996) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 112434676557187077582389332) (lf 91265370996772) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1946378259) (lf 3539327) (lf 1946378259) (lf 1946378259)) (node (lf 70922862567481) (lf 138550679928886) (lf 70922862567481) (lf 70922862567481)) (node (lf 794719) (lf 127556167467044) (lf 794719) (lf 794719)) (node (lf 68727732084797) (lf 9002839861568947552294) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1319057) (lf 16912449603) (lf 1319057) (lf 1319057)) (node (lf 128106595147973) (lf 7379517383576880857140) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047274567) (lf 1044943978019749958) (lf 7047274567) (lf 7047274567)) (node (lf 1157563658807279808) (lf 12348522552) (lf 1157563658807279808) (lf 1157563658807279808))))) (node (node (node (node (lf 548875) (lf 3244301) (lf 115461069619256) (lf 548875)) (node (lf 30239724199943) (lf 981886984287633466) (lf 30239724199943) (lf 30239724199943)) (node (lf 120410416455883) (lf 7600977391653600460852) (lf 120410416455883) (lf 120410416455883)) (node (lf 13282160193960349040712) (lf 16375513183) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 2885787659) (lf 3506497) (lf 8707809066472044118084) (lf 2885787659)) (node (lf 102816485367955) (lf 7379562399781945344016) (lf 102816485367955) (lf 102816485367955)) (node (lf 133605092909203) (lf 1135012667536113728) (lf 133605092909203) (lf 133605092909203)) (node (lf 16040911023) (lf 9395535884) (lf 16040911023) (lf 16040911023))) (node (node (lf 720655664502898824) (lf 3342691) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12953526453) (lf 981870486714220572) (lf 12953526453) (lf 12953526453)) (node (lf 8191345281055680184474) (lf 891817738707189768) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16577880247) (lf 1044936275599491108) (lf 16577880247) (lf 16577880247))) (node (node (lf 10478164982626875817996) (lf 864780749122306076) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 97926681079912863791333380) (lf 113263120072776) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 1098983324385181746) (lf 876645) (lf 876645)) (node (lf 141304224653533) (lf 1098971775351881770) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1597587) (lf 3522847) (lf 9003056044246666379320) (lf 1597587)) (node (lf 10994736874783047434250) (lf 981896882039767116) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 59929625469003) (lf 8265105214304626065460) (lf 59929625469003) (lf 59929625469003)) (node (lf 7315742763) (lf 882780298319003656) (lf 7315742763) (lf 7315742763))) (node (node (lf 15944059559947) (lf 3457353) (lf 134153707094086) (lf 15944059559947)) (node (lf 33538930286629) (lf 102265050841116) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327672045637) (lf 9298122893429356281928) (lf 64327672045637) (lf 64327672045637)) (node (lf 17248952557) (lf 8707691942095406694412) (lf 17248952557) (lf 17248952557))) (node (node (lf 12147990675) (lf 3457393) (lf 12147990675) (lf 12147990675)) (node (lf 1126004372998078618) (lf 113261375242286) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68725987057749) (lf 105012756185100) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926621024345) (lf 108857557303332) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 221207) (lf 12215148598) (lf 221207) (lf 221207)) (node (lf 98531217821735768159698950) (lf 117661569302606) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892515) (lf 111057050353724) (lf 1892515) (lf 1892515)) (node (lf 2105583) (lf 9002839868166017318962) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1006706695) (lf 3326251) (lf 720956) (lf 1006706695)) (node (lf 25841409253391) (lf 123158389522528) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793800333) (lf 7527172404258653405242) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930661) (lf 882780298319200264) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10537246853) (lf 3195219) (lf 129756465823826) (lf 10537246853)) (node (lf 65424767508531) (lf 7527082315773431414812) (lf 65424767508531) (lf 65424767508531)) (node (lf 1108007568553853078) (lf 1008918474770874444) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577880243) (lf 120955675049996) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159239) (lf 3375485) (lf 12282159239) (lf 12282159239)) (node (lf 11658900734477227950108) (lf 123157382692916) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 121510733389981) (lf 107764957872164) (lf 121510733389981) (lf 121510733389981)) (node (lf 16980599027) (lf 134148203937828) (lf 16980599027) (lf 16980599027))) (node (node (lf 1564815) (lf 14362894422) (lf 1564815) (lf 1564815)) (node (lf 40136939708425) (lf 14630715482) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 945863680263340100) (lf 7852564517) (lf 7852564517)) (node (lf 8658034801) (lf 11946098738) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1122313) (lf 3473719) (lf 1099008059235991612) (lf 1122313)) (node (lf 1974465) (lf 9664364560) (lf 1974465) (lf 1974465)) (node (lf 1071978770998051014) (lf 7896107289032050409536) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 15906676941) (lf 9127526408) (lf 15906676941) (lf 15906676941))) (node (node (lf 11745222791) (lf 3178845) (lf 1098999263142838360) (lf 11745222791)) (node (lf 9076653869361651925158) (lf 864776895999770652) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691900407449987498056) (lf 1135030259721961556) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 112434676543674628493180980) (lf 11408850980) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 6107389979) (lf 10939924496) (lf 6107389979) (lf 6107389979)) (node (lf 11806492703664705601568) (lf 12482936890) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1843423) (lf 93464864194602) (lf 1843423) (lf 1843423)) (node (lf 70926889492541) (lf 1062940778772791334) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 15100813457) (lf 918833285130780707) (lf 15100813457) (lf 15100813457)) (node (lf 127556839325892) (lf 8264979113515059462196) (lf 127556839325892) (lf 127556839325892)) (node (lf 16040927463) (lf 1044946177043005514) (lf 16040927463) (lf 16040927463)) (node (lf 3219847) (lf 1044936275599523896) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 3457297) (lf 129754720993336) (lf 1138821)) (node (lf 100617059360903) (lf 918839888039215168) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410282221707) (lf 8265060178308352278580) (lf 120410282221707) (lf 120410282221707)) (node (lf 132506789404873) (lf 1098993770618060882) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 5033517067) (lf 3195205) (lf 1062957271447437380) (lf 5033517067)) (node (lf 6863008549520194945170) (lf 7896107262643771342864) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1089988771729391762) (lf 8265060189303468556360) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 62129856946281) (lf 747674507984289804) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5570453523) (lf 3260777) (lf 5570453523) (lf 5570453523)) (node (lf 67624059232299) (lf 8265123215508996046876) (lf 67624059232299) (lf 67624059232299)) (node (lf 1810525) (lf 945860934235734024) (lf 1810525) (lf 1810525)) (node (lf 1112522164304265398) (lf 5906071588) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10478164998020239958028) (lf 89620667334684) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 112713432342661) (lf 123158724870216) (lf 112713432342661) (lf 112713432342661)) (node (lf 942183) (lf 12819300408) (lf 942183) (lf 942183)) (node (lf 1153060609606975708) (lf 115460130095146) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 2483101701) (lf 3260709) (lf 945863679390810172) (lf 2483101701)) (node (lf 15772016811) (lf 119857706909780) (lf 15772016811) (lf 15772016811)) (node (lf 51132458639373) (lf 7527109351664846848054) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040960235) (lf 1044909887320260616) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887797112474236461066) (lf 3260747) (lf 115462277578826) (lf 9887797112474236461066)) (node (lf 11363716799950966136882) (lf 113260167282716) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1761367) (lf 1135017065582624840) (lf 1761367) (lf 1761367)) (node (lf 7986913395) (lf 990868890009960460) (lf 7986913395) (lf 7986913395))) (node (node (lf 12147990661) (lf 3178869) (lf 12147990661) (lf 12147990661)) (node (lf 35738222026781) (lf 131953073193006) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057693) (lf 12818939916) (lf 68725987057693) (lf 68725987057693)) (node (lf 113643749955258445950812216) (lf 1062960569982205988) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 778255) (lf 12885450816) (lf 778255) (lf 778255)) (node (lf 127008023060679) (lf 138552290541646) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990851) (lf 115461539381308) (lf 1990851) (lf 1990851)) (node (lf 2056431) (lf 990889780730888242) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4764917767) (lf 3457327) (lf 16375513148) (lf 4764917767)) (node (lf 11142328850567594819598) (lf 85771570872336) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 990904631520952460) (lf 918836586618650682) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13429788193594314408012) (lf 1098953083654209544) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1171471) (lf 3391829) (lf 16375513176) (lf 1171471)) (node (lf 30239992635415) (lf 8264952078723155656732) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882133) (lf 1008919572671791182) (lf 66526426882133) (lf 66526426882133)) (node (lf 9224480056519836713138) (lf 945832893468000268) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1515671) (lf 3506557) (lf 1515671) (lf 1515671)) (node (lf 516155) (lf 102266795671606) (lf 516155) (lf 516155)) (node (lf 139103322218653) (lf 111057050353700) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846315739) (lf 1099008059235991588) (lf 16846315739) (lf 16846315739))) (node (node (lf 6509830173) (lf 15033720928) (lf 6509830173) (lf 6509830173)) (node (lf 57730333745221) (lf 16107110512) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638241477) (lf 1062957277017636932) (lf 15638241477) (lf 15638241477)) (node (lf 8657969217) (lf 134152364916786) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 9740205138888510980100) (lf 3326265) (lf 111063828348996) (lf 9740205138888510980100)) (node (lf 32439284441139) (lf 131951059927056) (lf 32439284441139) (lf 32439284441139)) (node (lf 8781650092016033906830) (lf 918839882737614912) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211051) (lf 134149546344456) (lf 7584211051) (lf 7584211051))) (node (node (lf 1187857) (lf 3318163) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 9298023790048298139676) (lf 1515577) (lf 1515577)) (node (lf 50033349713947) (lf 1080987063925211232) (lf 50033349713947) (lf 50033349713947)) (node (lf 138554908754148) (lf 97860561813540) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 14698127515) (lf 918823943845543952) (lf 14698127515) (lf 14698127515)) (node (lf 1153027620231119008) (lf 138550948364346) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1843297) (lf 11409285162) (lf 1843297) (lf 1843297)) (node (lf 68726792364093) (lf 108862791794726) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 319523) (lf 107214463991860) (lf 319523) (lf 319523)) (node (lf 127556839325832) (lf 7600923348458071916596) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040911047) (lf 14093639762) (lf 16040911047) (lf 16040911047)) (node (lf 3293443) (lf 107764488110136) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 155653) (lf 3178761) (lf 8707746009480191049784) (lf 155653)) (node (lf 1466531) (lf 1080962877555081268) (lf 1466531) (lf 1466531)) (node (lf 58829979639883) (lf 8855301945472603127860) (lf 58829979639883) (lf 58829979639883)) (node (lf 9076870068535266164902) (lf 14764728412) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13490004103) (lf 3178813) (lf 115461874925636) (lf 13490004103)) (node (lf 92484965266054652776169490) (lf 7379508356586416799760) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 102158438020456222141603906) (lf 105561170018368) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194347) (lf 1062924286098604040) (lf 16175194347) (lf 16175194347))) (node (node (lf 1224996691971784716) (lf 3490145) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1405158271937331252) (lf 9298059818845317169180) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 121510733439179) (lf 105012487553032) (lf 121510733439179) (lf 121510733439179)) (node (lf 138554908639412) (lf 101159096746020) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 14698373275) (lf 1008913528579162128) (lf 14698373275) (lf 14698373275)) (node (lf 1614019) (lf 117660629778496) (lf 1614019) (lf 1614019)) (node (lf 12987084341976450662432) (lf 882803389875388466) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 114852565098911132447113276) (lf 134151559610406) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1204359) (lf 3440925) (lf 9002956965054864048184) (lf 1204359)) (node (lf 1035923583015338118) (lf 918844286085726280) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634004080183119200394) (lf 8855364995867386429492) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108541542600) (lf 1062977068226936936) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11476787339) (lf 3162439) (lf 9003074065242245660740) (lf 11476787339)) (node (lf 1482805) (lf 8265060158517142978576) (lf 1482805) (lf 1482805)) (node (lf 64327403610195) (lf 7896134315027861192776) (lf 64327403610195) (lf 64327403610195)) (node (lf 1657395039200723052) (lf 97865930522636) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 12013723795) (lf 3244397) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550600218) (lf 1134992876326813724) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 51133398294605) (lf 1044940126038065160) (lf 51133398294605) (lf 51133398294605)) (node (lf 66528440295481) (lf 13153894436) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14832378013) (lf 11677319203) (lf 14832378013) (lf 14832378013)) (node (lf 1026932878448541828) (lf 13690896460) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925349) (lf 990896933730746424) (lf 1925349) (lf 1925349)) (node (lf 1056879) (lf 134151828045866) (lf 1056879) (lf 1056879)))) (node (node (node (lf 9463472261) (lf 3227943) (lf 13288128572) (lf 9463472261)) (node (lf 8633913991695749628042) (lf 138551552344148) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121509793849541) (lf 7379562422871689527354) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040943787) (lf 7305712368694143107080) (lf 16040943787) (lf 16040943787))) (node (node (lf 10537246859) (lf 3359055) (lf 134153975529546) (lf 10537246859)) (node (lf 134702591025331) (lf 131951865233436) (lf 134702591025331) (lf 134702591025331)) (node (lf 103367511432038389123694614) (lf 1080976068271833164) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8255332403) (lf 8707745985290935238668) (lf 8255332403) (lf 8255332403))) (node (node (lf 5838921751) (lf 3252619) (lf 5838921751) (lf 5838921751)) (node (lf 35738221977629) (lf 105565196386356) (lf 35738221977629) (lf 35738221977629)) (node (lf 105181121531399715726983244) (lf 1098983321835044876) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8389615707) (lf 15838576676) (lf 8389615707) (lf 8389615707))) (node (node (lf 1564833) (lf 13691543628) (lf 1564833) (lf 1564833)) (node (lf 7896134315035445444742) (lf 16912449620) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852597349) (lf 134153237332028) (lf 7852597349) (lf 7852597349)) (node (lf 1958079) (lf 8560172053591711318066) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13355786375) (lf 3277107) (lf 127550328864828) (lf 13355786375)) (node (lf 16040452263) (lf 98965710602256) (lf 16040452263) (lf 16040452263)) (node (lf 1695823) (lf 1135009369000935482) (lf 1695823) (lf 1695823)) (node (lf 16980484331) (lf 8707745983091911983112) (lf 16980484331) (lf 16980484331))) (node (node (lf 5301985295) (lf 3211609) (lf 134155988795496) (lf 5301985295)) (node (lf 101717107957927) (lf 837755298235498524) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769429) (lf 1008923970718318676) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528306045013) (lf 8707854071681992327180) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12416458889) (lf 3441023) (lf 12416458889) (lf 12416458889)) (node (lf 1564855) (lf 123157516910646) (lf 1564855) (lf 1564855)) (node (lf 9298167940976811278492) (lf 115461539381284) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9298289549712696230074) (lf 828753594928267302) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10805813393) (lf 983107) (lf 10805813393) (lf 10805813393)) (node (lf 12101460469257547055112) (lf 7896107279136445759534) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1892455) (lf 108864469663814) (lf 1892455) (lf 1892455)) (node (lf 17248952545) (lf 8707908135768241799218) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 155655) (lf 3326217) (lf 111063023042616) (lf 155655)) (node (lf 10773348927598900822020) (lf 900827140340645946) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99740291179273090748661770) (lf 7896107282434980642868) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642313) (lf 15839256684) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 900799099506311300) (lf 3408193) (lf 129755526299716) (lf 900799099506311300)) (node (lf 102816619602099) (lf 8855247882485865283600) (lf 102816619602099) (lf 102816619602099)) (node (lf 102158438020456222074355730) (lf 1008911877701107776) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16040943823) (lf 828739301008506892) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956873) (lf 3195235) (lf 9731956873) (lf 9731956873)) (node (lf 106115288719541) (lf 918820093944234012) (lf 106115288719541) (lf 106115288719541)) (node (lf 121510733373595) (lf 105012487749640) (lf 121510733373595) (lf 121510733373595)) (node (lf 7986896951) (lf 945857082320945188) (lf 7986896951) (lf 7986896951))) (node (node (lf 33537319477261) (lf 10940022812) (lf 33537319477261) (lf 33537319477261)) (node (lf 1613893) (lf 12885884992) (lf 1613893) (lf 1613893)) (node (lf 1153045214564941984) (lf 945860937054306354) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139105067180253) (lf 101166478721066) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1335435) (lf 3359007) (lf 1098979471933505592) (lf 1335435)) (node (lf 58827831894059) (lf 109964249989192) (lf 58827831894059) (lf 58827831894059)) (node (lf 51132458688581) (lf 1080962874132299828) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449976939) (lf 7231754255613330292744) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624500363) (lf 3293511) (lf 120959567364166) (lf 13624500363)) (node (lf 33538661834789) (lf 95667980976156) (lf 33538661834789) (lf 33538661834789)) (node (lf 51133264076869) (lf 109959216529480) (lf 51133264076869) (lf 51133264076869)) (node (lf 16175194349) (lf 101164465455116) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161436819) (lf 3285391) (lf 14161436819) (lf 14161436819)) (node (lf 138001260044443) (lf 105564793733166) (lf 138001260044443) (lf 138001260044443)) (node (lf 51133398229021) (lf 105012755988492) (lf 51133398229021) (lf 51133398229021)) (node (lf 66528306077785) (lf 1062957271447273508) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 270363) (lf 12080930868) (lf 270363) (lf 270363)) (node (lf 98530627489893313900199942) (lf 13691191372) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925351) (lf 1098983324787834936) (lf 1925351) (lf 1925351)) (node (lf 115457138689183988937637950) (lf 101167015591986) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13221601413) (lf 3195179) (lf 990902974870536252) (lf 13221601413)) (node (lf 1941645) (lf 1135026965952036954) (lf 1941645) (lf 1941645)) (node (lf 121509793849485) (lf 8855301948771138011194) (lf 121509793849485) (lf 121509793849485)) (node (lf 9224444023324234301610) (lf 101164197019656) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10537279629) (lf 3490127) (lf 14093582418) (lf 10537279629)) (node (lf 1499191) (lf 6862999529118679597084) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951430) (lf 963882478497087564) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443662547) (lf 8707773006888699510796) (lf 16443662547) (lf 16443662547))) (node (node (lf 1761431) (lf 3539321) (lf 1761431) (lf 1761431)) (node (lf 11658630518499585720348) (lf 12080283700) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 139103322218715) (lf 105015708942372) (lf 139103322218715) (lf 139103322218715)) (node (lf 8255266907) (lf 120952453791780) (lf 8255266907) (lf 8255266907))) (node (node (lf 1826971) (lf 1335380) (lf 1826971) (lf 1826971)) (node (lf 1646665) (lf 138552827412566) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 13154902084) (lf 7315693637) (lf 7315693637)) (node (lf 8658067569) (lf 8560181060790966075442) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13355901063) (lf 3424565) (lf 1062970465587003452) (lf 13355901063)) (node (lf 1433745) (lf 109960827043856) (lf 1433745) (lf 1433745)) (node (lf 100949364644899552838074382) (lf 1135009369001230394) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980517101) (lf 9002902895471056437256) (lf 16980517101) (lf 16980517101))) (node (node (lf 13892722831) (lf 3391835) (lf 1098993765584666706) (lf 13892722831)) (node (lf 135802102669479) (lf 9297996768450533867548) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691792317210438565960) (lf 119854821228628) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 112434676557187077582389300) (lf 828755793682972708) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3959660571) (lf 89620667195420) (lf 3959660571) (lf 3959660571)) (node (lf 11806208975238779568160) (lf 105565599039546) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 778331) (lf 129755190755364) (lf 778331) (lf 778331)) (node (lf 68727732019261) (lf 882796790993616934) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1581217) (lf 878300895061114926) (lf 1581217) (lf 1581217)) (node (lf 110514274869385) (lf 7084387492795500675124) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274535) (lf 1098987173548294214) (lf 7047274535) (lf 7047274535)) (node (lf 3162371) (lf 945857082320977976) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 286739) (lf 3293453) (lf 12348751928) (lf 286739)) (node (lf 56628540203047) (lf 1008908582051905594) (lf 56628540203047) (lf 56628540203047)) (node (lf 129206509478091) (lf 918833285667848244) (lf 129206509478091) (lf 129206509478091)) (node (lf 13282196222757368004680) (lf 115461539430482) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 5033271307) (lf 3522881) (lf 9002956971651933814852) (lf 5033271307)) (node (lf 133603213615283) (lf 7527136352371890192400) (lf 133603213615283) (lf 133603213615283)) (node (lf 133605361344659) (lf 918844280784126024) (lf 133605361344659) (lf 133605361344659)) (node (lf 16040714415) (lf 76971719819276) (lf 16040714415) (lf 16040714415))) (node (node (lf 1204243) (lf 3178857) (lf 1204243) (lf 1204243)) (node (lf 105565532897460) (lf 1008892084881096732) (lf 105565532897460) (lf 105565532897460)) (node (lf 9224371956933029675162) (lf 909832137216704520) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577781975) (lf 1062950674377408548) (lf 16577781975) (lf 16577781975))) (node (node (lf 10478164998020239958042) (lf 900827138327379996) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 97926681115941660810297348) (lf 13422461000) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942181) (lf 105015708975160) (lf 942181) (lf 942181)) (node (lf 139104664527069) (lf 107763548586026) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 7158066364012550996100) (lf 3178789) (lf 9003074058645175894072) (lf 7158066364012550996100)) (node (lf 10994736881380117200906) (lf 1008918477656555596) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 51132458688525) (lf 8265123228703135580212) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449960491) (lf 891787497707962376) (lf 7449960491) (lf 7449960491))) (node (node (lf 15944059559941) (lf 3162443) (lf 1044943972181147718) (lf 15944059559941)) (node (lf 64325524332597) (lf 105563585773596) (lf 64325524332597) (lf 64325524332597)) (node (lf 102762974726248130400632900) (lf 981894677983346760) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17248952553) (lf 9002839847275296391180) (lf 17248952553) (lf 17248952553))) (node (node (lf 1286277) (lf 3482023) (lf 1286277) (lf 1286277)) (node (lf 1126004372998013082) (lf 11677630510) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332555767837) (lf 882810539720867852) (lf 53332555767837) (lf 53332555767837)) (node (lf 66527500640313) (lf 1044943972181000228) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 221199) (lf 12483584058) (lf 221199) (lf 221199)) (node (lf 118211393167559) (lf 123159127523406) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990891) (lf 516156) (lf 1990891) (lf 1990891)) (node (lf 2105567) (lf 882803388063383602) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1543577607) (lf 3359023) (lf 14764703804) (lf 1543577607)) (node (lf 61026049810471) (lf 1135030264486920288) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886822541) (lf 8043681238323460374586) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930637) (lf 9127297032) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13758472325) (lf 3227987) (lf 14764703832) (lf 13758472325)) (node (lf 31339772698647) (lf 7600869292068403839004) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798001593970114710) (lf 9298167931624653324364) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315731) (lf 127552744914956) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429642887) (lf 3391869) (lf 14429642887) (lf 14429642887)) (node (lf 11658900736126696718364) (lf 131953475846196) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 139103053766813) (lf 108864469516324) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599019) (lf 1098999263142838308) (lf 16980599019) (lf 16980599019))) (node (node (lf 8191210140627507527822) (lf 14631067738) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57730333745223) (lf 131956428636256) (lf 57730333745223) (lf 57730333745223)) (node (lf 6778560549) (lf 107764958036036) (lf 6778560549) (lf 6778560549)) (node (lf 8658034785) (lf 120958225186866) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 40133315338245) (lf 3522871) (lf 108864805060676) (lf 40133315338245)) (node (lf 1974417) (lf 117657408552976) (lf 1974417) (lf 1974417)) (node (lf 999912930287337614) (lf 8265042170506912530496) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980484301) (lf 120955406614536) (lf 16980484301) (lf 16980484301))) (node (node (lf 13892706439) (lf 3244381) (lf 1062977062656868440) (lf 13892706439)) (node (lf 9076653869361651925142) (lf 8265006121918684200988) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691900407449987481672) (lf 138546787582036) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 112434676557187076642734132) (lf 93464394285092) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10537361555) (lf 878300893047848976) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705568800) (lf 123157785346106) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1827035) (lf 882798991828877354) (lf 1827035) (lf 1827035)) (node (lf 68727329366109) (lf 1098969576328626214) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 15101075617) (lf 918833285130903604) (lf 15101075617) (lf 15101075617)) (node (lf 110514207752328) (lf 9297996781644673400884) (lf 110514207752328) (lf 110514207752328)) (node (lf 16577798375) (lf 1062960575552520266) (lf 16577798375) (lf 16577798375)) (node (lf 3227907) (lf 1062950674377441336) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204357) (lf 3490065) (lf 134152767569976) (lf 1204357)) (node (lf 127005875364007) (lf 981890282822516800) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206375243915) (lf 8855355988668131672116) (lf 129206375243915) (lf 129206375243915)) (node (lf 132506789388489) (lf 120959097602136) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9597722763) (lf 3227973) (lf 1098986069003272260) (lf 9597722763)) (node (lf 8929061901273753084066) (lf 900799098364952592) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1089990970752647314) (lf 8855355999663247949896) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 70926084186217) (lf 91268860657676) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1237139) (lf 3309929) (lf 1237139) (lf 1237139)) (node (lf 32439015923739) (lf 9298140883638609985564) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555817045) (lf 945830694914506760) (lf 53332555817045) (lf 53332555817045)) (node (lf 66528440393833) (lf 120952453562404) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537361549) (lf 981874339434151964) (lf 10537361549) (lf 10537361549)) (node (lf 1026932878649893058) (lf 131954818023496) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 942187) (lf 12348809272) (lf 942187) (lf 942187)) (node (lf 1153060609606910172) (lf 11409227818) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 4630585349) (lf 3309861) (lf 107758045659196) (lf 4630585349)) (node (lf 12550758539) (lf 119859854393428) (lf 12550758539) (lf 12550758539)) (node (lf 59928551661581) (lf 837769594302578742) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846266603) (lf 7231889363602151653384) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887797112474035109892) (lf 3293515) (lf 13556711498) (lf 9887797112474035109892)) (node (lf 11363716797751741530148) (lf 10469670940) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 48934106587207) (lf 927853679062138956) (lf 48934106587207) (lf 48934106587207)) (node (lf 8255348851) (lf 1098955282677465100) (lf 8255348851) (lf 8255348851))) (node (node (lf 98966516678788) (lf 3195253) (lf 98966516678788) (lf 98966516678788)) (node (lf 68723839311931) (lf 11677925422) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718556749) (lf 9396019212) (lf 68725718556749) (lf 68725718556749)) (node (lf 113643749955258445145505848) (lf 14093533220) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 86441664369572614215221262) (lf 13087801408) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 118210990497927) (lf 14362001492) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990819) (lf 12818513980) (lf 1990819) (lf 1990819)) (node (lf 2056383) (lf 1062947375842558002) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4765048839) (lf 3506479) (lf 115454627168316) (lf 4765048839)) (node (lf 11745452199) (lf 6641530507245635469328) (lf 11745452199) (lf 11745452199)) (node (lf 1062962225558880396) (lf 9298077849736501100602) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13429788191944845590604) (lf 7305793433487435923464) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1140973579) (lf 3424597) (lf 127558113624156) (lf 1140973579)) (node (lf 65424633258023) (lf 9297969746852769595420) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287348809) (lf 113257751412814) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007157) (lf 9002956940865608237068) (lf 2007157) (lf 2007157))) (node (node (lf 12416376969) (lf 3539325) (lf 12416376969) (lf 12416376969)) (node (lf 516151) (lf 105565330604086) (lf 516151) (lf 516151)) (node (lf 139103053652125) (lf 516132) (lf 139103053652125) (lf 139103053652125)) (node (lf 16846315707) (lf 801731997163995174) (lf 16846315707) (lf 16846315707))) (node (node (lf 4362346513) (lf 15033172035) (lf 4362346513) (lf 4362346513)) (node (lf 48933166948361) (lf 138554572243056) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443613413) (lf 1098986074036666436) (lf 16443613413) (lf 16443613413)) (node (lf 8657838145) (lf 990889780731117618) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1188989884648439812) (lf 3359035) (lf 909834882774548548) (lf 1188989884648439812)) (node (lf 63225610018867) (lf 9664659472) (lf 63225610018867) (lf 63225610018867)) (node (lf 1728595) (lf 918839885153534016) (lf 1728595) (lf 1728595)) (node (lf 7584211047) (lf 945830694444744712) (lf 7584211047) (lf 7584211047))) (node (node (lf 9346855575561) (lf 3375457) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737953558581) (lf 7527172387765978988572) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608357357961290) (lf 9298240000213807661152) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1135041812513980596) (lf 11945787428) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12550627475) (lf 927831143100301328) (lf 12550627475) (lf 12550627475)) (node (lf 565315) (lf 109964048269376) (lf 565315) (lf 565315)) (node (lf 12987084341976450695256) (lf 1044940128319766570) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 114852675792889672658419804) (lf 111061815083046) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 352291) (lf 963877534721294388) (lf 352291) (lf 352291)) (node (lf 127556839309448) (lf 864790090139303988) (lf 127556839309448) (lf 127556839309448)) (node (lf 16040911015) (lf 720959) (lf 16040911015) (lf 16040911015)) (node (lf 3318163) (lf 7748515317645549535288) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 286725) (lf 3211529) (lf 9002893914660080746552) (lf 286725)) (node (lf 1315079680977813508) (lf 1135006073083625524) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 50033081278475) (lf 9298023803242437673012) (lf 50033081278475) (lf 50033081278475)) (node (lf 1908841) (lf 15570821224) (lf 1908841) (lf 1908841))) (node (node (lf 9731907717) (lf 3277117) (lf 13154058308) (lf 9731907717)) (node (lf 92487031319406406334308386) (lf 810727103401459728) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 102157552558725185994768402) (lf 1135012667535818816) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194343) (lf 1098953083654438920) (lf 16175194343) (lf 16175194343))) (node (node (lf 1224996691971784712) (lf 3514795) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 11511308769138242404404) (lf 918820091528314908) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 138003542139091) (lf 860280996443275272) (lf 138003542139091) (lf 138003542139091)) (node (lf 2023543) (lf 882806686598234148) (lf 2023543) (lf 2023543))) (node (node (lf 8043618171440365453450) (lf 1080953530431176720) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1630403) (lf 119859653066816) (lf 1630403) (lf 1630403)) (node (lf 140752589668572) (lf 891817741525762098) (lf 140752589668572) (lf 140752589668572)) (node (lf 114852675792886373586534460) (lf 1098969576328855590) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1335431) (lf 3473693) (lf 990893079266000952) (lf 1335431)) (node (lf 1035927981061849222) (lf 927851487487967304) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058123378647646346) (lf 963869282075836468) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131957033582792) (lf 1099005865245966440) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 13624270987) (lf 3211591) (lf 111063962566726) (lf 13624270987)) (node (lf 33538930286643) (lf 8855355968876922372112) (lf 33538930286643) (lf 33538930286643)) (node (lf 51132995625029) (lf 981894675970031688) (lf 51132995625029) (lf 51132995625029)) (node (lf 1657395039200723048) (lf 8560090967907697573900) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 14161207443) (lf 3260781) (lf 14161207443) (lf 14161207443)) (node (lf 102816351084699) (lf 98967723868206) (lf 102816351084699) (lf 102816351084699)) (node (lf 68725718605909) (lf 1044909887320743944) (lf 68725718605909) (lf 68725718605909)) (node (lf 66528440164409) (lf 945863679390810148) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 121506840682637) (lf 11678277678) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630279) (lf 117661435084876) (lf 1630279) (lf 1630279)) (node (lf 1990885) (lf 1044940129259290680) (lf 1990885) (lf 1990885)) (node (lf 1007735) (lf 990885382684606506) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1122437) (lf 3309863) (lf 1098987168514752572) (lf 1122437)) (node (lf 1400973) (lf 1008923975214694486) (lf 1400973) (lf 1400973)) (node (lf 130305886871749) (lf 7527136375461634375738) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250187) (lf 97865662087176) (lf 16846250187) (lf 16846250187))) (node (node (lf 112710479093899) (lf 3408207) (lf 945866978328461386) (lf 112710479093899)) (node (lf 16443154611) (lf 10469965852) (lf 16443154611) (lf 16443154611)) (node (lf 135804116164807) (lf 112158239785036) (lf 135804116164807) (lf 135804116164807)) (node (lf 7718199347) (lf 108861046964236) (lf 7718199347) (lf 7718199347))) (node (node (lf 1237139) (lf 3408249) (lf 1237139) (lf 1237139)) (node (lf 68723839311925) (lf 109963242962996) (lf 68723839311925) (lf 68723839311925)) (node (lf 105180088500219139439820828) (lf 93464864047140) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8389615675) (lf 16375513124) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269911) (lf 13690830915) (lf 1269911) (lf 1269911)) (node (lf 8486430125394151096454) (lf 123159664394326) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258181) (lf 891820491177246788) (lf 7047258181) (lf 7047258181)) (node (lf 9445859000902036996286) (lf 9002893911361545863218) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 11208351879) (lf 3326259) (lf 129749620555836) (lf 11208351879)) (node (lf 96218744414351) (lf 100065222246416) (lf 96218744414351) (lf 96218744414351)) (node (lf 12322848423038629232654) (lf 1008908579166224442) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 15906726093) (lf 9002893888271801679880) (lf 15906726093) (lf 15906726093))) (node (node (lf 9731956875) (lf 3277145) (lf 134156257230956) (lf 9731956875)) (node (lf 101717107957911) (lf 8264979100320919928860) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426865737) (lf 117655797940308) (lf 66526426865737) (lf 66526426865737)) (node (lf 66528305913909) (lf 91263491948580) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 101165808402568) (lf 3473791) (lf 101165808402568) (lf 101165808402568)) (node (lf 1564847) (lf 131953610063926) (lf 1564847) (lf 1564847)) (node (lf 1135028616763637916) (lf 12818513956) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2072701) (lf 101166210285606) (lf 2072701) (lf 2072701))) (node (node (lf 12953329821) (lf 16912449571) (lf 12953329821) (lf 12953329821)) (node (lf 12101532535098123534344) (lf 900815591039369262) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7449944167) (lf 990900782491205702) (lf 7449944167) (lf 7449944167)) (node (lf 17248952513) (lf 882806686598266936) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 548871) (lf 3178765) (lf 909828285704781880) (lf 548871)) (node (lf 10773348927598900822020) (lf 918836589504331834) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99740291233316286277107722) (lf 8265042163909842763828) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 108807751488355205487820872) (lf 15838576735) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1138699) (lf 3440961) (lf 134153572876356) (lf 1138699)) (node (lf 100617462112403) (lf 9297969740255699828752) (lf 100617462112403) (lf 100617462112403)) (node (lf 133605361377491) (lf 9298167925027583557696) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040943791) (lf 76969840771084) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731940489) (lf 3228003) (lf 9731940489) (lf 9731940489)) (node (lf 12416639157) (lf 9298077833243826683932) (lf 12416639157) (lf 12416639157)) (node (lf 138003407855819) (lf 882810539452432392) (lf 138003407855819) (lf 138003407855819)) (node (lf 7986667575) (lf 101160975794212) (lf 7986667575) (lf 7986667575))) (node (node (lf 51131384569869) (lf 10469531676) (lf 51131384569869) (lf 51131384569869)) (node (lf 46734412161093) (lf 138551351017536) (lf 46734412161093) (lf 46734412161093)) (node (lf 140752589668512) (lf 990896933328093234) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304224719085) (lf 828755795830571050) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1597579) (lf 3473695) (lf 8560280143281303289912) (lf 1597579)) (node (lf 10994520702000933650442) (lf 112163272949836) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 59928551710789) (lf 1135006070466052148) (lf 59928551710789) (lf 59928551710789)) (node (lf 8255283307) (lf 76974940848136) (lf 8255283307) (lf 8255283307))) (node (node (lf 7453250302387237781643) (lf 3342663) (lf 127556637229126) (lf 7453250302387237781643)) (node (lf 64325524299827) (lf 98966515908636) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672078421) (lf 1135017065582329928) (lf 64327672078421) (lf 64327672078421)) (node (lf 16175194345) (lf 7748461250260765179916) (lf 16175194345) (lf 16175194345))) (node (node (lf 1286291) (lf 3375473) (lf 1286291) (lf 1286291)) (node (lf 855786745484361882) (lf 109962840309806) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 68725718605853) (lf 860280996711710732) (lf 68725718605853) (lf 68725718605853)) (node (lf 66528306077753) (lf 1098986069003108388) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 270359) (lf 12080144436) (lf 270359) (lf 270359)) (node (lf 98531217785703672605851654) (lf 138552156323916) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990887) (lf 107764957872188) (lf 1990887) (lf 1990887)) (node (lf 2105595) (lf 7748461271151486107698) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1613957) (lf 3244331) (lf 1098989367538040892) (lf 1613957)) (node (lf 15839084684) (lf 1080987066810892384) (lf 15839084684) (lf 15839084684)) (node (lf 130305886871693) (lf 864793391090106426) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 828737104132898824) (lf 1941613) (lf 1941613))) (node (node (lf 112710479126669) (lf 3539279) (lf 120960372670546) (lf 112710479126669)) (node (lf 31339772796967) (lf 7084360458003596869660) (lf 31339772796967) (lf 31339772796967)) (node (lf 999917328870719638) (lf 8265123241897275113548) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16443662515) (lf 115458116829196) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159251) (lf 3187075) (lf 12282159251) (lf 12282159251)) (node (lf 11658900736126696767540) (lf 117659824472116) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 123709890977949) (lf 12818284580) (lf 123709890977949) (lf 123709890977949)) (node (lf 8255266875) (lf 127550328864804) (lf 8255266875) (lf 8255266875))) (node (node (lf 1237135) (lf 1597524) (lf 1237135) (lf 1237135)) (node (lf 48933166964805) (lf 123159932829786) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693605) (lf 13154115652) (lf 7315693605) (lf 7315693605)) (node (lf 8658067553) (lf 111062620389426) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13356032135) (lf 3359031) (lf 1098999263142838332) (lf 13356032135)) (node (lf 1974447) (lf 112159850332176) (lf 1974447) (lf 1974447)) (node (lf 131405532717255) (lf 7527172407557188288576) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175177933) (lf 111059801817096) (lf 16175177933) (lf 16175177933))) (node (node (lf 11745222795) (lf 3490139) (lf 9003074072938827055186) (lf 11745222795)) (node (lf 135801968418983) (lf 7379562406379015110684) (lf 135801968418983) (lf 135801968418983)) (node (lf 12691900407449987498068) (lf 1080987063388209236) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 112434676557187077582258228) (lf 93462515236900) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 6107144219) (lf 1335363) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705601592) (lf 109963645616186) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 778327) (lf 134153237332004) (lf 778327) (lf 778327)) (node (lf 70926889558125) (lf 11140562982) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1843361) (lf 837768497676632116) (lf 1843361) (lf 1843361)) (node (lf 128106595147913) (lf 7379535397975390371892) (lf 128106595147913) (lf 128106595147913)) (node (lf 7986798631) (lf 13557555274) (lf 7986798631) (lf 7986798631)) (node (lf 3187075) (lf 101160975827000) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326221) (lf 120958627840056) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 1080966176089964602) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 113813212455051) (lf 7896125296833490157620) (lf 113813212455051) (lf 113813212455051)) (node (lf 13282196226605860044872) (lf 115455096979538) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 2885804043) (lf 3547567) (lf 990899676335767620) (lf 2885804043)) (node (lf 102816619585683) (lf 7527172381168909221904) (lf 102816619585683) (lf 102816619585683)) (node (lf 1089990970954113218) (lf 7896125307828606435400) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8855513644349823500462) (lf 1098955282677268492) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3422740499) (lf 3211625) (lf 3422740499) (lf 3422740499)) (node (lf 1531963) (lf 85769960718364) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 12818907144) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16577781943) (lf 1098979471933243428) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663781805736280076) (lf 918823944650850332) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 97926681115943859833552900) (lf 117661166649416) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 827459) (lf 891817741928415288) (lf 827459) (lf 827459)) (node (lf 9445872513900345131228) (lf 882798991359115306) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1089541) (lf 3195173) (lf 909834881834975292) (lf 1089541)) (node (lf 12550791339) (lf 1080977171206242382) (lf 12550791339) (lf 12550791339)) (node (lf 59928551710733) (lf 9298140896832749518900) (lf 59928551710733) (lf 59928551710733)) (node (lf 8255266859) (lf 9127100424) (lf 8255266859) (lf 8255266859))) (node (node (lf 42333143965709) (lf 3195211) (lf 1098987168514900038) (lf 42333143965709)) (node (lf 64325255864357) (lf 109961632350236) (lf 64325255864357) (lf 64325255864357)) (node (lf 12544308438262711230546) (lf 1008916275747618888) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1153054011731837160) (lf 9395732492) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1482909) (lf 3506545) (lf 1482909) (lf 1482909)) (node (lf 9224227823600260169882) (lf 119858445107246) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725987057741) (lf 891817738975625228) (lf 68725987057741) (lf 68725987057741)) (node (lf 113643749955258445950943320) (lf 13556596772) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 188431) (lf 12885426211) (lf 188431) (lf 188431)) (node (lf 127007486189767) (lf 131955220676686) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925315) (lf 1564732) (lf 1925315) (lf 1925315)) (node (lf 2105535) (lf 11945869362) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2617319431) (lf 3408175) (lf 15570108476) (lf 2617319431)) (node (lf 11142328850567594852390) (lf 131952335061104) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130306960629901) (lf 8265042167208377647162) (lf 130306960629901) (lf 130306960629901)) (node (lf 13429788193594314408036) (lf 74772696760328) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13758603405) (lf 3277139) (lf 15570108504) (lf 13758603405)) (node (lf 65424767508519) (lf 810733700471226396) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348821) (lf 1080976068808933452) (lf 53332287348821) (lf 53332287348821)) (node (lf 16846315699) (lf 129751768203276) (lf 16846315699) (lf 16846315699))) (node (node (lf 14429905047) (lf 3416479) (lf 14429905047) (lf 14429905047)) (node (lf 1564735) (lf 12080578612) (lf 1564735) (lf 1564735)) (node (lf 139103322218701) (lf 108858027065380) (lf 139103322218701) (lf 139103322218701)) (node (lf 16980599003) (lf 1062977062656868388) (lf 16980599003) (lf 16980599003))) (node (node (lf 2214830097) (lf 14630469699) (lf 2214830097) (lf 2214830097)) (node (lf 48933166964745) (lf 15033368672) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906709733) (lf 107758515585092) (lf 15906709733) (lf 15906709733)) (node (lf 8658034753) (lf 127555295051826) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1188959098322862084) (lf 3211577) (lf 891820484265033796) (lf 1188959098322862084)) (node (lf 131954281660560) (lf 119856431841296) (lf 131954281660560) (lf 131954281660560)) (node (lf 1071978770998050958) (lf 900825486644019264) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9298240007368016167116) (lf 127552476479496) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13892968591) (lf 3277149) (lf 1099005860212703320) (lf 13892968591)) (node (lf 9076653869361651826838) (lf 8855301932278463594524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 8265123247394833252438) (lf 1794139) (lf 1794139)) (node (lf 139104664576181) (lf 1062942977795899428) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10537361547) (lf 837759150552727568) (lf 10537361547) (lf 10537361547)) (node (lf 12953526433) (lf 131953878499386) (lf 12953526433) (lf 12953526433)) (node (lf 1827031) (lf 891817740988891178) (lf 1827031) (lf 1827031)) (node (lf 68727329366077) (lf 107763280150566) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1335331) (lf 918841538447507508) (lf 1335331) (lf 1335331)) (node (lf 1044945627757707400) (lf 7379562419573154644020) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638257863) (lf 1098989372571549770) (lf 15638257863) (lf 15638257863)) (node (lf 3252619) (lf 1098979471933276216) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 3522833) (lf 945857082723811384) (lf 1335429)) (node (lf 127005338427527) (lf 1008911880586788928) (lf 127005338427527) (lf 127005338427527)) (node (lf 120410416439435) (lf 9298077846437966217268) (lf 120410416439435) (lf 120410416439435)) (node (lf 1080992019110461640) (lf 127556167467096) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10403029131) (lf 3260741) (lf 8707854102468317904964) (lf 10403029131)) (node (lf 8929043885775664726162) (lf 9298059812248247402512) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8929206034056095482002) (lf 918844283200045128) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13577380161132323242088) (lf 93467883945996) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1269907) (lf 3342697) (lf 1269907) (lf 1269907)) (node (lf 67623924949035) (lf 1008892086491807772) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555817037) (lf 105012487979016) (lf 53332555817037) (lf 53332555817037)) (node (lf 66528440393817) (lf 127550328635428) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 14832345243) (lf 1008895937198424092) (lf 14832345243) (lf 14832345243)) (node (lf 918844288368394372) (lf 13422755912) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 876611) (lf 945860937456959544) (lf 876611) (lf 876611)) (node (lf 1139548161054703836) (lf 120957688315946) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 2483134469) (lf 3326245) (lf 990899676335603772) (lf 2483134469)) (node (lf 15772115115) (lf 123156241842260) (lf 15772115115) (lf 15772115115)) (node (lf 59929625468941) (lf 7379562420672666271798) (lf 59929625468941) (lf 59929625468941)) (node (lf 15906726091) (lf 93467615510536) (lf 15906726091) (lf 15906726091))) (node (node (lf 9887797112474236461060) (lf 3342667) (lf 120959835799626) (lf 9887797112474236461060)) (node (lf 11363716799950764785700) (lf 117658213859356) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 103367511432038939215151174) (lf 927853681478058060) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7852679251) (lf 7453367388276404027404) (lf 7852679251) (lf 7852679251))) (node (node (lf 1237015) (lf 3277173) (lf 1237015) (lf 1237015)) (node (lf 33539064504349) (lf 138550143057966) (lf 33539064504349) (lf 33539064504349)) (node (lf 51132995575837) (lf 945860934504169484) (lf 51132995575837) (lf 51132995575837)) (node (lf 2056315) (lf 720932) (lf 2056315) (lf 2056315))) (node (node (lf 1319067) (lf 13422362659) (lf 1319067) (lf 1319067)) (node (lf 127007083520135) (lf 15033172052) (lf 127007083520135) (lf 127007083520135)) (node (lf 8929278100447367282850) (lf 120959097602108) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2023663) (lf 1098976173398392882) (lf 2023663) (lf 2023663)))) (node (node (node (lf 9597689991) (lf 3522863) (lf 990907372917112892) (lf 9597689991)) (node (lf 11745452175) (lf 7379400270195359711248) (lf 11745452175) (lf 11745452175)) (node (lf 1062970472097464460) (lf 963872580610719802) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 13429788193594314358860) (lf 107761266884616) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 1140973575) (lf 3408215) (lf 129757136912476) (lf 1140973575)) (node (lf 93696104730989123407855654) (lf 7379517370382741323804) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526963769431) (lf 8265123242996786741326) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528306159701) (lf 990868890010189836) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1319049) (lf 3359103) (lf 1319049) (lf 1319049)) (node (lf 516143) (lf 109963377180726) (lf 516143) (lf 516143)) (node (lf 1135030266232520908) (lf 1564708) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 16846250203) (lf 7231925408891845099558) (lf 16846250203) (lf 16846250203))) (node (node (lf 6509830161) (lf 16107462768) (lf 6509830161) (lf 6509830161)) (node (lf 57729259970569) (lf 16912449656) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906676933) (lf 909835989198389318) (lf 15906676933) (lf 15906676933)) (node (lf 17249050865) (lf 1044932977064869938) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1188989885118226436) (lf 3391803) (lf 8117477227315245695044) (lf 1188989885118226436)) (node (lf 63225878454323) (lf 138548129792016) (lf 63225878454323) (lf 63225878454323)) (node (lf 50033618231379) (lf 9298077853035035983936) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584211023) (lf 9002956938666584981512) (lf 7584211023) (lf 7584211023))) (node (node (lf 18143082815497) (lf 3408225) (lf 18143082815497) (lf 18143082815497)) (node (lf 66524279136309) (lf 900805693018800156) (lf 66524279136309) (lf 66524279136309)) (node (lf 104575551798932480008470554) (lf 1135030259722158176) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 138554908754100) (lf 97862440861732) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 14698111123) (lf 981874338628845584) (lf 14698111123) (lf 14698111123)) (node (lf 581699) (lf 112163071557696) (lf 581699) (lf 581699)) (node (lf 12986944728738600517664) (lf 1098983323848310826) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 114852675792889672658419772) (lf 11140792358) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 417827) (lf 981891933230809140) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 7896071253637961613364) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 1564760) (lf 16577781959) (lf 16577781959)) (node (lf 3350935) (lf 882806687940509752) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p36201 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x461e8ca908d230e41ea8cad195086210bc76b5195a18610f476451939cbe39e42178e6ea3230d841bd518f8bb218828c6c1b50209462e3ab85550f3946260b78502a30f10dc2178ec0a30b1a0435344778af203dc23b51838146109a8c0ce5f1cf210f4717517fa2fe423421d8ed6a2ff10e421f8ec0a2fb3b4c86f843d211145ee2b581e122ee160c8bcc893120b241c482517783c20dd28bac14b03da0c440b351738ea205cc191517186c61d848b7c6850f8d45b62ba83630ec61f1a8b5c6d9025a0a7a8b4c6c90e0145562d091550cb908362e4820ca2cf17c402e83b0a2cb082c8b1c07b22c320dc403c951100d457e02c807ca2bb062427b87670acd456e3ac87c6a2b3249441c51578fee22628aac921129e242a104c1f90411083e0fc803f041d454e3188658a2a307e48a7c2b9041d452e3198658a2771ddc32d513587261974899c89d124b2514492513185721ddc37947f98ff224fc379512f8e32055c17a512d83f2083a45ac8b5129e2262892c02300360232880c8b5129e20d279dc15f02b20752778c5bb0b4e358e22983a4917b1b5c3b182a090971c640ab84d0909301341d048038eae14523fec5730b1d110e1c484428cbf17e4175806b044d196e32f85930cb51fbe0b0815b03a9110e32580ad084906e63b08330818f16643094007800e00148964075823e04740ea4009801244bc89d803b1de20e1401b83a50076177c7a240098372038403a80e301f6036c89780c7227600ec0048003088610ac2248f370c62103445e87fd10a2452c8a044778d2a11da221c385006e1fbc6b18d5f22821e848a584431dd11fbe01b80d90056200c8a0914b1e32212c3f788491e7d0e7e1c2839e909324ec48a85c30eee1cb430a859b21fe0a9437640c7a2760e1401b80c7224a0e923d0c19d034603140ea811d2201031e1c2803b006e3d0c6b18d5f0f423ba41008f3b033a068c06388489e772adc5568abb07d6099423c47a18bb60e1401b8f3b22651e7e3cf87af0f41440610080d9006a06740d19100a21308141639108a25b1b0414451218af211da424d11503a91ffe3ff88489e77002400380010be2085c1d78847115b23ec4564ef7a26a212a777c7ad0d4e257c460c961125d22964a788b4909b0e141d24443909a110a3fbc7ef1149110e00380010bda085a0dcc0e101c603ec0da81b1007a00ec01c80370012001c0018189225e44ec0dc8ef101b2028405187f71dde18e411988510ffa22f420684110a5a064c2218827126a2302778c4551e893bbe1268f3a8fef093477b41b9a27644bc07080e3007600240038003037210ac2248f370c62103445e87fd10a21fda0dcd13b007606e4401c0371e8e06ee1c29130837300ec8978189006e03ec06c80a1014606e431986311de106e689780e10076001c00181b90fde212c3fb41b983761ddc8978189006e03ec06c802b225a170c03a89151276454489780e10076001c00181b90fef08cc8a041b9a25a170c01b80fb225e06240dd877712421cb432e80d9014601d40da81b1007600e442787f7121e06e44af88031042064c2198f38837744bc0c4803701f60364050802b225a038403a81b5036200ec01c81911042200c4af8eef0c66452c0dd86bd929e212a0ddc037000e000c0dd872d0372243c3fb884f04663bd20ddc93b122a170c30a859b0bce17a4890914e8373248448a85c30e3a06e432b86130bce44820dcc71d0e52170c0dd81b90012001c34d86090f5a1af42d051518c2a166c8a7c6ed054a04f28a6c8a7116d452e00380030c6608ca8a4c14d03a921ee3ff887a91af1fe446b5147801200048a2c5eb075d245e22883a48fe71fcc48b51438c2a166c375512d81c2038c01d912f227645041c2912f007600dc0048007000644941268f450c6608cc42887fd117a0e9487e842b2259449601d912490cb1fe443248a78fe6229a8a0c2471de544fe45c894511a944f61c283a2a27700f401d8f24a27344a442851378cba22d489ac94f1241210e4a88842a2673cc41f583a2a26317841d2512f807600e4749512d881a3cda895c121027944a63fe88bc909b210c4a8884ca24f1f4c39d51258bb63d0a420c94f1081218e4319123928a213a890c1bb03721dbc3b487aca23f048c09e511d9206446e49a881aa23305440aa8034a22f054c0a78034a22b05240a38034a2271d5c0bd8514a22301bc113437386b20dca400c6810fb215b407081df0b0623f44818803100223ac40d89330a06041421b86a4a21f029412f82448e0b0b0c090829e8dff1c142d386fe96d3443c18182fd16d1443e5c682ff16b9443621c8e74a2130484367829ea20b07040e381aaa023078c0a58166a00b05dc0bd84269ff34014808843d1ff1401621b843120091ed63db87b5033e06940ea4fbf840200a42d882289f67070c0e481aa9df340c415c8f109cd70f441ef83db1cd5082e0fc820a9d7b3be47df8fb29d47441475182a705663bf2751cfb705523c62747cea31d1e0ac475e4fbfa2123c841548fbe9e071edc3d7823d06693be677c82b5054e0acc781510b8f6e1ebc0bc8332a2130aac15b8efaa20f13e45194fb3a20e3be67d982af05723be27d9cf17055a3eca883cf051f520ac47fb51059f5a3c2c1568feaa207019c880c06b03a943f602690fca1ff012c09e50fd88920e9287dc1e106e1) (ReplayFast.packedGroup 6 0x239243bc95110ed242e4a7890a8fdb253c3f648d1929e23423d6c9670f59258e4b587ac92bf258c3d6491392d21eb2488c9650f5924364af87ac8b4324342d0490b92161682419c9130b4120c648885a0837b20c40de482f905e06f2416c83303791fee41681bc802f1fec00b47f58fea005a3f8c7f1002d1fb63f680169047076c2b5858311fe255c411921ca29f07e42e5914ea49f013c426432386b60c8a192c35b064914062b68500897f15bc25f44c18ade1302262c56f0989130e2b784c288cf15c4233446d8ae211b2235c57108d5102e1c0840a881f0e04207440987021022245c383091516062b585808afb15ac2be457f8ad615fa48bc385122d200e2ba8802a4530784914521586c648521d1c38507450dee1b0837aa3eb08048fa4d63870a358a8eec57723b947f610191fca3db0d8c8f651fb871647ea926c31310a9492e0ef91c4a4931f748bb51d78c72475a10fc0f3043d127e36c849ea3070e248c152478b9e083a45ec205117945ce1ad9172a32f0e248cb516786fe459a778c04d1de121261c2884883730d8c0dc51138aaa444a134c36704d111ee2bc847aa1fb0e2487e43a1870a0e82288c5750a210e761c2839c88530e2421444238712108a210c38908411c16102870488eb15e423a44738af211ca23cc57908f10bce1b282f285ef0d9417b42f986ca0be224bc38b092d0cde1b1833686630d8c198432f86c60cba113c201044d088e100822284530804114510f8406443a14dc20505350a7e102829e89330e2c24c4221840208821e4c387079113562bb84d489a715dc26944d18aee1342178c36505e10bd61b282f485470814151429d840a0a72150c20505410916101824487970e1c1e543c7870e0f1a1e1c38707850f161c383c4884b0e2421244278712109a24ec38b093913362bb84cc899f15dc26745198aea146228ac5750a29144e2ba85128a2f15d428b5005871240122c4c5730b11161e2b985868b1b15cc2c6522f870e48ba425c577109545ae102916aa25f0d94897465f8402197a922c04f0375490e0339198844b180c1125241824601d48ee91b2a47f16bc37e4871929621c291ec237065d48ee0b183fca4730e5491bc8a1128148d6033922b2331245e2ef8916a46707bc0b348038306200a918c06300de0fe2917c06f0c060f2a916c2050eb21d4c151522b81e603bc01a439586fa0e52914c56b0fba1602781c1811e05489e19d9222a44b1d5c2aa879a89370e2c24d52238a6a4802910c14d2405487e0ec833b243b05b40ca521b8306039c0ea482182da15bc90b847f11d623b44b089571042237c0ca81af098148662eb8624a39b076c8e6482b912e20aa900c1e12401485e0b9875108fe140290ac759066116162b58584a427139426d8bc6874701241d152118bf21892342c6870d0a16fa907c36502960bc2906c56b0faa472c39b920b920225264a58948a41315ac0ed85350b01481e2fc862089371b6424d52058fbe19b43cc52038aee1c541dd84d2893704b424d52018ad61f742c0917906e547fe0b7847f09fd47f61c4864b0b7d162e2b981ef0fc2162a6b1c04d1ac50cce1b1833290a7222442943a5888a0e928fdc123093947e68fc84a709423ca28fccf49095a3c9a8fbc181066947d60318226a3e718042fe87c6a3e308dc198428983fe0a22631cb1718c60cec64251ef8716048c24d51ed8eb20cca62dcc7d161a0cec62d516f8fbe45ba1bdc7e306f547ae1c5849aa3d317ac02c861500fa479e48e880b91f6202a8f2c14b05ed230610085f9044521561b081ed06f51ffe46088548d87038412d45ef8bde1b0c16e85a104321ffc489433586c60cd28f1c3630eb20cd28f0c179035542d63e586e30f0141de2e386149dcb07f4049822e9d971a4c34785be89e312f42784ec583fa024c11a4ec39d8642641ec90769d870f7c1e990b49d7f3afc7628ec3085e3b92762cebf1d9610b47624ecd87be171c1ca4ecb88663afe7668ecb08723afa8efc7cd0f0147760a684d0a13f10d4218909ea3b701048ea51d986c61b2c3678330a3af07f404d8234a3ab17341cb48a191f622828e9c1bf038e059a8e8c6b50d5e1f1a8e7c2050292049411385af053d1d962d685af0ec9473647f895710460652888c6032221087e3de87bb043e09a28e5c4e50b01243e1b087e903ea0dea427c7e90b1921163f1879c9037077c3ec856b0d020d7c070831711fa240c4b08935105a21544af881b1266472412d8105020e1a94353822b0bda015c04980390c66170c11a8851109e23ec4a287fb121e211400b85a10432050438681bd0f5a05a439f8334a3931a041af80e104b1471e3e88370a38b15ac3ec85828f43035c06680c50f42019c01a51c38b9600ec8a851c18b961ddc32e458f8fd2163a8dfc269014e03dc21251bd813608ca430c94f10c1163e2b981f50b1d46ee0f591b981da044a8dbd1b7211a174487351b78b961734847449f825a127a170c35d05c101e601e839300f2201c44d517786b245da8dac03d072546ce1c3806901ee0f2a7c5c1fd03fe3e2a112c20100de099411251b1a10e10f476851af911646b64b08854a35707140e98112a35315ac2c18193234f23fc8d2c9571045468e0f691a1829a059a8cfc8c1118946763aa87530b7d466e3218696a3330804112519781461092888c2012221)) (q (ReplayFast.packedGroup 6 0x4dd64158196a6e720a4440485790fe215a95dc16d0e8e4aec0cb53718a76208a9b7c27905e94db60e48516a6d711ac23485eb1062103a9b4c17106454d9e05c9365902e228a9b1c61526c31fcc44d40839f6606ac0418112a6bf1ef43ce52f383d24bca041c04701064caa9aec761047e0cd2986c36326194d6e023923500694d6692c8580a6af01241cf529b8eae4a6a9aac7e50b0d4d4e88883faa6a30614199534f8fc249529a6c5a50b6a1c0214bc23d052d4d2e4708900a693176438053478456093a9a2c8ed11fd4d0e0f181aaa6830dcc0cb933f9052224a94cc7e125314cf60718104a67708dc12753398f3a17843a98700a66f4b7c1ca53358caa48322adc7e10ab54cce1ff8476a66301cc1fb532f84360a5e14b8034a65b08dc8f152f582da4bd2995c17502ee00d297ac34325e94ca60bd81aaa64f1b348f7532591da231a991c92f0d494c860bc91e2a63f1784380480182e61d44400531d8f621ee43ce531b902e24aa98cc0d70cea47840d5879d02ee1d5498bc245049d4c563e8833d25854c4e38887c6a6231004987c68308d14c363ae83330da71b4c3e3530b8d060962984c1e723c14c1e30a93058fe620da894c893120a1612418d12910614c0e3248244a6031d8419a52ff8eae15343ce520d81c21a0490652ab86924aaa97ed2f7239b0d0c8e652fb81c2041297cc7bf04d14bde29d87cf0b054b561a492d4a5eb1d1c19252f38fca16328a4c57722914bc63e892ef86e61e0c976c93f111922ce4598902a56f04d495b52eb91c2130a974c1e124a149d693a86a4a4b71f6492d924aa5cf1fcc49152e587fe11a2971c04d073d4afe3ed92bea5c306d496152df907e228a96ed11d0b094b6e3a884010a054b6611d864ca22f445c17b52d781ca11aa96ac1d90a764942969c7630a314b4633485bea59f032c0618034a59b1c3c0a284c2a39b05b429d91cca597052c17a52818cfe4a02964c0e308d60f6435352c781c24b0a962c04b01b14b0e1b9928902094b0634092bfa51a4af649c86a4a5771e0c415c82b12b94ae60b98502a56f04bc01a52b5852e0bc2959c5f92563018c8cc518da31a065a957c5f923314ab62ef839ca5571f441b952a98fca4952953c17b0a2d4a9633f8468a547180c1e452a18392044a94fc1ef0b114a760b78194898b1294262529b8826145a94cc5570b0d4a5e2e79247252b456432e528583b64a12949c41308ed4a460c287630a2d4a3e1da84748d531efc26946a38d521e94351528d83b24a2e3ed8372a5132074449455b8ab649ca943c7dd06e54a1692591a7032d4a0e482885ca4a31f74928528181c611a293fc5d90c4949f649986a6a4f719d40688462a4f3065c8d38582a4ef1d5c28b4939912a24e293ad2690b0949ce0f4858ca4e348d4046526f82de1d14936c47f0a0149ae2c19269920a24da933c68304b549962fc91f4a4c7041c8ff86a6a4c3235c44f525f8e8a140292ec1cf02cd496e3c19259927e23fa92bd24b223a041a92ac1ef0ff9494e0f487fca4a30dcc920c893120a160a91ec46308ba104c2b1523580be01840ea4017802e20c290dc5d70c41485e0de8912a41b041435291ff903e24e28f8c5d7240d47a634486b6a3cb0ed426951db81c6041a8eac7cf0a7616028e7c8831211472e09686d90541471e00c8025027946fe3c085cb0f05206e1b1881aa37b0d9c92047a180961e82410c529104144d61be9134a28717148a148018a3e20028dac4e5241946a61b291e48bdf07ec2f7518987b247a28bec1db235101e61be8078a2f70e248df5165807645928b7c201246945462b691fea28b1f548e551318ba644c287dc35922f5427e8bf917c9d9b0d8c91e496b8aea486a4b4c56d242d259e21b909e92cb10f48ed4961807a3b324abc75522dd0e961c483a48d870d7c361495586ce47c2427c573109d25460a591ce929f0d648e3494b86fa47524a2c37d236924d631c91bc920f15b48c448fb86fe4512477c5d322a108360fc820c850b07fc142420783f2081a1bac35906e909661af8258846307f4118423583fa08d2119c1fd046510461c084108b0715ac2c143ab86fe0eaa1d8c37f07610b8e1ae82e2843307ec10c421783f6085a12dc35f04b510361c0840c85bf0d7416f425786be095a117c1fd045d0a2e0ff828a850f07fc143489786b243ea1b8c35906e10dbe1ac836e86db0d641b6439386fa0e4a1c8c37d07210e5e1be839689130e0c24443ad86fe0eb21d7c37f075d0ece1bf83b2890b0e0c242448d87061232243c383090d13fe2b684fe8a0715b428144698ae211a227ec56d09f920b644b882c912b225c44a4883912e220a43ac89710e9217e44b885e903f225c40f41bd920e06f2414c9071051230e48388c2919b241c4664889920e23ba40ec907103920fe444883e902f222440b480d91122032433c88910cd005e47d801691d323ec474481591f62052499c9351265232e49a88ca916724d4459485b926a216a46ec94b11b921b64a5886c91c3252c47048b1929622c249fc95712a923b64ab88ec91b7255c46d487f92ae21fa435c95710d524364b0890c8ff725843fd48eb92c223aa462c961118921f64b0887c90df2584437492d925a24fa47bc92d11ed239e49688e6910f24b44434879925a21e247ac94511e922e64a288b89027251440948e592a2) (q (ReplayFast.packedGroup 6 0xec1ec8dbb80b24f7a6c7c5b50df9360e152947f1b1e354c6c182ad1b5d363e152947f1b1e35246dd94851a9936fe2ee94571aaa4ffc6828059007a35ac1e885eb03a21f042698d6728e61e546b484ad072a22643fb83b1097a4c9c6b24dbb854e353a6c7c2a5290e363415682a91b1e17746df8dbaa8e70d941b394830e0536ee02194571b8236c41e88dbd27fe3434a39839509461c0c3668dba9b7f010ca2b87951b8236c46df83d11b7a12b41ca94731b274ffc6864d8fa90a36b26c6d47f28ae364ca3a8d910086082c1e885dd107a22841ca87010dfe1b343ca8d8d094e363aa43c2a528fe0ac415b8d81290b0d941b08314a90320dc3f9940e9a130d8c1b28367290a088213ec36306ca0d9c13e8e071a125204a42c0250546520e2d78222a9030d941b382209a13515c1b283671b06361c6a482210086018c684946fa8de082aa3fc36306ca0d9c14e829b0b5e0094114547b86c60d946ee94231b0551d61b183651b0e508c6f648fb91f6371c691c3d9187523eea2b828187a20f7c13f427da8ae0d8c1b2836703fe23ec6ec8deb1ad638941be93ff1a4a0f4c1408d41087a251444c88a3107e491c13e82210446008c2d685e5048a242c3198d7c8503515c6f583d300b2010c1b283671a4637cc111836306ce16b42f282811afa02841224d23a8ae1f140e9836506ce088c2d68479232d346e2d685e5232e11941d74d07812602e247dd47528f623ec61dd3ff1a1d23ee47d93ff1a5123ee61d8d1b28ce23ec3198d0691f730ec68d947f0d8e23ea68dd3ff1a2923ee021945706ca0d9c110822327fe23ec01185ad1a26346c3fb842707a2226428283930872348aa3fcc3b06fa51f40ff85a1114e23eea2b836506ce088411193ff00a2008c2d68d131a2a10941e8846511f530ee021837d28fa07fc2178631187609f4419883f041551f6a2b836506ce17942f5822900c6344a61dc42f0086515c896883d11420e4c1e8827fa7fe344a13ec36306ca09fc13e8c3a9a0f4ffc683547ba8ea51de9ff8d04850318cc1be81ff06c60d94217809b0726226448587ed05060a0461d5475a8ea51daa3cd3ef072551dea2b8de0a8eb51c46af546f807a51baa39c03b27dd51c601d820b28df0f6402c946d907a51ae405807ca8d30164402807ca8cf0d8c1b394658c9602b412254599ae20d941b394590b46088aa31c6c72791518670e8d70a8bf00744265459a8b235c2a2ed1610415516e2b880e5037951661b28367109a0064110545786ca0d9c70fc60300de08a26d1cda328ae38843978e1ea8af1cd43988e269b47368c6d3872d1b5938761b283671181369670e8e230e623692a2ac3ed0745514e01180d8a80b0e5ca0288a2a67f4cfc0ca54518bb6493aa27c095289b20f440a80bca897172402184a307b64cdc89654498bd60eaaa23c5052305511603283c8a887026c31c840ea883025405e4c6586760d24632543f8bc2358aa1ec83b125a1bb2a1dc455109950e636686faa86f176c1ce543586c60d94a19c12d0db20a8aa18c63f0ced50be1f88049074150b6026884ca857249432b541ba83602e2a14c003000a08d4431828aa84f24bc35354258d02095c42f8962a8471b3c14e4bf586762fd298dd31b0179508604980bca83f0c64a0ec6331d89506e4098838a83306a487f54178f2a1bfa566cacf159a0cf456e54158bbe11441ce541387b217ac02c83b0a82317841d1540f87a217ac83b540d8bee0f22a05c6f1281324b441d540387e2500aa03c6f11287250ca02c83f2259500e2ed83a2a8031b348fd53ff86ca0d9c9fec06304414fee34086a4a7f30d1c4a753f786b61d1c48653f5a7ea2fdc19e8beea7eb0d041a38c44a7e71f6c961c1dd25854fc644a8962a7df4b7c10553ed89261352369c6d70da54fae3a38782a7d307bc0a6858d0f62134a9f3c70909c21cda987c0e5261d4f96053809d08b94e2e0ef80e3271616129f1c3db20ed4f8601d85d3056e4f7e03e93dda2c244b29edc1850ec614529bfc7cf26fd4f6607380e900694f5e043808100694a269448374909f05b43a3832283eb07d442753d58cea1e729e9c71705f14f463e785210b054f3e0f987fca67b077c99e53cd83be16129e5c53b032d4aee2a192baa79320fc41953c78a762f129e2c5d50729496692c8786a5770d0c95d48279266209a9e1c52f0a5233ca9e0c70b05c54efe3068bd4a77b18345ef53bb82ae1352865c7090e7541fe75f896720fe10f486553b98256049c0ea53b78a6e14e428f8b1ca76b14dc29c853116314ece3a2852723bd4ec61b1817903a94ebe0bc8334a75b05ec20c8516a7571a549d4c0f708f14e9e15293851d794e9619293a390fe22329b1d363072546be8d78258a50f078494353a18ea24ae29cfc17923d94e763678700a66b05bc2948194a647075c3e680b7266918a648693228c4f189c2d18628a31b075c40e882923194bde05b81d725ee4e6e88e8104a73305e49965397846e0cd29c6d38d02fe0a6a9cac5dd0df94e4e02b8218a71b45ac9c6829ca723076c97b538f8e8a1e0a9c6c6d70a294e2e23493899196240a9c3c2f10e260a829c2c12105354e0e0ab84d2a7030534269537f8b0249643c0537787160e2428952eb88264dda464d2eb11914df60a2870f242d4dee15082f4a6f305fc0ea53778f5e1ecc28b81c92241) (ReplayFast.packedGroup 6 0x25326ddc44d288d20ce1458867106536be3eb873b129a22541ba4d978fae0dd26c6c5a50b6a1bea6c4c0e11b07077498a4d79868631224a1c9431abd35c64208216928709e44a185d50ba651ec1638ddc9a7f16bc2d386249a6b007401580d89a1f0d8c1b286cf058a0a724a1cd0f286a0d8c1b291091a6e4e1435c82a5128634d46e88209107624b46d78ddd049a376c89884a51ba9346e13a862292870d941b19385054a010c4a1804306ca0d8c9c282a51a6e169c2d79109286a35c46a08d3f1a8a12ac68d4d7186ca0d8c9c282c3054a34dc2d385af221250d46b88d791b0636246ca87311b79362635c804311de44c441e88a1072a0f342d385af049a18947124d838086389c68dd12d107a228468d83949af350d41b291091ae2010c1b19385054a34dc2da86b90f7a072c896883d11420e5c378842b1b8a35e428a8e23230610b46fb4d7983520d8c1b08c629ae335c470d84a31c4135c625884ab1c29347e02b807c9a370f343124d0fa86a0d8c1b28dcd0086442469b93850d720a94161820d107624b46fc8e111b3612ac39786f085030d9c1b08276822f0a046b8836506ce362408b8d1700c608a42d78d36822f347c7068d5f1b0617246b882811b1251fc1528209106a1fdc6cb88370fe620f4450880b0d7a515c6f085eb1af207e408b83d900b2343c3098615075e01ec6e687d30cfe111c68d89351bdd35e668f8e0d049235e268fc64f0f8a1edca3086b7022e35c49ff8d8d1a3d36c61048d93a2b21962691c3d922bd0a0608b82811a4611543e287b728c21adc6c6c36706c2361a691cd23022e35c49ff91ab06ce0d843378276850337346c68d5f1b06172414093ef1a1d0a066c68d5f1b0617246b88281225a0ab46c942819abe360c2e48117085635c4a2b883d11420a041c94d8d9b1a35c26cbcd5f008637346af803f022e115469d4d8da7fe357c01d8d169b0f034413b4d83a8c2381a687cd5f0076045c2158d0f072535de31986311afa519c6f94d53863250a2697cd2f28ce34e2692c5eb0c25348e6b8946127fe347e3e287b706ce0d848d586b704ed214642888152841344e1b38361235609da687d4611ae2515c1ef83d31bd5342e36691ea822f35c470e81169a07010c01e8d04987716d412248fb807a23ea48ec03d072623ee4518403901a01f21abc80b22bd045ea2c811704fb09f42e485c71aa509f66ec85d51ad5045ea2c8d7104fa360c48e811727fe515c6f58dd91a4a0f4c02c804306ca0d9c11082231a12008c2d685e51b220d8c1b382451afa44b46e0883506321af43fb91d7075e37cc232842484ff16b433b41179ae2516448e81f904fe09f46c188fb18760df4021912d106a20f441b8861101622843f98d0b07be25144b08d0f1a2641dc309871d0e521b7c485867b22be0bec6b8945706ae340c2018d77058618dc6c38db112c60c6443a828b050e045c1714d1386ca0d9c2f282229a1f0f7ca2b836506ce343c2f285eb0452365c02893e09a1f0f7c83b872f1b35342e13e8d83123a4ffca2b8d131a16347a61dcd7128b2343c61d912c9a1f35c4a2b94591b8e17ac41b87f31a1e348c3094d0f906e1fcc6b8945728b2371c2f58d0f1a461852687c83d101635c4a2b8dc70c1a4ffc6878bef8076457a47dcd7128b2515c47d8bee9ad3247c6b3c83f04112fbe6b89459123a2fbc6b48d0f0076359a6b4d3ff1ae1359e6b89459123a09f46c18209107a202ca2b915f1b8d359608d87ec9aab177437d85b50ced30ee01d8c3a97df35c4a2c891d04fe09f46c19457008644b441e883b1142221c1ca83931aaa37b42018d77058e2fbc6c38db11bce0c6429f853d06a535566b8945904fa360c48e8043225a20f4405915f27fe345a69bc36306ca34b609082a29a374fec3ff86c2923b515c6a98d6b1aaa0f4448e88af101a4ffc682803d22bd247613e827f1aa6360c6b5891d28ae355468d8d691a6e35345f78d2d1add34dea2b8d551aa635ac1e893ff059235bc6b383f909621cb46564d1ba8ae35541e88d8d1a3635bc2598395113e24b46968d4d058635246a786c10ef21bca696c72f281d346e6c694571aaa0f4468d88a3101a4ffc8af8d04923b515c6aa8d6b07a2245448e87f7114234dc6b48d1b1ade12cc1ca83910082451c2168d2d08ca356431f91969a37515c6aa836506ce3efc10085dd1b1a0e541c984a7085a10ec6b28d591a5a1b34091863f0146012c2df803500a2346a6c6c03d28ed34de6b5891d114234dc6b78bef8bba2fba69bc37d1a6e2584a3b4d378962359a5f7c36506ce1e54a4186fa84ff09f46c1827f17de36fc6a94bef9ad635bc5ab872d1acd09fe13e8d8328ae09fc5f78deb1bda515c5ab872d1bc92fbe1b2836706c251cc5f78e2704424ffc18a80511a4a369c1e993e097df52145f74d1f808652048964d0b8e5a347a5f7c3d100862d5c9ff8dbb1a561cbc685427f84fa360ca3a827f17de0f4c02c804327bd2fbe03986dd1b1a010c6c194571bd60f7c896883d11420e4c2018d7728ae36c41b1831907f22fba201c24b28ce34dc2188dde84ff515ca3e840304fd51f69ff8d24880751d41e8947d00860df42ee81f90f7a072c1b28367225a20d441e87f711420e4c37f87010f2a16bc35c85b50d9a08a4485851500a2008c03183af084e100c68a5475a8ae371ca39cdd91876)))) (q (q (ReplayFast.packedGroup 6 0x103a0ccc199035a066a716c7bb0f6638b29b8c7cf26e155360008392aa9714642b1554997160c045b3554780d6089aaa2d1cb05f1018603084d4a95b1f54a5655438aa21e5aaa0cf3f1e4a0f7471b553f80de4662a9cc06b2a7154d671b95351e493a0e38594809cd73a0c7358e62aa7b39b474483d11ccd20964368824aa7744441fa5167a266252a456c847115a459aa9cc2eb044d54de1e78f30aa6b0f4c79848b391661612a99c7f7076154c60ed94acaa5f1c2c39d552d82420a7aa95d22922f2225aa56c4e9295a161205fc70b0e7902ee05f8003017554a69058584aa4f2524498469f920624cc34f5525824a0a7aa8fc065078d51fea3f8392a727169c2d182e52726009415147a184021e82419c38310654d862e393609b63173c6d84dd98d8e3762997c205265d44d62e69134aa371c44a8d53e381264f8aa5dc041297552063e59480a797076c9e552c18fb64b02963c1dd258d4dc61a09370a2f70d9c8bd54f98962547aa7bd4f929ed53ce09494f2a9d3077ca7453798baa4de2a6ec52329b9548e01f820aa9430104a50515b86c6456aa3ec5ed28f936fe2e68dbea8b70d7ca2d53c38a464f0a988c0e526214b6e0b992daa5f7077497d525183be4942937c52924dd45462949150a28b15ac8a24a238baa288a6fcc0431bf14fb638893ec909f0d0c42753ad8aa64eb2955c1d925554a6e2a8929aa49b07bc8d0496586fa25924b0c37d12c124d60fe8934912f1f7444b51138fc649322bac5752225288e0218392943317ac2f68f7a9347288ca918a190676268aa91c33d06922642511ca0b14460d0c4c954c38b8e530aa90c0930c6608caa8fc5d107ba0e52a8ec505084d546e2de85bb223200d41de84d2aa3301d409e408383ca020aa8bc0470bc20fb489e53838e324e0aa8ac5f30bea1f1aa89c6cf058a1c02a14c5f9285150be2ed942e9093176c424525b8a76496aa40c4e529010b8638582e0aa2308dc4a052f38a9e4bcaa87c583271211aaa86c17b0a29542e0f48588aa1301b41e255078c8610a2a82c5fb078d540e03481d488cf038c233550183ca03a40ea4e5d9cba5404a7c83d921155406a7b8e5e9cbb5404a7b8e5caa0353e483a54ff87a23cc2a7ed0b307a24392a7dc5ed042d53e61ef83d3215d53de73b83d11cd1219608b8da71afa364418c82cf10c953d65a98b4709c62d32a79c1cd039653c636982a08af315e407681d4a9b7137ca6d48f591ea2352a77c27b057553b632580ad0aba155421352c98cfe038c4498891103a233449992c9020d1a3634685bea9d7152c20992eb0b1a06fc0e185170f764482a74c0e12736492a87dc7dd21f5539e071867f08d5539636786faa80b02ac2868426a6f3010ca02496b83d625ac9eb857526f1538e0f39190a9c319fca4854dd82de5372a6fc1db032953760ed8196a9b71f54865545f8932169ca2f54d9858a0a7a5decbbd09be2efa37ec6cf0df9520ea418b14a9af00041ca54d5807652f2a69c2e506295346022810f0119533e172829f004a4e4aa36c03b28d95176a2e807ca99b210440253efa7de0e529efc05727bd532e026913c9067046c3638832a7c7063c05e460f8ca2183a9b0c3db27c64d841c954c98d7e45528b2c05722c9531e058824ea98b205441e820a9bbf0cfc6ef5365872e4d9405e54c387be2512a60c189293952fe2f68057042d23ee1ef88faa97b17241054dc58d9e0b1c6e254bb88620f6c1c954b983c21f741ba91792451120e3f68483121552de4668468a5bb038c0ef92dd020d52d609082a0a9670974114448b89f2122aa58c31923ad52be3678121058e0a82a1dc04d0bbe50eaa56d20b0e7952ae217863111aa235c45c889f081e000c4a554a98c6210cc27c84088ff31fe444f54a788aa4912a52c4512947177c92754a188620e5a676c4df19d9527e056864b085152763b38562a9370394985549983b6525ea478582a35f13b4472889aa2ef1f748bb80e50d0646baa4ac7db0cfe0774a49d27d06e952463ec924b291f49a4353548d8fb60dba93ed27d1121522e976878080ff517403f54898246126224fc38b093d521e31f8420a90b01941e253418f9e1e1a970c543016e075c3e6834925c24d02a41cb190a422c4a4a0c763030a0cd2003c5d11276250443088a1000e0e52977c7d10e8a4bba951c06f254552062b585330dc24514905873aa2b71f7c8ad547fa6c2184aa3ec3db0b8e51ee39a8614a54306fc950547780ba085aa3ac5f7078d51ce3df86b6a8c31d5c28854598c7e1092a2bc6eb0caa183aa23c64b084d50a612e9198a7ff025421b80b8a777157c0bd8568881b0254318840ca73b17ac1ec8059075d4e4e1728226a62b1d643cc51478bda4e4a206c437081944de0a684cea0ef10f41c94fbf8f721ec4716c6f90f31388e38c93ba9c430f0c1e5806507f9385604a8631086e44dc2064df9807e00ec7164de1847a06041974dd982360ab41458dd9225921964328595041220d435e88611bc12196143942910ca20ec1034def858e4e726f6c5d50086082a6f5d261072d379e3668de58a0a47ea6f0c287050a167400882349bbf0d0c3794ddd8baa010c8964ddb8fae0dc44a6873a9bb3218441a4dd5885e350a6e8c1d92681371e0ec87db2681122e08d86c7091537163ca93949b7f10bc318865c9b7b0044145494d912a) (ReplayFast.packedGroup 6 0x9c412380cd04da1e64b1885b72c7a030ab19c33b2c65030e06180cb02220b2484d5641a44e2dbaaa4d54917b558fe5c48ac306762dd2b1ec9cd13b6278c27289cd13b626e44c692271369525e3ec9496ab9b573427084e9178d58ee5cf9213172955d63d993cea3373fec72683df2031458e5ca8b9b0a6a2ada877cb9f172a13945cd4e3faaea38fa875ce5520ae0f7c81c50998b86173484c50a580ae173c01d9163225911be237919aa13744540b34e7f894612c473f5093a1d6426c85284a5212543ae87584a3096243ba875d0f9095643aab02c6bf0dd91b6636c96049ef7016402b8f7a891f0e2c2478ecaac731be42f156378f761ecc3cc8e2d0dee1a32afbc7d9291d56e6afb95b8a4fb1f6c93e928cac6b148c66055b983d656e4089563382da3742b18c7bb0f6625042b0879c98ab05bc0b68c54ac5f4ee424c562daaca1834a47562b8c1a1a9ab14c7db06e9589e2ea947885bf1c2c16f56258fb61a92ab1d56324d349a43515129a252492293ac7d924e9588e0f087dd0b0a45e494346a18fb61a84b10c9392515587e0e081cf022512fe38484beab0f0e1c1c283f495cf561c19e834915cd561e634833b1641536e11b93aea5eb1d140b7852f0a01473e34991cf0dee582a8e7c7bb0f661e6471686f71d9531b69c891cf25e92bae636833d06922baa636cb25067631b29b9c1ef0f661ff237ec5dd0df94cd6218900c9ff317ec7fc5173867e45cc9b99334a6ff05a4ac352798faa137ca9494daa103071c0e780af22291f0e3e287c30c8a091445980a503a906ce17081b3064541fe0ef92789d7f1b84272853326fd259e75f907f12ce10fc21d9080988f0d046235279816e14e493c487f90fe213a02ec05d04314f563dd87b30aba4f52b0ed2030b7d2bee19f834115f521ce42d8872ac37011406c53f98dc61f2c0ee830327f258664a690caac2f4064396901cac2b4054b09d0db0e5e435ab08c1e10b09583e29a9558ac1b19d4422560b8c76582633885be8efb24fc3be48978fba225ab03c7bb2bc619b47168684ac0b04b424e5535aa6a0adc84790b307a639eaae2c28d2b8a0ccab01c3d3216d580684390d9085e42f2affc01f005a0362afec3b900e1514e00c9452abf70f4469255f9867e3112464c53b1191579637b8291059522ce05495e487cf22cc1f355f78b6616e434b55f58fae0dc22dbc3870b6d2bd657a8c4b0686323aaf9cfdb055a3d1aaf8cf191f6e0ac482d55ef9d72412c218903cabdb0cf457147978e021e5aaf5c6cf053d16de1c485b72bd303b423a4c8b8faa1f5c64555e79ce642ac1ec90d6abcb19141224c919ce6421c1e990aa989b39cc84383df21ad2bde6488af706863132af1c6f72409564eace959295db0ce41a2834715d9578601182449913173c03f4c4186063102639cc731912138426d8c70abbf175cad255dd8a8614bc66755db868a0d1c59245b78b6216daaecc6430849575e04f809d03a9575600c801b01f1574e00c813caba301a41e355cf8a722e92ae6cbd709ba2f2aae5d2692ac5322663b84d9190931ce6448c7309ce3202ae4c1310069571e14691ed2b8b071c17a55c383820bd2412c16d0dce53bc4128190ab830d1499a55bf9c420fca988d3112b7b233444955bb804e0f1aadcc13102724f62adbc121283156d60ec834506e156661879598ab4325042b05559860655624a7c1d90692253c4a695a0ab6716bc2da8696a6a30a549a855b185ea0bcc0a991989103220419145b78b6e1a5a419c1ff106556be0b6833f032956b61468332ab57080410282f292a7254c3c055a98ade49bc3a288ed12bd569e2f98620ab4b17cc30f468d8d221a32ad1c295066556863e586e10e75567e9c0951f249956761c583870999566e102838b0db216faaccc2912595565e3a881730a01565679a83d31e55564e88c84d2ab231b34380558f82f61272ac6c33d0e8e562e3708780912f07841a28896ab131b9c3718bc4aa631f54a98558788fa1462ab5c4d32ad61332ac2d1eb0a31560e65d8caf0dce3042ac0ccd90dce307aabfd0d7210e0f4485552dba5b64c9498843a981ca05141d4482b8e8a05bc3c0882b032955f63748b56a6b31b8c3708b4c91934d649f543a987521c3c464557ba03240241e88ffaa54f155495355798faa1612abbc28d225d55d67d083df1f2955ce0ab82f8a6834d649a052598faa1b8c92c44c1828a130292cc53b27220d2c92c55718faa2f6aab7ce2f1daa0f7c76048ad915a51da725ce3b0562392aab6c7cf0a661602464c8c908d554ae29d83492a5555ae0a8849ca9fb53f48475569851a47b23f8c8070fe1559e28b851102fe47aaaaec60d03c2557244bc539112d49063ee8897a482225aab2c7d90b09558e3ec857c9cd73b0c7354f2387be0f6479155619c6e3c941ef8f42a7bb4f7403b555d89d25572aafc043072d553eaa78e78aabb1f6434f858480ff00ec03f4ff9876a1a5a759c6bd1d893aae7fc8eb31d5210bc755555b8ed22432aacc3452a55555e0c2817d0939555601d94d507b201648b1555382ae0bda6b8cd71106955464a487389f3712ac7cd5479808651e2a15d42b1071553e84683d32161040688e8100a8ef17c4a3b54c5919a11aa9c7cffb1c9a0f4c804537583b20d244a75101807e531468340bb807e531405d41ad82de4dd49c7419ba202)) (q (ReplayFast.packedGroup 6 0x5b5eb6b85beae4b0edc3488478a6db11cc23a87bb26d94b4e0c292d28ebf1d6c3af85beae47013c89e57218bea1c442df571f84ba54fab8ec7750cb55c3e2b8856d2e1d5c6e024884c99bb1cb466e57198d5a1f1ab8bc03f11dd10462b8856d013618e42084cdf8ae215b42b7856b19ee0ed466f57158fc24f3a479d70311e65c22b89c4712ba136a669381631b515c4670a86e9248d5c3e45487f711722264205800307255c062b8856d2e015c262b6856b2e1123d62b6856f0d7e12122a2c56d0ade1afc254854511ea12122a2c56d0ad61dd42548544ae1b028c01a570b813e3cea930c56d0ade12ac35f926112955c263ba8544a4c34984242570791ce22aab82c09d01464482b81c5710ada18c420454498ae215bca245701812a102a479c8a511e55bfe0918034ac3b0e141cc961cadfb1f948f447ed80b20eb20b8c6c70919026635e8099046a05c43f642898d8e0a22b7dc55d2d595be6284849d09321c449c056f78c62103ab7ac03900f5559641f94d491f7015c47d534b8cfe14d4a4c44c3aaca4d2c26155958eee172c32b4c2d81ca30b2920c1e124814b4633192d0a88f02b4a23510380de5bd2791d103045138ee71d8f232b295bd630183c69c7738ec71983d11c695bce38a84d2ab0716b42d28624995b560cabe8c0b0dc632b2a03c5d3280d55f6370957cade31b5436887c6addf1c443e386d509a9331e6648c150dc6331ab76c5f9044d45ce13d9172add71b2c36487c6ac3307743eb961906e95ba6099813b2455499e0729266adcf07bc3f0912f109616342a686d8adcb4694446836ca253078489456098cca5822b71c67f0d494a260ee9288adc3407c81684ab1ffd498e0ee80e30fb619fc93151e5876a47940e78478a5134a2408356df8fb24f32b6ec3b527555b6e3e993cd1202240c4a489330e6e5b663d586a6adaf00b42134495892a1462b6ac04d2da7176c89e56d18c7e10a2b57d6af17295b3e2ff87c6ad9b545430f47978b4a16d43cb56c7ab125b1ab15d3f52c555b2e2ef913cac074274b018e86ad9304d40978367245607540bb92b68f2f1d543cb56c796ae2f0c3748bdead8b18345aa56c3840209a2b60c2a11d794be697c82f8ad7f129481041e983d215642c456bd8d024c3ab5bc1dd06e54f9e30686812d6e4f9ab15cc7906723162964c1dd0fb64b241b947ff8d02096c3ff930f8fa658aa616c683261e30b412d56bba5120412addc5b32b755ae6046805f00ca11e2b5bd5270d4d5ad61e196b3879201a489056b180ca0232b57cbc30c1a2f02b56c6750f3d5aae099813b27b15aa6027839ead43191c21054e38626538ab4dc7bb0f5e1adab45c61b0c3a4672b16c7d32c5955160ab9383109654fcaa2567f83da0deab1ec36904ed58de3ab8a76a43f0cec1b788931052487ab05c023084d4af60a582f8985b233442e4c218fb64af41b74a87985a2ff45439495184152663ec9498a16f43dc1ec90b6aa0b0cf45594e2d870e5a6a591cb6f156e0cec5be4af5956a2e3c1a18b6c95cf0cf45914ac195ce2bd22dbcbcf17b214bc56141f18a6a2b02061c7b30f7e5a2cb3f80c303e20204716969d2c160e8cb50826d04ea4f3c2db96372a0a58f2b53d66f2c764052b1bd6372c1759fc71680c3010e19d41d0866d2d165a7404081f10f661efc9e7826d049259e42db91a92c1658f69c0963d2cde5734abf563d8f7e4e04b4e90152af658eab05c7bf0cca38b42fd83c923ba566c09b82cb242a1bdcb1e960aad4b3fec1ed9018a977171ca5d51f7847a47dab29c5d52ca5322e3e98c8aabc71d4caf153518ec64d4296bc68325ad53e601e94f8ad47173ca9155998e265662953c757254d554e38c9552aa7f180ca9f53ed82a24fb29d6c75f2759120e1c18482a84b0d7ca1253198aba4c62b4ec7bb0f6617ccaef969d0f3101860328060ad431eec3d987bf25960b1c3cc569fa35259bab4ec6f90c4957deafb9564ab9b5734b1d55df8d56577ab4dc5fb0b7d5a6680d8ead087a3feab4bc7d50b015a568998390ad2710ec7565637818658dc08796918406093ab47cab916e20cec5bf568d8c861082b45c16301855a26857907507aa422ab43d08708763b42b42c0652a0942be1e783db215d5a0e76890bd0862421ab40c5f30d2d59fe04580c2acfb12bc256908ea8130824a0486f4acf7177c1d1567980c65942b3bc42d1d9159d629a8529179d030e13a80c2ace70c045b1567183e646e2adccb151602139c58f45fd8bfa088a935c7d924d61a925adcb5b06762ac2061c0c304da56e2b37cb7d173e0c045af565bacb658a2adcc5b7237656e2b36c28d2429590eb218b8aacd72af419d8b72acd32df487d8b9aaccf2eb45bf830116c159965bf90fb17514a2eb2d928aacc72e245b2830117ad597e0f0965eacc32e240ec8ac2acbf076c55a565d87be0f4c85c565b92725892b2cc3191bb1200e40194589583147456041f183e20dea8b0d161040d4cde6ee85d500864cda7a5c4a31e95595e2e88f58a5bf377496f8a22acab1e64a1f879caca717342e38f56a14317242e785d5214159462fe9198ac9f3d142178f369c5b19c4716564d8aa2061ab25c6c10de5592649696478d7e1bcab22c5d70c45590e5bb833b1589030e0688275018555d637c9574ac631eec3d987991c5a55d637b8684818709343dd87b32aea) (q (ReplayFast.packedGroup 6 0xbe1c497b30856270c017802101b2022c1c490bd07125ecc0668995070e57a4513840104e22834829833b137960161c29086af1300ec2e78d930415561e318842f0cb1270e1c283871922270a179c28d05e60bc43dc97889387561c4e150c787120e2c21684a7218d455e8ab83948be3173432c9133128901762f8805cb0071ee43cc52db8a3e4b6ac00c387071257a2bffc0e12ffb077c082539b83be4e6c2c157fb83be49aa9a2c0d708b549be29d81db0f9e135c93793450b0128ae0f6831106f528361c4838b141a4b4c51557f9837e4642bfbc1df24e95fd60f3837aafe73ecc13457f187120e2ca3052a58cfe49d2483d2a5264a241abf7c28d0595467e0718431087a4a948cf96e2ac5b13a4b1657ed870e0e2c89b5763870a0e1cbb183f2afd71a541c3838901ee11eabf4c385071643a484b84ab21e54dde0bd9376949b14f42928a4cafcf1a2423952378ba248dabf2c2b91dfd254e3a2926f0f961b844758952afc7195493557e183c64ec25fac34915992bb65668aed17e95f7e2a08b0a87cf077c1f357dda1de5f6c5eb84e7177d5f6e27484e317855f6680e8f470566416a2dbc4e909c632120f8c1f10b6d143e3e3850f0dd55f5e3c9878d0f8d5f562748c2aafa7511417b552baa562adaa22c5ff0e325112be8c311241d5f3e1889552af9b2dbc0d98ba0af970cf49f54b138a3e14e42988b129beb10f42188df4af9302ac21456858a6e14c45e243e5871e0f9231ec6892d0918ee31d863d0f8d5f1e2998baea7df17549f757c58d9a1c0abe1c2b7056641a2635c6730cce16fa57bcb5309ca2d32554caa9154613945524ae988ee5d72573caf715ce2ba41a48c6a95cf0cec573412daae604b442550a1885e4032796c0a5014e1932795d0a12ca63cb42e18f2aa7df010c9f757c19e9e1cbc7a956c983c65b2298ac36701de02ac0ea4c51869631425e5c4e509ae2f2a7fec7e326293b767fe84a5200d3b6e76e8edb09563b8abdfc7f32ea548e691c86f2af7b1ec417c4493870e0eec0a884d1092616fabddc5c70bda51fabdccf130e5a3c5abd9d7b321795ede535830114cd5ed65c4830116c95ece2188ed09b7b0c646de8234af63112ca1857af8f2a5d0abd6c23704d114060b78500af57076c2918582aaf3077cabc57a988fa4772bd3c14b2a8d55ce38c9572af4b141436c485190a250723b0c23f0ec20cdaa3dc5ed28f55d76bae922e802b10f400a8fc0af47191c28584269fa30ccca3246ebade21272307c50b2d411226286819f0ac1005600a842b2d510056bd18437087e10ac1e68fd51f9e493c92294510b82169c7ed8fd71bca3f447e984bd0bd60dfc39684a50d7e122400a800d076222ac3fb88a7125a24542d0860f0dd55e8e215843f086e5aa4bd185c3079a3f547e7924f248a169c7ed8fd31dfa1cb4b51883b106e24b43f986190caa450c2528de51fa15e8e7eb83eb1f91515e35f940689131afc2f585cb097a1cb424488d311a21fcc49d9456af431784381579f8d9a5e76282849cad8f0a94b63579b8a6a43eabccc1d7016e4832bcbc33b25193bde32e8ef723ad5e560b68343032d06b629781ac8a03076c29191c5268a14026c7c5a51b1d2b862f083cd07392b365668aed15f62b82bc9c0d703555e46a0f82ad0d7a20d492352e59126233433f80e325ca038c4498891103a24cc08296e30162193c22f4fa984f63ea2989c57726255e3e36982a2af1b3af45ab578b8b4e19dab7fc2632331042602396fe8207040c0d88108adb31f4c4478891129224ccb6c873caf13071c19948db8b0212e446d88feaf0f1f440b7852f1ba15e1607193f2af07147c20085038b064d1428153a586764a340b693a4ab471d74ad157818eb22112bbfd269249506ce1a081b2aefb05ec2aa918b049a06aabbdc55d0f3d5de61869552a91f1a043ec948f2dbd5dd62d685b5054256c29acd35916b15606bba8ed8998f331cabe95808513046c14457778b920822bbad08f087a439abb9d08b087a438abb8c63f084d5dbe7569335a66a3feab68c45b2da2118ab99d73305955db636c94010595595e2e39656aed72eb43068baaaed310f47a24edd894612c476e57678bae19dcbb2c5ad0b4a1882bb1c5b10b521882bb0c5b30b561882bafc5a307915b0e10196c2aebb212c888575ba70654fcaa9575986060d1c37182baaeaf176c2fb83eb0c495d562e78d932d455d4e2f68612aea30d8c1b282c305351a0e0239519033e3cea1d4c68307515d3eb048798ae9b18cc32e54ef960e332429d8cc2a6cf4d9c4a252378956528491b9646a6831f3c9a054798bbe50c26b8c449009a0362437c5d507ba51e2434cd71041506ce17f827b0e8e1b8c0d9886929dd06ce437887d036545e6b6f91792c51237e47688deae97079406681aaae9317dc1e15729ae8217842c481bf28725ca2ba0c7e12e815ca628a87af0b0d060e0c19728ae1b0114b86574783e61622afac78125da57d2ba2c4732e4e4482ba1c5dd0ced5d062a685868d971b2c366950cae770614969849b2e755cfe4269186ae7b0614b9dc76306655ce64ae8373912a0dcab9bc5f728895c6e1f9971b07f55cd6490914aae6716ac2de86faae6317841ce572f8bb21bea8c1c44d23055cb636691dcae575bac36686c903a213428f2c7b30f624792b94c17f00695c9e0e484710a31) (ReplayFast.packedGroup 6 0x272218fc9a7132a038c18f89a7003e27bc19d833d0cfe27a44c6840108d2233c462881f11fa24bc4f8933d249628a421f89c493e30804101855d27aa035cbf9440187fe4a9c4ea8401138a157406b867508bd27be13789de863f0c7c4d34995a8ae27224bcc8911266224c466881d0a3619fcbc292c9132a4b948ed94e70d4e10fc03983a70c0e0fec512431f92f226d200fc01f13b50b7618e82db863e0b6c16e9216939b1394ab6499b81c64a224c3c67f2cb525f64c38a4912fa267a4c3c987133a14744cd49878a4614d451d497d8a5228fa014c1dd2c51007e00f897d01ae081492a87af040608044d387b304d2072419b87e90fc200a24bec20524aa1ebc1018201134e1ecc13481c9066e1fa43f0801f12fa00a64d1802892fb15647d94029840a49543d782030402269c3d9826903920cdc3f487e10f9226344e689e90a8200a44dc8541251a223449f89e32b1a26d24bcc20504060cbc19881c90f765b0a014c9a3134e007c137842b1442268452c8029142d00b62a58428803f269c4e2826f04d609b4a2b82050b5616e4101801f0c9e19dc90a855b005a25f44c680b7130e25e44bb867f06764afa4bec97d016e2662016c64f040a080c2d585b90cee48544ef8973137226344da833b27e5007e135826d28ae007c05895ff27f2156c0168987146e288450b8a5901c6360a016c02d026e57fa381c1cf04d100b6aff8205040200b44f787031d7a06a40ad92732f7a0c524f7c9f1140e0cf44f7402da8ae00b2acec2f90629007ea2b801e805b27244b989b92096524a00fc5b9005a10942d5801ea92707744ca53f383ba4fcc06d928b0cf25b0aa45c33d2d6d007e00f973ea8af03dc34a96c2920f100448351bfa53257fa014c74702da1f440ec92ab2c664bc4445888d10fa24fc19291bf00525482a22c0d70cde5a427ddd06f1e3a0ac47dd47038b7a16ac38153f9840a080c01753e78a724ba2883c675220d2fd60c28bf4a79308141019214a7471a3c13447878fae4a22060c02103d604d495b93d90182044a3c2c7870f461e129bbc7b90f625fe419953458d2a576299fca7d14ea137c53c529d8432166c14340078d82001c378521d8cfe292a909c1a92253028c9624bbda4262ef282fd4452351412e4e289df0caa27a2734c7d129160dba648cc9120be412c1e78e68a20f035cb4850c78d62461a84ac347161d418600f80310279417e72f904b87ae0f7483a5025807a44d2807c4af095a128484a4edd8a52150429a8cf89bd70d0c6034d1bac36093a5fac20504061d8c19b4aed8a761e0a52ac5190a261d5c2b44a538042073c07880f50212059a526ca4d068e0d1458c4a4d985e0d2456b4a4b8fb6524a522c5d70ced290e2e883949483077c9064a3d8a6243ea51cc7dd225128ce29a95ae90ef21dc41b4a3186924802517c7cf0b0128b637383032c3128a633f9624944f1d0c3a085a08afb1f542be4a238eb24812506d03f0956417a4b4c7b90f3523c621890c48fe31fc403e43738fae25a41b988f094133b6c7604a038c1645524ffc347026e2d5a4fec4ab21a527ee3e993e693f30d0c90e44d9865e0cc40df87af2321008626c80208efb1df447f49d38eb21e6a4cac67f2515136626c97ed132a274a26cd2a92ec65fb426c89d293db3b7425884a320490e163638384939f1f4494449c38fb61a9a26cc9c309b2138452149c39452136c51649bda0c2128c8214995932a135c26d8a52932b290c26f8a4093130c4c487498586221c124c0c03f28ad25d699f96b690c702dca7445b183b24a722d4c7450fa21e02245c0950c7208d2216d3a3109d07360e687c6870f010c2ea842d1bd6122a1c2c11b06320a2c43191d682035924493402f82f20cba014c6bd2e6900860178385070e55fc01783cd138600a42d485b1004204022ddc2b31bb90e2e2b7856d09190e261ae83590609040668d808c806707e42e78631279244b2017c02f1e7e0e2c019838913da435406693770202147c2988a3c82034ddc08089851302156c2958988820304049bb85bb149a25d40fa9273137a1ec4ace8a43148a4fe451c497594aa14ac52545bba6ee156c5258525139d04069bb80b113fe03344ba81010a56147c504855b140504064ca89c300e616ec2d48385212e040499b8a032fd2156c38149ed871206a4019410183be04042bf499581c626544fc97eb13d90e261c5838507125a0a27ccbf515d90e2e79f802f070a13e481e8a231146227441f8925071627ec1c4904b070a40f42dd85a90e061d9c6df867520cd27ee1c2903d1bba270c83482b702c63fba1c5c385207a288c44e8925071641744fd9069095628ba4fdc5bb0b521c0c1c5905d0712412c1c2903d0ece36fc833879520c65fc488349f78b1e158a4cac0e101ca25d4c0089f889f313e4019c02f0066008409e44f99e7e270c1c28389132a13e483e8a23114620fc6ee82b302c6403a4cac9c3070a0e2c8488a23114620fc6ee82b302c6407a27ccf3f005e13e44ca89f70aa627ec4ff847f2fda27f24cac2b3057226544e185bb0b520e240b197ed145e40b4518870308fe4a9c5194995938616ec2d4855d0e06058c81644f9870a0e249bb899509f24d14519499593860e1484b8a23114620fc6ee82b302c6409a017d805054a0e2479f93371bba20f44508a23218e5ecc01781a921a9))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2c12a82db04a6258c0d7887505c10b6e2b689d484ab1d444ea42538e161f4c00f80e10d020d7c1028963121a207c49789c527f6005408241978fb2290209fc19712e604fcb8a805a83ef1f8497f419781f6065c0fb422d803e094413b41f7827e016c00f8251040609dc33691bf049d065e2009060827f0814101805b242a04fc2f78197142a26544cf419783ee17bc0cb813f040a080c02d9215142e268419f822c83ef17bc1388203003e07dc12780b104a653a44b942538bde09c4101824f2bfe016c28d897d2c1907de3ec801f0d021a842f78369027e016c327867524d6094c0fb8997031e4832129c6a1003e1a04327926b0a7226320cbc13f040a080c02d92150f06263419d89b4827f04fc4d982050406016c90a8197136908b68898a0483ef286c138897a832f08047b789c9003e08b44ed86a10ad6016c3b3835f040a07dc12a8253042a065c77d82db13721f74943888b05ba27c40b68321085619d44b6890d1f7a1c342e7915485bb4a1c445887d003e085402d83230e960b7433a89a285bb1f741028efb00b61d9c0fb8203049e3ef405885cf131a25bcb19853922a90b6e350856b04e6277c3ec82dc832f007c12982550ad60d7c18e82db0fba065c3c1c27313711a860f081df03b6264c1388970832f1f543ec8a56827f080c00f89790f06287c4cf8197130609d452786810fb604fc058824f0c9e4afa09fc13f146a0814101805b242a2854b19853f147d065e3c18979143e267c09f8a35040a080c02d9215142a272400f820101f602dcaff8e9b049e09543368a4f0d425e5a09fc205040255cc523856f03b2080c02d9215142a05b400f8675049e02c4068898301c204fc44996b70fae294209fc05b003e0d7c1028201105206f40cb813f13d11e0e4bc82050406016c90a878302d228044f88675049e02c40689287112620744bb899112e205cc99e899d253626624bbc169040a080c02d921502da05bc4bb8a13267a4a6c50849f1840a080c02d921513e2283c0b689969403282c0b6899293e327c40b6898c93e30814101805b242a26449f38a0a8f07080400f89c90f06094c7b7478392f20814101805b242a1e0c4c88a0b0fba4f9c5078675049e02c452c8dd10fbe27c23c1c9790f0527c602d851b0f3a25f63ab897c8f07016c4dc89f104ea1e0c4d149f193721f74b2f898d0ad6016c00f835f04a20814100820304ee4a1c3368893049e06f4058813f2c6627a617c851b263927262f782730bde016c00f898d13b6277c13886810fb225cc8e4885d235a2414497924b2f561a9428d89d50c9e1d5c4224995867e444c50045ef9372256c2f7833b131917be4ad89db03c24a1c44988290bde26544d1c98d27ce27124cac78300b517be101805b0cda093c05885ef1319256e102820300b648544da47838cea2962350c8911266224c40e801f040658944d392fa88d30ce43504325864611a419246a185fa3ea2236c6511215016e5108995003e016c23689b913d226d44ad827514b21d1c4ef864f258227a44ca89b91392276c3c181e125e111b602d8a21132a007c1288277288a11b22f7c16d032111b64ca89a3137227a44da898d144a28ec236405b932a26e45108995003e09442d585b90406016c13b8677049e03344d1904b20b1016e510805b04ea080c4f489b512b627144b987d12916223449f85ef049e193cbe584351d6d17be4b9801f01624b1a02dca21132a016c2f789b912b627a44da86a1139316ac2dc820304ea2634066824f03d219da350c995003e094413b898d0e8e1f44a2292f313aa25cc4e296b70a56224c44492b88bdf28842f786a112b727a419e89b48bdf17bc350c995137117be4f4899500b61a84446893f0bde1e0e00f8251131a276c29b89f1138a0794a2282768d434a1c4ed45ef8fa2016c510801f040617bc3c1864f049e02c49748a15133e03346c489828bdf1d1c9748a1480b7288402d816d1369016e4ca8a210312268c4f4805b0bde224c4ad92ab143e1a848d288ff27211a861018a0b143e1d1c3e793cb134e2bb22f7c905132a28840c489a313d2016c2f79391143d17be41485ef142a14eca6f45ef944a11b629d8541147d016e4f48995144206244d18a49003e25bc4dc89b513be1f440ec92ab0e8e05b434093a5144a224c445888d045a150c29788cd235a21f449f89c513aa213ca758a591392193c2b880e528b611b493386a10efe4fdc02d85c50bdd296600f82510406361c1274a49932a06244d189b5132a26e451dc7e5144a146c2c34a25a556223449f87d102da080cbe589a71ba128864f4820504060cbc0bc8995144a288251bc041284128a63638d531bb128964dc8349131928864ca820504060cbc0bc83310e7e2fd44dc89d5131a07642979787134e4bc24cac271132907060e09190940f035c4f7c1e726512656139858f13b6007c101897313be27a40ef8681132a26d44f7898d03ce27c4a7489a724d527c628d85210a6e27544e2817b2f2527be3a38203068614ec0b6925b250a269e32794c6932b25bc00f820503ee080c017881b272226324bcc20504025f42234c22d0bdd1006102831322265cca18fc30f040a0804907401f934e007c136897285bb0d74102820104063edc7c882dd1edd007e00f89a704d626e200fc01f03be269ca2b87dd13de0c7c974928712f2) (ReplayFast.packedGroup 6 0x4ec6025815902be4a249d880d9033a47caa22c0ab084d4fe62eb97b0a7e75a24abf53e7a36654fa9efc98302254f661b2814b03a94f5e4a086d8a79704c409c82e081d707ac07581d4a77326e4ac941c1851a07029dbd1fd0c8211729d8c05b2512012c4bf80d88b1b1f842a6858ca6ef0b240b351bf8a8246fa3c2c6e10a821e129adc5d52abd4d0e4be932f85c209a2995c06b00ce0752994d429049d4c56aa9849aa61b490c0ce81d4a61702a40ea52ff8b9e08222b9cb6916822d5c1808b44866f15cc19b4a178ae6285a27ec57309f928fe2b98a3ea5e715cc98a463b8ae618ea287c5730a1d1bae2b986eaa5a315ccbf052cf8ae65f5a010c57300414b1e2b9978ea58315ccb8546838ae61a0a95fc5732c5d4ae62b996eea56f15cca78528d8ae65b32944c5732bad49ce2b996f0a4e315ccb754f238ae63c8a92bc57324e1490e2b995189e7715cc79d52398ae6540291ac5732a2947462b991d0a2b715cc8ad46d38ae61b4a915c573276148362b993b892f315cc4bc52098ae64c328f9c573246946f62b991bc92af15cc4ab51e58ae647ca3d0c5730f4145c62b991708fdf15cc3f740758ae601d23e3c5730f8d07562b981d497972f2c5e151cf82f615549a151bf8f96562a09fc1d9068a5b9409f519d97262e445978b9b16de4b6c5cc51798ae6285c1e3516f8022001405c4afba76e2bea701d247007e506a607cc0f09be3032673c4dd19cd27a635f89e88ae715cc7015119906e445e3f98d2485171b1c145511587ea17dc310510784ba093a84dc5a70c4121262298848a10309bc460506180764f7a825c5f707e93ef6957826f240d3ea62d787009df710f4b13491faaca247a765c4a31d430f749f74dd189464fba610c03b1a3d15de3bb91348ae715cc2bb8c21177a2f2e5e58bd69b13011c09e40078ba20b3c0034d878bee0f2a6b8c5f90c4528a618c8a289aa71ac490d4cd1807e501a664c5d30562592a379c2b9041220ec41c892d124a1bcc2ce91c098d71834563470f8e1e2c12610c5730aee2ef45e14bf5962a2c4426f8b1691f723eca614b0989c23392583c4df19e92bb65768ccf19aa149c6614aed95da14cc28e8cd095f72964587852116112bb6664852119812966291853b19a1295e52b85352c69295e584851d160d29465ec86e317ad293e27292089493038c9854a478dd215043c04a418a3e4712387d5ed15dd130638784c083830c349bb95c505ea1ebc0e04a3f8d665c6251dd53f270527a62ea8043095648e24a5c5d1096610e43ba87f9129505464f48151099d28d68b592d2946714dc9744a259d1a3ad41588ea094431d5caa14a1fa8da535250ec7d90d4d286e07089f0903f077c07087d90d02233c462885f103e23f449791c904b6041c08296df0b064fec3538057007210fc31985c307c21974a35892890c714e44314a1780da540a3bfc7cd0dc60c0c3bf92ed291928560c287632b59284e0c2876327b6126c1994a1181ea00d2507c1df1d7d282e4e8823f1f7e16fa19bc33703aa099c9214a058d9a555c8f64a0182de076c28149f183be495a4f4c4cd27061c4414f49df84de51924edc1c300be468246fc7570f3122be1598208818304bc06046198a6e5f8a201c03d2826016420188ae8c2f18642c8861689fb17ecb6744bf897e237c27e402180425b224eac02118d527460109608939300848e74109804204224e2c0212e19270e010974e8ebf00843af49b980425c820c1c021030526d6010932a93670084b5549ad80425ba24d1c021222d2686010968a933f0084968499d8042426a4ccc0212ae9265e0109630932b008484049938042581a14bc021052d264601095c88d1b0084346496b804225aa041c0210105263601093d6930700849ec497f80424ada4bec0211d9525ee010932e92f300849ad497780424b3a4b9c02122dd1a1601086848f4300843d04971804246724b7c021222925b60109118806b008401a45bf804216fa4add1e524a923263d893ce90eb05a40ca41cd8396073216dc1db05b520ae0ee8374904b1f44a4547a583b628ca1c3c4a7070d1e0e34089c289f30da427c470d8aee5caa350c1e122f117be26e83a88b731f74b0844958baa595a200c0a31ae10c8e2239478864305fc24a431d82425d42170c02104a2007c91542dd85fe209216dc7cf11910956297882a84a71f44ac641e786722bea0d7c0f52bf904fe0ec95c080b706bc02d813f0ab6276a0d7c05b035e1f7c09f866d2316080c12780b104e609d40f3825304aa147c0d7827303ce4ba44dc425585ba2712129c01f143a25fc3ee92c6835f0b840d7895b027e016c00f835f040a08041018255019a094c12792a70c9e26e44ef89b313aa1a043ed95730ada1d444e882db13c5095609f81af019a080c127864f05c2079c00f89b913be1a0461082fd04aa26b2170c271035d0b7609f910700b50b6e384862884a7008402d8203027e033412786750b7a16ac2dc85b3200a5b5c2aa974a83cf04fc0f3805b040609c41029215136a094c4dc4255826e04fa0f3c13f12b6079c129c339026e26b20f3c1e7137108b60ee8819223646b444886c30f4a0dd20f3c273035f256c02d813f045a1f8ca7189df12e6007c09f825100b608b40f387e32efa26b498c81af12f226ca0d7c05b027e5fd417d827b13c6007c340835f0fa6)) (q (ReplayFast.packedGroup 6 0x14a44a956f982565be2aa2c7192a890a5e10282968107016c041499780b6265ac34c4772a7d619e29e8b20b0cb2c3c62b8b14ab3744bc10e959aac2310acb0850a1a362436214cd0a1203505f60be8298b0c718ccb4a402d805a1172342c05b0d09618618791a8b003600422e5537aa6e3cfa780c2b9055e3c02c2fc05b12fd5cfe85f8ed308624222afad73f0c49108e5a48b7f06062eb2210c421084616b40119198ab57321c1a58af298831f2cafa4c3fa3de14624d1d5ab13450bf661f82fd1881617680d8ffb0872405ab39cbc32ce62e0a14cc05b05320cd2c2dc12903a90a5614a833096132c24678585980b6260ac2bcab717420d245be4897968e2adc5cd889716f961565a48347175d54160a693810f82606257ad50515ea0d2419d8b7aaa0b2b24a828ab498af14fc2a18cf296032c0465b8c7518ae487e3eb921ead0f5a1c86a58538f3e237c2b04deb8f961b8c39c4c5196a62f641a58ac28b6f16dc63b84e518e10a6611f829906652fb66f58bec83cf079c62855a3a8ca568c8fe584da4e656924b6c96d09a14fb6c2691dc98b30cec62c46858d0a4fb2619c43718654ed60548244961f15ec9da8b0eafb75f6c5ca84e5173d339e27184e919cd2b465688bf706923042587d4ef0a6614d4587477d8f9e1df42c147158e2a1f1a16dc34305b5614677e8f3d1e6e3bcc1c28f18a60b4c146f640ebaf4e07ac99580eb2331613e3ef879cb09b1ee438a584b854a0c52c24c0ab0845611e9959198b08b1ddc73d523983b20dd2060c1eb02964f6491c810d0181610e9389348b0831d64bd9583f8eae1f1ac1ec7bb0f3904eeb4d879c826704cc09d8034819f07940678112b077416475b843d207160e63eb836eae571ee4b955837a41a12724c6c17d131960d68299045079e40e2b4ac5cd2d2a1962be9d53f2fa560ceb65980eb06350ac896582f8422088c8f2c11723c900ce1c08032947728ecab9582d8ebe4742c15cba1173614ec55b582983e6044ac13c05b0356011c4da558b87760ef428b41cb8396562a9e3d3c715795986b2f966086570cac09482a2b04b177437d55858ec65612b83d2a1235646e4b835823851a5b32667c5350a662b2252bca57199e330c2948b0a94af2c4c52b5821b03e60745d4581fab9e2ae42988abcab9f14d4ae7563397122f5c5ba8ac30fae58cac0ecbcf0a5a2b0ac0dd2710df5605e64b9817193d606695c96f30b7d5a4eb499016b02f137c64d581586c60752b2ac7df0d6e1eecb2a58138096490a9eec03b27b960465638ab106022ad2c07c7b7301b1f1435b580b8a3a2c72c04c06d029a0f2aa39c7b128e5601e02197bab00b168c2d786fab00310a42868462aff3012c4ce57f385925062bf8c3bd00695fb603a8034aa6f54dc79257eb86ca16fcb4486d32b615fa63608f46a2ef2dfc5d48ba322ee2cc2bf1cb7d2c462e6abf0cb7d14722e6abebc20302b601d402781d500e202a401a45ef969e2d045938b530bde2d2abeacba92c462dfabe8c56111be15a2be5d57322064e0abe2cb6b171e0c045ef57bd8bea1c6abd9c7df0f315e5e36b82caaf272d5cbea8c0a98f7330c87d8c7aaf1f5a249655787809e5b2abb1d70528e95d46231854b293d3c8e0f6836122ea474c791574f898e1f1a9f6c64d0b7d124ea8d849327d95d2e91a918eae7f48449e9573596ea1d1c5ec4cfd8faa1f2c67e56aba4e21c02791c5f91e45264609c8990a2e30d8c3e391712d555cce3e081d109a55cae32689b8ae43436473c83dd21195c363dc970cae333fec397908eae1b1934b44570ba4e24e52b83ca1707955bc693991ea882f105c89056ef98f22fdc3718c76add7285c1e456e9805603e25e5cbbd17955b969958220adaf5a243e34337851a0cdaa95d5cd16fa2e84a958b9aad9f052403856cd861e4b2ab64d1e5044d5b0e0ed81d714f105468b58150ad571d742df4715a6261c542df4a0f83be283c3d39480a99b533403e5691a1ce1cbc871568b8a0a527a592d20d23d52c5e6788cf50a762c5a58fcb250a662c7ab44c7170e2616fab2bc96f03a9145e3af81830a2d191e32387c6ac9738e47a783df1e5159263698704987f30fc17f8c76ac6b029407c4ff39fe658d4838873120c958d6397873520d158c6020947eac5f373468683df1b810ec600083b0ac4b395482b83d920893fce7fb8ff30e5a3fbab08c443230d582602d87df13421e6231dc211022e1b4c177863b0b7d581e0d381a103a957fe1498034abfb078c8a455ed8242540aa2bd4f90e5a515c44d4299853216faaf4c78f24e151fe2e3947eabb305940ae9288abaf05940ae81d4ab9326d40ea55c5824200d2088c11102160752ae0c5e12f892a4e3af94e295232a4454e8301152556b611f864cab4b1d7c288544da89a081aac6c77b0ef2439aac5c7bd0a2d55fe8ac971caaeb25b4267556dae0e13aaaafc6312ea9303e6078b56833718c40cd55438156029c79d55199e7e436c1588fd2aa2b0c9c12755038da60a7aa80c1f903f63ba2a78c6af2b49538e3238428a9bf1dec32d4ef78c663bdaa61d0cd1fa63e7482983852179522e80b8feb0ef6406aa3ccf451e821dec78c546d8ebe145a080c5cb0eea0404b8e432d865a0912701c757030d30ce04a8e02981f303c27484e11865106e0c1841b015d51ae0c0945b82fa00d2a2bc7f30c2d) (q (ReplayFast.packedGroup 6 0x4063cf810113da2c6220cc14d2a0a44dc95c841923f51bd630d91d300b61874a3681c524ba1abc35a827304de10ac22f845901aa091c06b80c907d650ac80a86f52d5643fcc4a98d48deb016c4b786430d320a94098976d006a01c446097eb2e1a56c44ab82c70dea04060808ff48deb2b0458c86f518ba40c2080cfed1fe204047fb58d98c36187435786b500b604e4098841d0ebe1c5252ac5612de229523afc61b0c3a016c4d0875f0ac563160a69505270244dc038972b0246090401a4e859d0a39f47408e87020312a408057f1a3fa277ca2394670da65cf2ac9c5cf229550ae22f972b0192564a7c7d42b041501b6b8682f7039e01b4c6c429985323fea758c0d5048e0324226970d134507f67ff8e4f20563ac40fe8f8e9f633ffcb138f0e9c833ec472096952f123c1a8b8c42b04e6091c06b844d0c862bd457ccfe72c4e3c12321c05b06c645c43dc86850da60cc220ec5b5083a5fc43214aeb95d62be243bc02531890c2e1858877225963b65368b7d1726524c5ce44cb89962c92179d2a305e563ae9f78fe6ae5b1c549f687530eae47ea716c14d0e2a1aa43df972d1c5963a6b44821d2351639e0279242ac572d945eb82ff16a53fbeb158feeb1cb013c4ce58e383da1f9c8c858e183da2672c6fc4e51705135e5d48ba709ae2e920e2c1c503a2059ac6ec0b72ea9636e09b8572b1b344846c357bda4e64fb292ec1c324b9190e2df97bd0c855edebdb8a7cb1af0ef403858d5969e2d5c26f8b52b1a717dcb754243848609a28e6d1cd23a963462fb8c90b19f11e407a92aeaa97552c22f58cda46a16fac65c5db240d632634a98c89e6738e41ec8f32b19303dc13451b3aaa6073c8d9871705ed4c0698085beb05b1abc35a805b0dd6131cc1658c78f8e13f438d58c58046061c99558c3ab622302c60d04b243562fea9f83fab17b049415158bbaa7e0fd2b5fc04f2da5562eac591fa8deb12bcb5f46ef8dea16543775869b0d248baaf6c2b91fd53ec681a8f15056254b47d84e419c62394415895ed1c81602e99592aeaf87212c88884cd099e1804aa356f3aeb60884a9f822302aa5bcab49c68124e958aebe18f1b056a3d4a7f7cf0f1fde0ae481655ab824a0a829edd3db22d65cf267dd6931ff5324e58a8c8306763182645d62906ea322c67d4c5d9dba14ccc054c47988e31fa5f9cbf3067a30e2627c339068e317257ccaf9189e0d0c6494a4d949a56ac5fe4b05960a31e41a58aee995358ac65458b9812a3e629dfc34719e5142e231845d0a16538a6bccca118de0d2457e4c87a77e2f5a632cc9b297231ba58ccc65163235e46434b05868e0d1458258b797420d2455b562ba97231c2647c3db1e85312e6258341191d4fd64a0856298234fd4b158c10b13331c4657834915fd5d46ba8845cae7f2dfc51c8ba898cb319458c5677ae7e59dcc4c58b58cda264c35b58b38cde118ac58d08925be3d02c57cf37086e3d12bf4d7e91df9425684782b11f8141f696f8f3d09563d1a7ead0cd1f3a42f41c28fd29f3f433c7cf90bf070a3f52578caf117f22b4c1a48c1e89ff23ac27f4fc7855a3f1a793cf271e5d3ca681d90429e4f3ca42528f26a07712c4252903a95e341f463f834b15e141f61a290949f2f3f0c848907d070a3e5a57ccaeb15f162b699b8e9308763d02c55d44708ed59de21d967689ff05bc27f4ce399d2148467158a993be093ac53c4772b7d62962b494ef30ed14660c1851895d32ba4a9f585b8f7e5c3291fc5a3247d0496092985aaf9b2d7cbe68b9ea60f1724983820ab1472d1451c8b52aa3b54742da979cb02b04a40929815053962865ab96c5168d5daebb58b90af5f5ebc3ca8d8eb13f3c94bb48e92b033606479f589d856e4de2c1fc21d13a9191e3f1983e8c87190c323589b888a06eaba1cd8f2e856266760843520f5625e84796271e8d62560908ebcb1270abc15c8efca5df4bbc6535819ac4e421a7b1c47508e64eac0e181cf0f8509fe2d1827e8d531aa4c0c4e999d3200547b1586fb0de2e2a978c7a925e15b5e1b296d6a0075ee499b90030e5a401ac48c6652d126232c47d0850952423ac46c0c3259d622ea9f83f2b1131f4cbcc5887864e30ee61d82a2b10b2dc45bf833d175d620e38b92b0b1031c5c38c9689082a0f2ac3fc17927695a2eb459464b0fb511cb9e9464ad175cf4a4f50ed88ba5a2c231402d805a118a84dc5af2135129e25390ecb0f72e0c5e28349157902ee2e480ba988b0d246225879a07a4b7c78d4b1995ca2c6419e8af2b0ef425c96f8f4c98d731ac562551baa36480c4ea5875958a2f745ea82db16ed61ce84392df1e7d61c63dc87bb0c0961be3068b8c99b35a244d14b0d99b231f41a48b0caf1716d4bc55139926a44e4a21573785724b7a791d2b31e45515e1ed94569403148c5004a2d89b628b2523c34b148d294e0e18a5283fb10f40fe52c1813a4b0262bc53918ad4f9e30193e6a9b3173cba64a598a7229624e4c05b13910a563ae829499fb1f4c67e51d583b6475295ac6cf29b1053e0a792b493a71f8c4e94a4f8faa293a9e2c0432789484e226921286571b5c195475b87de5cda190c75b064161b628284450b4a109c01585a7093961ae02d85bea3cb08448f2537d8c021f1a9b3c56f26f925d60eb89748be300f49b341fd8c6617c204cc1fd01310b7619f82dc92a7) (ReplayFast.packedGroup 6 0x4d645ab4e51a06a401c8198f6b1ca23c5c818843907be601aad8cba92f8e2e92ad1cc6f193e0c0c604519ba7da59ba742cab5016e29aa669c541158501b6669937104ea016c03695a31d0a466c13986630cd24fb4b3398112f6e02dcab74e8580da334c9b8805b04e6198c33493ed1d0a0ff4b3755a38cde01b256fcadf06022c0aabfca7d14ce0bfc532522396fe2ea45d78ab9174a0d24911557ba5562e02ab4c34925d154a658797df19a9334e126806c9997334c2708ccaa6031f54a9492098faa1cda11fd209047e4c0297bc0e125ed552e4b88798aa0b285c0ea917901e200d2a37ca1703aa029401a542b92de01c29f6d6892351487e6378c9f15fa487c6294a2d98de325454b8c9f192e28b46044f9b9f2a3e6c7d253718d6201b28b3d1670cb54c4e29a94b897d741746ca42fd85fa2faa985c0a526152fae5f58b5697ef4f2c1344beb97d60c045fb5301a4124c0295cc65b22b24bfa933ced121b24a5c79f51b182424ada8b8c3c92dd6008c0c35133b152117284cce5107ba401a82ecd4d055a3602815d73d0abd40a66868d2b0eee34a2805d797098d3fde3198a2e85b729e452d8a7f05b629a27fac2b9200d2c160d492c495a32c145684fb1a3363a127b4d13307253d9ec2a8b7e9d0b1a6480c8f0b0b923a146fc820a9d63016c3ef98b49d0b20dc3f986130bda3d9a727c0a703a9390616d8b3e9c630b840ea4d93a75e2504b504d2d970652e45df4c3f807a010c7184ba79ff64b7c7854a93a3ee57fc198491f838e0724038406d9526247c036826f04e654fc61f8ba71cd659bc39e814b2022474c0b381ef16fa2adc5ca8b9b244662dcab48b22974f247c1378a930422045c8e9925d174e5f7261fc91f04de54fc0368c3f2052393c8158fff201600f484c946f1e1d30fe036891f04de54fcabd96f31526084408b91d324ba58ec5d3c1ef27b25b9252bc26f2a7d247e954827300da247c52b8a9300da51cc626969e952701b41fe491f80da1a6448f8a5787fa5f7251eca3d09ca2e3252acabd17062efcae790fa923f40a4727902b1ed23ffc2f6909907be184c48f8f0e949f4a2406c406da55201b24f6c9ed2dc128be2e78d9322591d7e834903d0956417237acb1915821394575423f847e16fa321cb4916e22ae45d793711751131e69682ca883b01bc4d1406d8c86107403686af04e609bc37a96bf0ebe5c8464885f72a7e3dfcaa08a2f0ae6131cbad8019079128be2fb86250b82380413a8699054a04e41048835107620e44208879124a0e245278db10b3228bc166975b043201441e44a2facc66044b2f8a2e949f10ac8d894532ec60362517cdb10cb618b431787cf0a7628bc47e8909121a225416b92ab16b91d7e37a925d2cde1cf43af82112a7e11e45cf8b9517362cbc55b8b9324ce4a0c527475fa41e2e545cd8b7d156e0a34b20473d96fa2d1c1818b9e8c87405420ec06d2fb910662e7957f04150406b59974880db1abc35a827304ea187430d81010dea01b420c97f12252093a20cc06d04e6040437a91d30c3618741378419009e112420e84c688cf435462e8b18883b568c127441980da09cc08086f5038a18741e6826f00b60fd4a9f8419083a2f2c152842b30e510762b9814b241e0bdcc4081212ba5106630d861d0d5e1ad402d975b0ae604e4098841d305a4fb20fecbd717120c0c5a9406d8c3a07f4927861d0c3604040fe84190d5e497489082730dea07148e983cd0d6a09bc13a805b07ea54fc6c3802528a6431cb3384232fd601b4acc82a50c9230fc52a8a57316110660e286af0d6a09cc137805b2eb6599c2b9813902621064c16884d23ba461c123972a83fb09cc08086f50c36187435786b504de016c21581fd08ce0fac027845f0832091c0648bcb0c8615cc87f970d024256c2321c05b12de1ad4357864323a651b40e2925d04e609bc34c82a502625db401a807111825facb86862b2b62255c1638af51d0a419cbc48f1a8deb4044c6d44678c3a07f46b1805b04de1ad435783eb009e106408081c523a609cc3af8467098f15cc09e814b004a048495782f088cf2f2c215861b0c3a1abc35a805b0d3204c4b78954b2bc616fc3158e7321b25e2479f4419a4ba3fd20fec101038a186c30e86af0d6a09cc137805b07ea117422c953f048e035c75886430ae604c4963875f25720b2a080c61d04e6181c37a8101249e0ffc13a83f5074e07f4c2e8ba9175a2dfc53787d72492223c4498949119a119c5d183b5174e1c2426f873c83fb09d428d92132d325992080c6f5038a187435786b500b604041f5901508322f2a080c1fd08561bd40e291d3079a1abc35a827304de0fd423180d5048e035c0648fb1179610ac30d861d00b61a641da975b077a2a4c01a9313066a04c40919349274e04020fec42b0dea0f342228fb117960f3437a8445085618740fe8fb107ea071492e91d30d5e1ad4137805b0d3257f4bad875f23a24c4c38a84c7269218ac4f68e41169907f637a844507ea11340e291d30c3618741e6826f0d3204dcad181fd17965d6cc6c46f5a4ba18741e686af04e609bc89086f5249e1a6414c8ba9175a5cfc8bb8ffb09ca618c80d46f5838a497430e86af0d6a09bc02d86f522e20fac0278ff6a2e3186c30e83cd0d5e1ad402d845d048e45c44d097b3257349c43424ff7a02a2f2c7fad6f33189)))) (q (q (ReplayFast.packedGroup 6 0x30be8888211022e146c02d824d0ce219d4332878d0f2630bc8f296c924aa4dc411180232c764eac63294592d05316657a95ee986f52e457586e118f126b62b493bb034a26b2617c211022e6234967826504ed26b64d681d497e743041ef8e6e9763058c58ed8c107f92c5625884a31c3526b64d989ad04ed2b767cd907d30a23f0481c90851bf21254b2c437d86fa0e0c8424adb8bda21a256bd235243528f625890e0941b4e1438286d78dae4eba24ac4950ba6172485149d3a65e09da45ecbb1259229ca3bfd27323dd1b469de8bdc8a4b14942a0853f175d1496564853d1571129e2538edc805f4a7c0174435886a2bd451e443595ea2b6a17cc53d0a7e149458e422598b231e20d9ca0d20dd00be0b18249049a06cc3688b1513a600bc7dd8ad70242089417c84350a3e317c631978b0856426c5e595f2886b22f4a8642f984f20bec6418cef185633cc5f9948d111e21b4bac8cf0844b09347d9910504923eec02d9321270a52d4a69884b0b5e1b5c0f181350f3606ac3d989b504d201c4b838276805f274c58a86d10366016c124824d0c9e2b5c7d9802f03c604bc09a81ab02f60be421a851f2a320c543f58225160e338c2908cec8a3f30bc2908c28886b33bc6158add19e631843a3877f19e10be602d8ad7049a04d40f181ab136a05ec88289d3162a1b440d982490ce219d43329005086a147ca8c83152d120be410d91f1147648c4584451f9852147c60a44359856316c6618e8f086a10ec81b4ad793a6317229ccc2b15ae14e429d8c150cea30ba4e9cb150da206cc12489d31f76129e80784a709664242253d00f094e42724e9ca3d049209346348ad3005e078c0d5817b13a619d456e8c198a3a14cc61b49d393a6306428e8c1a98d33f8425684af1f8e3cba625c26904ed2b7656e8c4b068e0ce46344b15962a04dc62ec6d10a1e19d4c0f8bbe8d471a8cb144b15826e1b440d98249147a0b0c58a8d0918ba250457a4b15947a092433a92152c7e14c4b47450fa78e2efa112c36510961c649c1957300de089401a89b50a1e02ba51eca3d095a12bc8214a3da0d212cc81e46d1836609243688a3d05f62c547808fbb18be2f2c6964c6383c62dca62fc84b0629316e64195cf06724c846304b1597fa43ec6154a3d858628f2588c14d09a21ec47fc4a3d82c61b441528a3d049a04dc0d9824905f62c4458c8b15062e1b5419887b923ba316c87d8c8509be320262dce811dbe425c7a690e91fba00e42ea8dd89623058c36882a5147a093409b81b304920bec3b3921518c6324caab84df18b62c44640833b18bd316ebed815b2406486c91d4bf3a77e320a58acc83162a0d246794a3da0c6396478e903f07ba4cda368c1b300b6092412682fb1dba28f409181e3026e04d40d58fbb02ee05ec78091fb093216d42d386d1092653d4c514add97e6300a51ec2491dba1b5456d81b3049a28f456e8fbb159a13e47808bec95bb1b5456082fb054a0c3c81a86f515d643cc3709556947b3b7456d81b30492093417d87670cea2b7451e8fbb1e02555c2728b56947b3b7436a8adb05f60a9418790352aae139451e8c5aaaaf3b7c7d38f4d21e652e47ee9717063220ec443834e95bb092476e86d515b606ccb1f46a98422444408b84d30f621aa236ac9410db21b5256dd06320de12c481f4ad395b614c429a853315a619d456e4adb95b6150429f8c390cea306a36ac331065e1b54aab4edda19e438425590889a132b044a08edd1642149c58d432b9a120caa9a1c29505264d0aa77d86529dd573e641834516291dfe641877f19e506ce18981b2a09762c483e988e9ff31ee43df8714836709ac138864f03662bda4e9c5310a4a30d20d9c1b306f20d840b1805b06223fe433886650f36274c3dd875312e21d5c14e8f012a325cb48fd900f1612412c91d5259835605dc4bf4ff986225e2cbb387052a3248ecbee4fbb9f761b625b9d1e1296906ce13582710c9e06cc57bcb5707772bdcae741b3862209ac1bc836102c606cc1dd86272136354c910952d2a323c048f7900e8777199c33986750856016cb6395d317965f740a686a907763fe4bde89d4836709341bb86750622193c5e18bbf16c62f1492c81b3157a47845b94b09961258eaaf9d6c72ba73a1c7a9909d21ee0f7cb134fbb9282472a780cf011f750cae11196e5065647929c6c9412719573e5aa8b5314ca2c9c49cc6812fed040e05b81028d4724e4351553d8db254448e54f399e923bd479c83851dfd323e6478f24a88b2d545a98a65164e218c55753d780823a4a7f1cf5325be42727aad8932be53c067808f55055a3f8a7f0cfe1055e5f927f0cfe1055a3d4a9b8c7b90f7e1f0438a53598c7e5112932d815053d339e9d5911131912c266738b08a2f758ecc3950918952424283cd3371d2a10ec7a65035a7ae50ca674c63f22f64bcc9a24b0799d22c1c6795033a4ca44441f94f6984363da27d8c28d30461ee41984f69829600827b3cf690cb1352611191e50eb23522701c5a30b5a16bca5a978e9a93084408b822304425b948f28023004a380a153c2a705663522728cb43155e0cec5a2499f9ece5f52389d53d2cba41e41ec90a2827718c4517406d80b64dc40368273026e04ec2b991a90e261c5c4cf947282774dc47d8824d00da4dc40d481370d3239443ef813a9ca31bfc7289007ad8e) (ReplayFast.packedGroup 6 0x58489e813d07f606ac64d817b077a5222689c71123b912a686a90db09524332630cc6106293426c3885be9a0314e4c6a987699ff284423c4cfda12a3c9267cc363053533ce2b1845a882f00d4508841699e31b041588cec99df3c640c78e9299db50f410449c580b634d44e241f183e2143a61bc345186d21de43b919896130ca48d849b993724e0217cc2f91611335666a852d19f128d651a829c99c751947b14ccf814a01a407c4cab8f121e3c9464ca99d0e12ac73e4ca392fe25bc0d74c9da85600d258fc7a924d52b4e667850e8a732b4c29c4b17962e2c7c29a854119fd326e02d925899272cac4b48e411559323655680b716611cee3ea873a92d325a45d44c85958e02dc53e49bda07626f2641d1c724865ba409e422fa4e608ba640c2c32e7931e60d591e1276931c639686ec98d3617c2b442f9a0960be476e4c67818a034c01a4c65818a25fa44bc8971721312619c8ab295e72ff4624833f15e53186b44880281eb11d423980f52ca131768f794890b5e51b257fc56929de2bfcc524c5b978a2efc5c192d5157931668ee87c1162131363968e7a988b25046f08426988702dc5644acd989a1c3c1ed83e11cbd1c3e84583dd1ced08963878225159a311261ec36106c6079a5f6c34b18792b3618b83430e1d13e678f8f1b0e5a3c820f3cbed159a13e40f34bed89f22fb45664c3d86822aca61bc34b171d30be3408912976333f43e787d91a0128460788a10963b019c23c4ae386722b8a589d0e5211e0f7c73d4b09a1124fbc7a04b01a96a1aa257fd079212d2bf609292c692d325a45614add9626607254ccc6f068a2bf24b4ca7917aa2ce4c448bd681d71ec44b4402f805e03ac52649b3b0f23ce496f8f9681d7058c58e802f0bba016c12686750cca1e543c4878f0b0e03ac1b082712e9626cc7168adc9367161c36e89b32d0e5dac64e8c9f19365b6c54b49b39c5a58ea075c02f0bba544c0b18a990d921bdc2d7824d1a2657a407589b2953300bc2ee82c90e01293616486fe936709dc132880281d709c495080eb10074af418a4713a3f23d32067c803290d0306340867f166500be0b180cf01822ec401783150c4e163c389402f9366163c5d880c1019e00bc1248b47149a2a648779518949b030406789b31762163c5a3815b005e09245268fbb0d512a6650693f52709293602d82490ce219d43328793149a58eca8c8a0d2b424e12526d37109a126ce06080cf062923c67a484ab1ea50c86190829a8d533d54af840c1819e00bc0b182491762030413586a911e20d9402d862721d6052c0f78c910ffa31343c989b30ab2067c09a812f04fe54124d9ca4d09ce2d5c57595db0daa317c63948f182c61aa45d886270e275f7462646a9818209ac5d88365019e00bc0a586a90e2607bc3fe8793195a2b4482d46a98182033c0a58bb106ca00bc17d86a90e2704d409782e113a91aa6135825104921aa42b48cad15a2158c215844b209e3e4c27b91388d5309ac28d82490cea15844a088f081830c445d880cf005e058c124824d1532189c4d990eb04ee1aa4b3880c1238e0f1473587131c760ae45ab84e109ce309a4d9ca991762033c01781630492093413b86a901f659c406091c7078a5c544d94a999762058c54c8aff0bae188ec68862295ff2a640b18bb1019e09243548adc8183067c0604addab9a313254cc249019e1aa45d882fb2c765f824eac1a5033e07524d9ccad15a241c48238f212aaa396a4c3d5730eff3eec42546a9aa8a1b5442540c186ca016c0608276892b0d1c73440cf8626033a247c5f5259d08be8fd85072e9e1dfa0f2cc43068630f2067c02f02c60924126864f05f61aa40f2867308962754067822f0c0e188c13b85f708ee32446518c711956525454c422f88560a9417d827704a211dc1178c711956328c54c81dd130d08be875956f2ac238fc6fc849526f244b40498835107a20ec35e8815125a24d4119822f2842420c2ce8dde819f2754313802f03ca058c02d80cf13aa19d4354864f136609340b192a104925f749e787af066a123a0f2c9d50c4e00bc4ea86a902c609240f281370ace2504247cb1921d62e520f2c02f13aa0794354805b05f619c4332878d0f26495409b827706ce146c2b08d2d16122c44247871483cb2754354802f02c6016c12682fb03ca46ac57f86710f1a1e4c9468adc95ff09fc2b498292ce257446488b9495bb146c33886650f1a1e4c06197150e2a2c246268ca88b6f43ec2db49d582c60ff41fa85f71aa526ce17d89b330f643aa4d9c51b15fe31c46548caf313207642a592ee935b0d943389890819f26cc06741e583ca26cc08946dba87a44b2354c6a9176200bc0b1805b0492093417d82c3026e04e4098815b02c22b749ef827706ce4f2c99781d50f7e1ecc3dd869324aa26b42b189d50a121b6a56ec1370c4e146c1248793242a495447890eb189a139c27195b918ce0cec64648f1960243ec5be46a9976200bc0b18249049a0bec8f8830f2222397461788f10ce6199c225813708560c3c8888e5d054a016c17d82c302b61aa461b854b29122b7261bc51b0ac658ec4a08fe330f230dc58048f185f600bc5d8830f02c647c48888e5d185e084408b851b0492093413f9539044e088c01180672756516409b81610ace07544a096f9243e31644788af5207123c676d84b111e1)) (q (ReplayFast.packedGroup 6 0x305261ccb4316b20cf45a24c358cea1bfa60cc5c91ad21852293c8790611147e28f8c191872149c61a4fe785523f9a7fac2b31fe93f1ea5a8ebc94b316d47e346f38eee1bca21ac4352c252716a2989c4906329644184d938886364a153c2a720b93fe605498869c77019c71d4bb18af62ec2323c3610c8d090e07782429fe30814ae243258f4e0c927f1c1632fad0cde1b283368927169c2494fe18f7e5caa7e3c5ad276d18ee102863a9f3f012c98646f38b961bca201c3d50805282e9e48a0a9f370d749b34a29855a28a24e1c05b13853e5eacd95529f270614ac24f8d9f3e41527c5d291201614427b1c67b0cfa242a7aac2b71fcd3d2e8f8935298571144573451f8a3e30aa7a4cbd30a462f5a78fc49b2eb640d277cc71123f53b7675484169db754b475e470385225a2417b897d0e053aa61dc8cfe870b3e348068feb20260e147d64e4f812662e2649c03f28992fc681c92df1e312fb64da81aa9527048436bd52d0dae0a6a4f4c4b11e952606c5598c8853f404c80e900d1ff648dc7564129853e0a7409491e28f434d647279770877752d4a96814b25a1072e16d813703950b6e76f82db03960eeca51805b026a243c124824d0f4225a60ac8085004209da3d0d23307fa44149fc89948c87084408b87a08777127c5ab864f0c8609ac1dd4643849a072c16d813503c6016c3218855835626d404291d28c87528c097813503c609dc1b382e12ece1a0c1fe44d9983e2fe419e8bf085b73b7c0e5855b03c60b6c9cc83672fea19c43328767079a016c12691cf0c8604d409794a305c225a442a84d90ae525a60f1814d234202140104855b1aa4afc4f446938112021401a464380b64e9c26ccf6927d9127e34997d9056a0adc78c42db83965fd413b41cba946072a0f3c77f16ad072e16d8249039609ac0f3864f005e2154bc589690c8613644a0952d0aca5d6c24f84a7174a2cd45398bc110c62af2321c643296a3af4a2249399db63aa242ac02f2cfe072a16dcedf0396528c16d87af10a90be67a090e11da6260486742db97da5e2c13f82cb024209240e5826b00b607b48c887b1152646848f581e70ad20a9412481cb04d60f34327896917962b4c16d894105f10b6e4b482db30ea24e46494a938272056404292b115252fb688981ca96f72fb45bd833f15912a4e54982f7098d3b6e87082b520a9316e7a39337211d1dfeb0a84352c2d1b5690395a717ed1a4ebec95ed1e15072ea5181ca886b1cc439a90e4839709dc349843503ce072c02d82490daa5e2c2b4877f23de129c62d46d58cca19c436a978f2136048409e808907f9386e11b94b495cf44541fe469383ce072c21a8573202a3fec80e84b114a9177e78293371fcd10d613b81e703960b2c34982910242016c21a85df009e25f41708ae704fe1fac33b82490c764e8a21ac4350d252b9e33889d112fa0874124932e886b079c0e582cb051a2b9c2b4843518b51b56332867131d22742349c27729463b6c15281e703961a4cbc597670ad2131c11b95110daa608481090271e224004a25902e8d270d9ca518edb03ce072c16582a5079a016c3b386650ce21a4c124824d206a386c4f48b11267e2fd405b8ba49db709dcb3994a303ce072c349978b0ad2131c25382370da91a4e1b394a30596048402d86650ce248b412490351622129c3c98f21258e2b5c34a86932b7d3ad6c758f049d533be47f84e41ae32422a4f4cf0f205a3ffc4f4901e9c373a3475a8ea913d23aba66ac7bf265d147681890270e5a40ba0f3c58f269e5d9c0f786391c36022428e81e70b11147602d934f2ece49543db8e1b011202140f7813119aa147270dd4a307f9079e09e856702425cf475e81e71fe62d5a66ac1831e762c66170827695d7052cb4496d704ca0bda3bfc77f225d2b9e31c86710cca016cb4482492bca274413b897d043a1c0c17b4831abba3352348d2ad005d18e601781cb294a4a7a28ec5670b11119e1ec90ac839700bc0e59786876f0edc3488472843f2bd470d41cb805e177c02d8edf0cce087c76e8f1f0fd6093417d81cb0f761f1456b8d2d18b23b6cb638bcb21b5072e01785df00b63b7c333839b043e056c0b0842b1dba3c7c3f58323049209340e58fb3025e4b440d580af2a3653cc72082958d526354a6141cb805e0c8c124824d00b6177c09e8121023e0cbc0e5421f858600bc76f8edd1e3e1fac124821f0f761f141988ad708560c8c12481371e722bac37a8ae715822c6486a90d70c12147431c421f858600bc76f839b0cce10ac76e8f1f06460924126805b0bbe04dc0e5829506620cbc6f085bf023e00d410f8276815f05dc05741cb839616fc2f2846709ee47ec25486f520aa416c25793c32905119e7c586390dea3edc78c905b1f22119c82446399f1642f47ce8f3f21b63f4c233c3810c72510c2e986c11061072e3f585af2436072c79c86f508ce2b0279cd0551cd62c5a254d0d51da2414c254818f2905072e2d781cb30993cbe8708f411f02415486e8e750b8a0ae48304f21a75e568270dcf191caa416c70d8f6e9e3f19d476fd4a3005d3b76a52802e9db76354c514c85990a2eb273ed12108ea1a441e44e6ba0a6415c396905a9cb7438439690dc81eb11dca9f80f49c8352240bd8c5c9c77099c1104c9b99363ecc0384e1b8ba641826efd0b71d0d34b6027812302c6) (q (ReplayFast.packedGroup 6 0x16c92185c10b4a169c4bb82a5061e0b0c02881af077a465c59287659e46061490a85672e8e1d92791c21f2e2a1d9607d8bcb1faa1d92585c3fd03d6013c58587f982621fe2585c3fb04da54fc0a381eb022603a48dc83fd009e039c7f88c4704e20c520a3c14702922c2cb0f4f1fa6ee3b6e641918e9d6b1d643f087989cc32e5c26d8b9e93d327a47934e57a7d25be489b4e4ba2c659a2623d57327a60f2a571cc47068a2b8a724c4a51cc13916b278f249c6b60448be96629c633d245634de18aa249ea6e3c7bb0f3135a602d8990865b56243708b58839b02a40e6864906592a6654c8c089aa70254b7b4afb95f661ba696cc6b156d34260f5896b306d34065be8ab71b8e2e7267cc20100de00d2679cb4524022d4a669c79f242a5932643c5e12e45320e2d18fa898d30c448d48c4f8f6246423b2cf1b1cae1d949ee4c47abf22bba61ec7b726bd30d6566940d192130ae3069530982b39ec71b82b11c8d2fd628698488ff36164089427b8ba21fe200ac27b00292faec2d96cc9617016c4bb4b0796162c1a5f1cb1b1eae172c7ac4b1b8b9217142e18f5a961b4b9c6924b0b96162c6c1eb8b0c960f377c5f18b071e9d2f8e57582b11c920f647e54b219f4e418c7ee90f11e9a43a4514c63314512c6e7258e88961b3cd485c82b11f992c2e1ea83e115d639141588e6c960f0ac47ef4aff8c1a5b621d4cb39178e2d941d48bb48bdf17bc5a34afb9472321a57bcb9d0caa2e82575cf3307c20f5471a498d8f7a1e62092c1d5024a3fe23b0c05b06661d84684418183022632569c69b2ab52a1e5a292e916a5283695998ba93672684b4d4855a2da0ba4b9e4831989e311a0a8d38302a11d9638295188e1b1b84b0c470399f2540a37ec1370ad11b569588e0327f918ee5698cd317b117ce8f282288a731cd49b0452b90622bec5858b210a562c6a28ec32f1bc2516a254c1610096056c09b8a4e8837088c2fe876526f90ede1b28c3d0ae6365217cc77f093e2d5a16dc63b2f1d0a56097864284cf55f45f141e784ce58d20e5cd8707e9033e06781cb0cea29340e580cf0cde00bc1cd844708a219d43338673049a092431c836104d60ddc0fa83130622016c4ca81631e96079c6a983eb076e326c64141e782c6016c1e68d2d16220a54797938d141a07c20e5c0cf03ce09cc017924503ce09cc0e541e7819e079c76f866d1499079e06786390d62528c91d40cf8a3a19cc333866f0cea016c0f380cf121e495494f82770f6e6014a1c844b08a22c446a998a6819f079c28e86730cea033c152824900b6601437d943929ca354c36491dd027204c409b82f903da46443d98edd05b50be6067851d0ce619d40f394e5026e1bec364943923ba0924c028d530cde0a9402d82770fd60d9cc0d869505b70b6cadf41e78a3a19cc33780cf0492016c165813902620be44879255253e09dc3d984511856079c819932e85f3033c09c81370596147433986670cde19d4152824d0492016c20d8451088e265429c826b03da464478f81670f5e500c28884a90efe2c5c87090cf094a0be229cc249019e1474337867304ee1b5412480cf0596016c28e866f04ee079c81a824d0cea199c339841b088e11447c593cb06ce04c409c81370a72021479d803503023ce437a84a88a730b2c15283cd00b63d2c9a1821e883704c409c81370596016c573808502be056401a841b04ee3c7c1b0919116221ecc7818edd0a723c8c84d93ed098d14e61f9953f27da131c2d795be883704c409c803527964bcc20d8cf285b7114422395a505b51476067824d04920f3402d94a30a3a1acc334826f0cda198c13986ad0d624aa41f9953f27da14e437d981b0e1a2f2c6ff4539854a0b2c09b90350ad2129c57f96731d6a400c67d8b0c8a3b528c067805b039635543c4967f0f1e1bdc13b89d106ce48d427e83f285b707c47c641e78ce6199c3818291307d033e16d890f04d6033c33986670cde19d4327805b0dfe079c791909b27da3b6c57b41e785b6033c337867503da46443d9824d04d60d84339824900b6079c19194a5009e1bf44ca8c8302ce515423941e785b6033c33a86ff03da46443d7824d121e0d84124805b0a3a3eec75e81e68a3b19d437f86730cce19bc21583cd1622147437e8d01094e3fbc49c8bf5160e2c5c1a58ff28a3b2c4421583cd089630ac34183f303924f9c19a93ed274e4e14c6a89b285b7033c61a80cf0cde092413b86730cce016c16d86071aa647c484d85f3244263249f6826923de3b6c2b9925d150e500c4f642db819e19bc12682490ce6199c02d82db253e1bf428e8121027a011c1cd8ae68a3b3af4bc78b570a7215cc28e42db84ee0d9c21583cd00b6112c2288c2b07e60b6c0448855027a098c8d981210ae63af45d348558112057c92146fd83c604d442a42db86ce04bc0f18135033e265471840cf85b6033c139967f2e85033e16d85dd00b6033c359826f0cda198c35692a90dfa48fc9ca970b2fd61c346ff857317d66352067c2db0bba092402d82772f5e5d0c33287890f1e2bac2b987010f1e09dc1b386cd0d9e49c434a80cf1d460e1216dc2db049a1acc334826f0cda198c13986ad0d624aa402d971b294654fc1fe93ed010a15cc60a93a71db63af41b186d2982b057ca518b571b46305428e98270a7130560af8c690d0608bc05389ed2ede) (ReplayFast.packedGroup 6 0x15c23745fb8cda1f7c8c5827516222bec9228c3d263a17ec8ad8957163a2c2c06981a3033a495c3454b1d96222bec13781a6962319b43cf98412f6606a40d2819f28a21ef43aa824f221e09bc4ea81a13016056c0364b0b849e511c887912095f71574a1b81a10d171764312921119061a1e164806c834f19b43cf931d0bf6456c0d380d7295e093cb45845e834f016c3ef866d0f3a26843cf973100b61f7c336879d1342156c8c5931d0f3e17644b885f70bf6456c0d08c912339068609b94030cda058c3ef918b04e6016c2ad8afb0f8a4f5434585fb0d121a1cb4681a1049e08ac8c3842322ed068613a81a70342034c062984700da03e4b2b4afb95e21f7c8c582730ab6078c57d861d0bb26104bd987b90f7a2c2c8d892ca9617168c13a8573161601b4aa381669617169c1d1849d202a4774ae64afb95e21f7c8c5827300b62bec4b88b112dae2c2a588c7df00b609cc8c58af115f64d34aa54b0b8fbe016caa585bf308618942b986cd0d9e37341e68d951a9a367c15393370946405257dc27500b616b42d785f5190617e430d915b00da4fb41d193a70ae612744f68b4c95e31f7c35b4ae78b9e3e3a4f4c03f289e548a36dc5d3056e1b6a4d6cf751dce0ac47ae44cb899607524c1d7b90e6a1cc47ac4977a3d6129a4b5c15900411aae2d385a3299d19863ef85d90f12198435595e931992566b8d839c928f05bc93643e9871e139c1f448f195fe00a2412c895104923267ef82ad20c921ae43587d92ae121ae5ea87d317ad072e0e583fc8ff318cc11a478397b22dd4561842d885a4aaa3b2d6210f051bd66fa8dd51a711a5e2e98cec8c7718c48e045fb8f6660f2287c63b0a1d167e06d847887530ea45cd459783de63922b1c081095111be01d945c88ab4c5481a42299c3e2c7411443a3803a009404640f980be03e21d0c2ed04450e165cc8b950a522ada1b7c1d7016e064a10fcb8b29722f520f5c1eb07aa0f8473641eba1720f5c74441818f5652b20a3d75f074104b622a84530f3d044e72d90d4822317ec23740a98b3e165c32e408b8bda0862040c02d010204dc08880a9011637fc37f855b2fb90446040836306ca00b409b938506c209d4054808b02c6189c2b98da31b0236b45ab82b11a990436120824e810f135cbea40818152043c0548087010200b40f58159025e03a4c1340a9805a0334054410b89ce2d5a076d39f205503a6c2c89d481cf2becbf040c38f66371a054c02d03d6044c07380e930bd00b613a80a9018602a40f5802d0f6e1ff40e881d304ea03ec089824d1e3e189c3db87bd0f3207146ff83cd022e0d8c1b28361062a1bd41528d0d1a9e42946e140a983d600b43db87fd1bfe02a404597dc815302a401681eb0f6e1ff4bee8dfe815300b40e981eb02260ff4a1d83cd038a045c10887b70f7a0d8c1b28361062a0a941648799043d00c64f488f11e4d00b613680a9005a500c0f5814702ce02a401685db280607ac92780d1009e1fe4054802d0bb6013c13a82712256471c09e92af00625d94630402d815209d401680c38116189a016c1eb119200b405482750c4d00b613880a907ea17dc13a918f141a0f340f5976121365d9457385c1028e00b4152830f02620b0c09c898327be0754068824712ee01440d783bd232e47bc3b2402d83d602a41fa8a0d005a604c089402d828e471c18a82752eca426c2fb802f05f6181c0e480e701da042c6c38697188e317c09687192a8a09e436c916d0f92030cb8a929f005a146cbce918715e2331c0868b57183e2fe4c1c8e69111e1e9caa8410d857621b4435888f12b2251c1b78c7d18fe42d43d38738818709d401782fb0fd6478c6f0822b2c2245da054c26d0222022c043808103d6030c9ab83a32d9603442d5810d0151030e0888181021e04349f98b0b181e09c404581591e765f4c02d811116222c2c0458087010207ac13a97ed12d602ac89080c326e6158c22d96770a56599cbb5902e83030444043808b181e3c8c04081eb03024d5c1d196cb01a216ac054d7ed1e7602a412741818222021c0458b0b181e09c479182a5010207ac0c0805b2fda056479d82c712d602ac054976d1a1259bc1c241818222021c0458b0b181e09c4791808103d6056479d81311a025d6cacc831f23de5fb44bb896b030202a41278b95054a129c4d68567044a10acc3c89e925be3ca2684c2f131064b2a680cc0f0222022c585808704e23c8c0ac966f00b625acbb689ed1729303e0f58111010e490c08681109623022ca8f85a301165214a8f95bb0b5a16bc6848b109617058c0884a598b9e4a54b51411183d60444464c14702cd04460f58b0b04e209b408896a9009e5c8c64380d12376168c2d592a122f2611c9ef81310242048c62f8a592bce2c1c40188c9181d29660f5804f2d520344b9185ab27be04c4138812105f607ac40187b10ffa392a088c1eb028e09c458582fb159a296405881110196042c123816924860b0c72582752e2a4f3c94f87af0a360cc41128d0094b307ac0898a5902723c8e098985894b32b341388b0b05f6296437f97151c95296613a802f03d646e4127961104e22c2c566805b05f6178c791975108ba2964876949f16223784a954f2395325dac64f8c9518121b9c8384b0b83d60f341fe83fb04e209b4a9f8147009e2c2c08880d10216091c08f924f248a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9e0138cf09e6707149d84de1838a4b022ffc6750bfd1a3e3df8de080cf019cb7f41e780ce079a121c68f0485326e0f18c9a991749246454ea982c23f8a73fc20526852c061528b009c0717347b345bd840651ba11fc05b047d124e2de8492805b00b49624cf180323aa2654c5d319e131c673f8ca8988b17146384831837231122d9c5b31c0504062fb810089b320c426c4a078aa6281a797c5572d593ca620a95ac98831d146204f2786ba1f2c38587ac97db016c0f18bec923b10ac48e4f23809e447a78fd7cd168d2bae5758f429d87307c5c78b59068a2b222ffcb0b17210f1e26884cf0bfe0f1a744c10723fe2872736ce6d0faa1f5c63a4e6d996e1f7463b4e5b9cb63d0c2e38f249cb717242ea908a9c2354a4a77452f8b1e09da03cc3df0b8e01e20cdc437012a5a8c0cd8631086e27a42978a589b570f84a3d91e71a3d369639a91889aff018c0464d658b9228d61ef868a8f8b0aa47ed4321a2d628d496983208c3f10dc860448f8bae577c30f848f04fd1ef6108811728a6019c03596068453479411447b783fe35920a9c15305e11d5689b814d09a20f1c3df9704876f1a3c3aa41d3824650620e2c1c503a30d9c1b08e68838b396c1db9403038a0c742ed805b022e08440e881d30f820d84bab880300e22644064924e876f1edc3de824d0f8a1e646ff869906c60d941b080b11b9a250c6af91b71c224e9c1658ddd0ae60edc5ab88391b5606a46d289251afd384670888a3107e37b2708c1631c2253e468b4e5b8f6e0934c064df79c4e1ddc7124d7fab0e10e4b8e914b1bee519c6bf47c58102396c08b82110f8a074c3db8361187a093435b4e5b8102012c7368d392e66396a736c1c506ca442408b82110f820d8416488029cd3020413b4e5b86c20d9c13b8dff25522f2a725c247261209ac1224e1f99fe5b426fac7cd0fb60d3a141c74b05064da2655c04126c931962ee86611955236e02d8c64865b0cb45a348b1a2a6025498d45fb83c60d8c0bc812f026a08f42bfc05b12f2267225ac08124ba029407c432f82f22a4c197449d84c25a021f4c18309390f9615692de87c700fca0d96a2871f3efcb44432d96920f341968b53169a0e3c2ad8b590dfe0f8cb54908e87c755f45a6432d96ae2d245a6838f010229946fa81df1c3e15fc48088b10af60f341f283e907c6392c03983a7286e34fc9a484b5065a580a25ac3cd0bf6189a1f2cb4d169202045328df503be387c2bf88fd11d65b1425a86dd065a1f7c1f28a231686565c9128b5087cb12d43038b49169a0e3c6fa8e1f079a5aa41f29096896b2d240408a651bea077c70f8b4d071e1f5446d43e596922d341c783cd2d5237d40408a651c3e077c2bf890111ba23f447584b50af6392cb6288b10dba0cb42aa8b5108fe2d3c0a68e5b07ca01cc5664e5b874e13543dc92049c972d245a6838f010229945a98df503be387c2bf890111620f341f483e3074e5aa476144b5969a11f425a832d0aaa2d4436c9597273e2d0a70fc531169937d65ab84e716990e863dc87b123ca0e826f0c7b105d21c0a1acc7db06b20c0438593f100513756923883d102a20d4452803f0c6202542079297017a13dca604dc7a55257326d6c5cf0d15367e2f094ca9b2b189c908806c8db700fc15b86db0b3a4a5a6a6c5d300760adc8964d3981020fbcb584d0187ba347a676c06329a10f662e494d507b24462651c5c928e131fe02c846e98fb0c4413b45f18d5e33fa046c081011901e603c800b0be1312e337802e9027024c8918813124a507405e83432e99307e60f834b06922d1260fcaaf068e2ad2607c3151c46472cab94b1ba6565bb24c6c88706a525b612e827692d31c048b486cd12d91d563aa92d88f6b4a0c8e4479d80da09da365c08315e115d6508928e81d31e7407485e10106016c922804f01ae15749ea913d263a3ecc88281a1273e117c127864b015a519412e87b52a2e15d4651949e8aeb1784027913d248a15742ba86cb2c3a4c9a3dac4790c0a527c36591fc83431b3c16383ba81d31e7cb7d924f0b4a013c607824f0186020c57881a1039e074c887939f024203a44b441a18f3e5bec92785a32d52303c12794ed0186020c89081a102b260241fd41a18f3e27543da898c819b2c6c2e790e28107020c12680830346068406680d3183e0a0406280d700b64ec44b78f1e987b091c6254c1f8106303e0d4879e963b1ec4c0140838102020c2eb85d90f3e093c2d281a100b60a044b489d5163a08e409a896e963b020c2eb85d90f3e068414085a5049e25a44ea827702b65fd24b4c25f1639020e04181630342189c041808100b65fd44b44083834218842fb862701060fd258ed10f1ffa09da585c081019d18763c8878b246a1882041c5db2e46176c343861d2fea06841f5879d049e020c13b823b04724eac5854b118f221e2c93898cc9617176c343805b249e013c2ae96fb08be4ee4a4f93270ae9020e041855d28a1187630e879d8cea528a30ec5db0d0e1874127468781ae034c426461d834209240d3977b28a1069e1648eda834b1f5c39c41a18fbe19b402d81a70bf626843ce92050c3a186c139924f034a067c357826f03421a1c1b2982f00da2bee16483148d0f610cc238686834f19b43ef805b01ae1574b7d93d51f664c743ce85d922b625c412785f704de519423d81a68d17) (ReplayFast.packedGroup 6 0x29b437e8b9f173a2e845cd8bb10ad634b4c15939111fa23fc49f8a1f16de0d6c3a3834327d61e0438e8ad2943f27044df826b10362cba4fcc2710dfb2e845be8b9b25aa34b437e9669026e1cf237ecba10dd714cc5ca419780f22e845cd86eb1a5a065c5be833d010229b49288d832fc6148406d95cd173205ecafe419797362e843758d2d173a09ac5978197140e2e6429094e90df9065e5ce8b9b2ed619540cb86fd84e229b2375c53b03b64e448d397948cc701e49858244825304a490a4623808e44aa2afd32325c22cb229bd8612ccd0e1e3118acc82eb1acc9298174865b59a45d08b910a6e2e6a0bac2490cda09d4067866f03c605d403c86b30d5a1bf4097855f12824adcb8586a9065905d612681ab00f209d406786690cde0e74336866304e605d40bd8179200a067435686b32cee04dc26c94f30dd60e1c82a4983b0de2df24b2c07902be25e24a3c0792bb2586a347c2c302421a3c4a380811306259463e80790d5e2c248e849838586020435a83792136386c13b49478586251c1bc831492cb01e411b82612361251e382831d0d5e426a0c0d62d0c1a06024a1c5c915b5241e0eb81d901022a5247dc6f70df216fa432c07903c65722413c0491f151f0644288870d7a20ec10482070b26000c11a420f855a083a1c3cfb720a240e478c838720911cee631912a8deb1a249d598ce8c3f4e74a1340d180f2610a065c5db0196034442645778bb6213200bc0b50166005a29cc54b253d14b681e90671df63c6a1b3c52d120d0d8e1af8c2e83a3260cbe08f0e838b020406c411780b6091c06a851c80f30d8c0e881c5022e60cc03c436580ae287a1b1c04f00f1071608b96bf00f1045e0e2811686c3020461e42a78b9e11ba08bc2a700e646ac0678e0d079a045c6d68d5e854f01e468b808107e20744067980e8503111430f427d8e161cea0f2c5d50082082c41e88a112ca10f441c8925102a20d435e9101104e28da09dc5c726c501e64a38e07128e01e46e6827d1abe28d408b40799a2e01e4124813b02c6366a09dc94704fa373409d8dc11ad6010c105883510c207944a189471b8235ac15982fb1b9a50d41b28dff221234dc58a8e271b461ae466841e5856635f417d81171b22219416783190b3a0a1a09dcdcd13f2045c2f680411bfe1cd41ed93071abd01e64a38e0703ca15dc6e6811704220d8c1b3836113f202c412794650dea04ec036853904ee52bc07d80791a0a343468a82a7186504ee6e6857703ca27e4058836706c6093ca3286f51a1e340c08b82110f820d844018081054a0a0434c8fbf1a0a34a409d8d148a73045c47d8d2883cb37344a3857704fa27e41b383630162093ca3280b10dea38346db8363295e058c02081171bfe07942f68afb0a7236020f2cdff054e045c1b183651aee35ac6f98da71b224a5c1f2937913d20b3c3b384e703c92bee6af83e507b637fa2bbc9471b9a045c2bb89431abe010c0e28d331a8234c46a18d45049e0ae42f686c1045600cc6974577928e37341b183670162531ca3286f515f615dc7128d6d1c5234a46e183df2e6d15de6e680b10dea01042bb8c3b1a5658bcb134d2b822e0ae47138d651a5530ee6e680b10dea377496f88392c5e249461d8df307be345261dc1171b7e37dc6b290288aef35ac6ac8d4f1ade34141ef86310aed2beea638e0d02c63734058836706c6519437a894706ca4e9c57d8d771ad6389c6e08777252d2bee6e68947008202c41b3836328ca1bd408b85ed1bfe368c9b04947928e357a4fcc1c51a75251e1b28361128e2bec0e2836306ca0d9c1b081d10d62093ca32918708ba599c6cd4947838a37341b1836506ce27e49d3894701020744358824f28ca461c22e92df079a44941d18c3b05962d224a3c9471a2d27e64a381631a2d251e6e685d5022e010c105883d1016251c6ff482783ae10f48a59521283a28dcba685410f9a27e441391849c3b3874c0550018f161e448f24fff8bf2630a7fcc7db24713f8e3f1837704ba35227eeca1108e93f5626f96969f9b1414a234fcb81862bc204dc31901361fe27dfc3df2f751b463688ba09f530204b5896f924ad3e9e47284ec9f3f5ac49f94a4382ca1ff213dc27b14853e3e3bb85cb0c665d344908f8d8d7a21847c64ef786323bda7c6c6c11b793e2e03283ed01193d9e222987c85d70bacb724f5d818249d24d9c68104b50afe16082bf05f64dba48ac05b13664812000c5eb1eb64c1c48a80012a653d6e2f583d50c293d664969130945310ac9228ed5087e10cc21590e521ba493cc368f4321a2435c35f84a5145220ec496913120ad28a62e595228c3f61b4426801b003a54722b1c05927c1149e2e78a28814f029c508842489c3048489594b51b2628441dd43af875e13841d944338c3e4304217908b21ae10cca1f8f4308563bc4872852721a212942b18e771eaf02047994563a1ca434435f8e07007602040d48d3528320a94254877f280d149e8728e0703a647ec0408f33054a158c2838b051cee1dfc80c91f71a9a131c41d82cd0a4d10ce860843321b93d2e1e692e28aab155436c4f49894a591a79cc14d251200b230fc61f1da9124e2da84929e6b07147cf431d863a59223dbc3830f6d066e2e7819a893b191424e4d018b9a561a678c5c72bf5251e01e8d008a5314a44a34c6983da31a21ddc1370775)) (q (ReplayFast.packedGroup 6 0x34f4702843109de383c7098e010eea23942ed8e09195e13ac45d8de31a3237ec1f6935708561512472c04d109a43f421588f31be122ee6578de309d63464a2a80650b56378408444eb8e5a15bc2b583e109d6239c472891b127a450a218ce13095e3802158c4ef1c26383c1588e051ac238042578cab11f220fcb8b8db88563384c2778e0f1c0235846588dcf096201042e5843d072e228c41f80b1086237c445d8dfb248e0ac44ed4cb1917637ec1408df11ac215c420688bf107e205c21b88bb1bf600fc9238cb5288122ee6588dcf117637c46598e051c02129447a88d311ca11142b7856b2d520f342764cb3887e151245dc571081a22ec46b88f519663582658c041196133062828cc0996b0a940c48f229967103445f883f0b965c42658c43d24c11b6e39786da995f15bc2b583d50e5a55b4a244cab887e5c22223c42b088e5c046f84ca79aea10446e448b78ae215bc45b88a5114e226445ad4d7075910c669e8dcf1c02174425884312e0222d4a504ca59a7a381421d8dce89df093469e8db91c2602041268ca7194a033c95684ef1ac1276ebd28d8a89df380427784b11b9d13beb8b883d11d2228415c80cf0ade15ac6e7933729f20f6c277873113b636a2652c249019e093470992ad1a7a35ec6b08db91c0a373c04985d31949329e21582491a7a35ec6b08db9007e5c5c41a883d114a2054b8093e31be2112c7024ca5887612cc0c78caa87a30f44a244c738082173483b4c6f8ae215bc02c83d30759214621797028a9f0b3c154929c892f560c69f805b2e5e17649a4969d16210c9624b91eb0a9e34d204cc68101c21944329856b29d227c4925803911fa46b443e91c913662144a10805727ee203c04c8324988302144bf4c1184ba5192606c775095e3322605cf07087a3c525f2c3c908e22b4a54dd45f092d276e358848e85fb427c3d0967681a700a4ade94e6818b04dc95481e300b60bf406980c512de04bc0d48f3505c207d4734452f83ba5aea17ec1e301020bf495480cf049e04bc09a929f033e14bc1b8c05b05c208e41b849d584ba31e217ec2fd13aa017c09a808c93ab0bf494f882b02922752415c05b026a0564432449583c6236c0ce8a1685fb0bf4a85437192de075217ec54f1b0231bc24a8c1113b60da42a7851b0ab607a4040805b026e32b417e814b0e7a27541b8812f026a0b8450884db0fae2f946528a9b1962325c988882a85fb0da465682fd06e2136c6598a9b181a32c40ee834718810dc65ab8cb5153a32ec1a381dd0fa20dc497685a8892b276c2a7851b0ab632bc6538745195e0da409b873d195a12546054c1198de276c1b4855b03d2020402d8137025e04d40d496a918e6056c4ea8a11195a1bfc516909d1dc641a42188c111b264322639c9db06d2156c8088cad0dfe0bf48164c6f83d2078c0cf96a918de343c5664c6f83d25aa464849db98e6163c2ad81e903c604dc0d4819f2d5234ac4ed901118de324417e901498df059c0a492a319a201b413f8c35214231ba695c54f1b3634ac6c84d9b83d25aa409b8c730b1e156c64886ff2dde436a639c58f18e536460f1805b02b604bc09a819f13aa28441e2ca17078936066958d8098e7153c6c88d8118e53646639854f1a57053402d81e313aa04bc09a819f00d2284469583c70b5e47ea6c1c7b124a936060a684cf1df2134a4edc54f00b6078c0a691a1026e04bc09a868313b628441e391fb0b5e1c44acf4691819e19d43484d7d80e60fea6bbc0472d7135beacc8fb11416608a6b6c7cd2575034676d86af1db61f7c0684c6580b631926b5d5830c4a2c4422f85f522b662a26b2c5cf252a082a2f9d1e50be616fc4be864c8e075b5c3814b95879a189a45ecbc1170622f45ca4d5f9d3a10f47c14d598e361f1a03cc0791e71353e03c8fa885d701e41754d4580f2575a6a1c079317915fe03c857e98cb01e4632448f80f2123a6a0c0792a85132e03c84ca9a7701e49854b1180f22c42330c0790cc1187603c861c963701e458d44a980f212a269bc07931cd049603c81248f4301e43d0441b80f2106a527c079149d2b5e03c8ad690ef01e443b422f80f208ba4eac07913a92bf603c8afc9a6701e4ba54d3180f245c2697c0792c0d16f603c85bc9a5701e4a824d2980f238b268bc079318d345603c95aa9a1f01e4c694b2580f22c92686c0791d511c5603c87149a0b01e4c0d4d0380f25fb2668c0792dd531f603c96e498c701e4afe4c3b80f24caa619c07922f1285e03c8a1689fb01e427e4a3f80f228fa341c0790d0530be03c92b6962b01e49444b0980f249c257dc07924ad15e603c857895b701e49214ad380f2452254ac0791e7528de03c9234946b01e48e846d380f21b4a50fc079241925e603c897893f301e48f9495780f2255a3f7c0790fdd01d603c80748f8f01e43e341d580f207524f7c25f2ba9273613296788f0301e43ef875724691bf603294d08dd7266c5d1436387f6532a1a0c2c72255065e5cd8ba1173a1bf44fc8a6d03be065c5b786eb143e47120cbc781173627e453681df0dfa2e7c5d08bb1032e02c41a089cd17290d065cf8b9b11fe24fc47e91ad120a1d1c53681df173a15ac1b189ef23be1df41a0869b168e4fdc384870b172e2d7cbbc821104d61b0c59749ef8a3614844f78b9886c71d1c5ce871d06c609ac597478193f2) (q (ReplayFast.packedGroup 6 0x35841e682a6813f0034002811500b6027c0f9819d142e25fa0f9c00d00b60454025809f12de00140b88dcf024e545c6438e0526ee0f342ba4171822a049ca1f8dce813f0454093809d0146027c9ec8ad322124c9c0b8943f0562374c2238d8482e315b42b7856b0a26162467b40698a26337a002c0051bc5003608a8127001a1b348f7806903de05c408a804b024e07bc36691ef00b6048c01a820d059246842bf80651cad05c604e809f15a501a608a81270d9a47bc040805b02465004025838d00d205c40f981bf034643fc0af816103da0a94897973d064a00d405180a1048622fc429883f1bba352c6a88d5b2962351a121c1150142028c02d81270ad60e2c56086f924ee1d5c3ca87910be634a4121879c871736cc2088d72864b0454a29842b1ac234641ee92de80d3045402d81230096001404e803500d2378a0f9c115024e1b348f7808100b65004025800503e6071c04f819d0306142479a80d9054a0b2421591a100ca355c6f484ad26f107ce09386cd15a647ba006c00d022a012c002812703e60f341ee8e091bc634642fb80650eb61d5402d85d9281a26444b441f39ac2010c6fd856f0ad6128c276856d0ade238c47388d1113e12142ca8394801b3584021800d07b6171c08a856f0ad602040b18f3308560e4c44f88e709da13cc25187351b41003668c83db0b8e15bc2b5803d001a46bc1ca400d894637ea002c56f000a07cc192838b001a385c68e84031c3100360f9838b001a0e9c72e84910fee22641928115024e38047048d190b8e00f44b08da5095a367409197f31c090e2e0f98e09064a38041e7856f0ad60f4445588e702c6367439a84f2864b00346e741f387160eac00681151b9e380470785cd079e0c946f8844d1c0a12b40f943ab8856003408a85710ada15bc22b844f1b9e38047028df1079e12b41d685930b2210248a683aa875b15c42b6856f2e1e22dc1d6800b08150e2e093838b1c1e1ac45858c6504fe59121c5c0051bf60e2c00681270d9a373c70083cf064a37c408a8081138a020cb97812687170e2c0068005024e373c6fd8d190b9a0c943668c6f1be21fdc44c89450872379470243b38076082a1c5c00d0716375c1eb8d1087170f4c1e78d20864b15c42b785cd085e2144b8788a5075a2264aa6400d801a049c2f094cb0229003608a804d024e17841e6832507e238240069448864b045402681270bc23464192800da87606ec87e88a91c1e10ac2188df0800b380400284a1090e0e2c2d54005800a373c00688d51172049c08a943f1c0a17842b8943b21fa0ecc707448791aa22e40028115024e15c46e794a7287e17847078e0521fa0ecea548df0801b001409385710ada15bc2438485001a166c1d988ab11ce15e42b7856b09d900162b8856d0ade380425183cf0b76121c24280050a8916ee2b8856f11a6235c453889f07560eb42c894d68b5704540938d8b1c0a151e16395b68a8b00342ca91570759111e89f838a841b03148e341a1858e1b3c39d417183420d0208acd3d041a151c707843d024e04546c586cf058e35849a48e090b56589a08acd3d0a8e383c2a2812702e2045408d8dfb2f3e111a0b8cd3d0a8e383c2a281271b7208342e68d61041e20d422388d102e2379c6fd41718ada15bc0b84547824e1514106856d0ade37146c58db90fda37ec08d85bb090e236441f85468fdb151409387950bba50e22ddc20d094638022a3d417059236742dd8d608a8b36e43f68e05041a0e346528d3d0ada15ac0c785450a8d1fb6702820d095a38022d5c3db1c010836093820d0af30f346438dce888f37c42238d608a9328dc31244478ae2103445f883f2d45083669e8127088e373c9228c872a2e10ac1f58d191c12380401c85791c0a3584106857503121524ab288f8841b049c2b7856b054a0b241068d9d107a1cd447484f28aeb15bc2b58f230aea37ec46984a11f4d15e609392450856013c2f094a5074a383c6f89703117e20fca6a8d6089df011c04644479bc6049c6e79245085613bc7048447289115d602781270ada15bc7918341027a37ec6c5811502e113be09392450856500c68c8325088f22ac45488f71172111cb808e0f1be2111470284ef1b711526093856d0ad6151c2a484a10ece57046fd44ef8ada15ac0c7877b0a911246a2483251a4d0e2e363811b071510c645c9702872f03640ad816116290c962b8856f0fd90ac605180a1194d07ce2b8856f0ad60f3c27688e311ce1fdc44f88b4824f384c09381f31b9e12c470041f3856234f421881a9056234f409384311ac6176c2d5804d08a60e7c70981f31bf60a0477885710ad6074c09191ef010201e4254857503de1dfc67041f3894a3802093c4ef1c1e384c0938dfb11ea234449d86bf1ac244c46dc412788620ac469e83971b9e114c02685710ada15bc2b58281109a0e7c2d5812719b633ac67284910ae9049e1cb8dcf08620ac469e8453009a21342ed8e091c2615c40938cdd1c01049e7788453009a0e7c4ad8a9b23d60c94284812703e615e21cbc4311c2613bc70785cb056234f42b68d61008622ec6fd88e5072e226445288511be2113466048e5917637ec2178df10a0a36ec2da91fa9177010c2b688f524c252ac2158df1014613ae0408b048863384c2778e0f1c0a10c42758dcf08725c242a2c8f7113e4d6c6b044eb8562) (ReplayFast.packedGroup 6 0x1ec448788d5028e07b4092811d04ce06744fc4267828e5344092414783da04940b38149028e236c08e4147921e468cae6412584ce0a6c4878125234657340f6812502ce052413391a3186a497403a91910f66016cb698146824b099cc7180810c4e3e7c0f691910f621e343d9808102b2321c89e97870b4a09ac127866307465ae457d84b5024a05e4165813c85370064023804f234630d2133c29b0b01047680a858131c6243cb3f808104d6189c1d49175023a013c09c90eb2c9655fcb1582b316aa62841338b4c823b07b41d48167029204748c887b10af2638c31385810f66016c0a3cc352bce051c20b9508875307b48c887b10af2638c13590150b021ecc487967f0102016c1d19053008e1e34b58862727e633fc86b8c87075231ac368843521b6076c5ed87771eb91606c71890f2cfe160446b8627032e419246bc1ed23221ec448788d48b0307b48c887b10af2638c487967f2b9a09ac3138081032e235c87a824d1dc22e6c5ce88d9153e297c540853b03b61a042c048d9aefe523c0c78aca91af020446b8a9d196e32e4a478be691af02045cd8b9d14da523cb6d877717d12356ae68579829a15e4269429b83da46443d881350f1a04bc09b88d505362a4c0bc823d0afd23560f691910f6204d43c681372cfe442c78f4469968e2df45af846916dd234e7f5873520ad22ee32e91592eed22e6317862d0821225e2f385e908611e4e3559206875b0eb442d82588f1b45d46bf91a88d3f052ca92426796ae5b6ca4782668cd30214044946a8c73020433482c9062618e458586692f0e04dc18982c9253e05840ad816301021a64358878d159a60ac45c8225190219bc17e8d788cd34a7c0b18b0b05f61a7c35887930cde19a4139839d159a225a45cd03f20c63964837945720d51e4e0ba869e8f1b012c3378a4e8d3f2c2cbc3802e8b031f6434f85808b6f0204b3f80cf0f1a22e43ca851b202a4d3c3bf85b7196d1e36358841b8f261e3451b805b083522e63c9878d079a22e42eb854891730f34a0a88b7ad4a405245ac98104ba339a455c7b10f721efc9d78c2e89df471c27748a9914253e20d1c1a3049d214697a932529cd20be2e78e148a231444a86840088cf39d423390dc825704acac747c59cf642cc63f8f468a7b56c4b428bd90a7a2efa2c2c7b32241145e5d885848a270adc3e24499854a5b0220dd09b13a1032e3f087950b0d01c6065805b2daa0fac2ed90fd287601c49c082471fc101c602696d507e2016c2ed942d019201c418998e080e3016c02685db285a03244b782470d0e5b546b1929f025a50ec87e83f107d6106cbfc813113220b0c18784990a260724417908100e1144e62e8512893307c424c8bcb10a1106e2ed86872daa50b46b1929f025a43f402d83f107d60f3402681bf038620bc30d86af0d6a09bc11f946d03e2145c7de841b00a20c3c5e590271e9a3a049f090f28a2f2f2c28b4851a1e243cc2e58b20905f176cc6595a71879145e86a81f128da247c28b482da756338a3fdd0590fdb1dd482a47ad83be3a223cec23b04ed1d6e22e918715711d562e789e88e77217c192471b961659ea1d9c5cf07651a36020803d008638aa243d0df0eee4382075d31d090e03aa330c78b0f221f1a314c4df2dbd17ce5a294b916a517c63eb80e30a5d171e0ef92a48b7f34ec2ddcb150b57033c12745958c620e042e285ed03f6242c8aa88350dd25dda2c9c3a71af91646922804f0d9e0d04163855d2f4115e6040805b234247740329125021115d6ae58a1c883b008c20e41a383463cd223dc05f08f51376c0b8ccb09ba13a4666410b82165e4a1cbc04b072d15c621c8f408adf34ec0c3456d83de4f622b5c6d9140915561358b268a8b2d545938aaf10c6132e0408a64898317c4a71410d8d62043458e97b330826184805410d826204e409b86b1132e016c2ec86f709824c7458885f5058e483c38d814d0d62016c24b84cb24ba01b4c6b943f021a2642265c7b907de02140af913713225be479684ca89831f7c13a805b22b61f1c3ab89a1227a01b40af9125030e15fa19fce5105d22ad419f8b6c85d30d1462442e788be2132102d4af02f24c8426085e10b461b3c102812105ce5fd40f183bb026a02944b9825f12f21e72173c121221205e499084c10bc21be42ec86cf02c2058c17382e92456091c12f8b730aba1554a768135145616f413b91dd07f239746e39601145913b688e96de89831b3c09b870089231e243c784870f8e19e451f85dd0f2a193c2ad824d01d200bc33a8137239e4414bfa81e31bde1e84b3b8ea30bfe307460d8bf92aba2d5a243c05b0d92274409b8c82890b094400f897c88af3a8c5a4444f8f121e3c3308ad6800b00147934359800a0d62223c005242d10c60028628882300147774409800a4fda201c00528490f460028910875b001441741bd800a06f21d5c0050ff50e56002882c871700143d64325800a258a158c00512bd090e002891283e7001448641718dee1be43464145809206ea093c13510c90456002814506ba240447e88e10ff64dfc260409f82b6058479a4069a9fa547c589400d8bb22c242df40059c02003404f80051b9e045409380c92489001608a81a3037e001402581270102057c0f7805b02e207cc01a81231b9e321c200806883e7045409380511b9e529c6438d191c1e)))) (q (q (ReplayFast.packedGroup 6 0x6e604084a882fb0a341784119944a144c4798e96813306e45ef809917ae04640628ac713122d5c1a586ff2d8e416a08cc09917ae04640be81b981324d3c5eb417d818a16c20b9d2f12515046651f8099813215ec08c8b1717be2b1c0b98b7902fa06e45ed81e104e229f20f0c74702da0d0c942925b0162193c9a38c6c837309cc0bec11917be05cc5bc8099158e05b41a187cf171a16c413a8a7d20fe2eb404c857b02322c5c5ef81b9158d05ce04c857b02322c5c5ef8ac702fa05cc5c685b10373276c4e88bd282e705cc59e80990af6046458b89e513c209c453e891f04e62f6a0becbad02e6046404c817d14fa09d413885b082fb2cf408c8bdf01324bdc563417382320264135826f0b61046604c8ac70af604644358173010229f40be932d2a2205a45e98e312f5623fc8d281b906de2eb20dcc57b023205cc04c817d2a2238c411b8ac710d64cb40b48675298e45f20bec17d023239a20bec08114fa05cc3ac811917b6026456389e513c209ac59e886310362eb4925851b2c1905ce04c8ac7178614d45bc811917b6020453e924b121222540b98b8d06764a1a0b9c099158e076c5e1853516f204645ed808114fa492c47f91a52b5e444c5ab411984e62e3404c8ac7178614d408c817316ae0d14920417384e62e3408c81e116f2288c04c8ac7178614d43ef857b13c6578c4c9915b297203ac37c87592fba2f2c9108d2902fa282c0b992b50371078604c8ac7178614d419d9240823302645638bc30a6a09cc5c687dd0cda09d453e87df0af6278c17d81192fba2f2c91081e11326245437c817316f20cec0b6907f0cd62eb20b9c173047d078617d857310965d6ca9e912e823309cc5c68099158e2f0c29a92291206446c08c41738cd2474a08cc273171a09d453e80990af609bc59e866b190a4bea075c7171add02660c489e513c203ac5ef87cf03c22f6c281827104d629f459e81df06be03843408619175a281c5e9852127a253a44f894972ff623f440d80390b8602648d688eb16f247244d981732b2e024c4098057075604643fa450381d62f7c5c6813716ae0d1c9748533178507860758bdf140a2eb41398b8d13fe28ca075c80103c603ac5e9977d239e091c3d9804b052a04bc99740eb8af616e427b81e10aba5bec0758bcb280247720f0d39916f205cc3a8857b04de09ac5c681e110d62eb429897830a064ccc5dc48018102078c0418b3d100209dc3ef817526325df41028bad17a62de496d91e91771200659e8a7d03be27944f082730fc62f6c98c977d175a2f4c520880110362de22dcc08114fa286459e80e10b72240c516911b17a65ff405891ce8b735b7c2dc89c517b528b60408a7d14322cf40f189e513c228b45c682730fc62f6c98c881b175a20045bc4a2d943202041b4962304ee05d451c4a1984d64e645c68b79145a588a298c531178528162bd8273171a19bc06b8bc3140a146c299846301d22f7a502ca49140a28645ef4a498cd6271251fd2a917ad28669548bc317ae14cc9744a058cd62f7c1a3834916ae04dc563466b97ae1f7413a8a7d03be19ac50c858311fa240c8d6911b140a2ee499e80b1147e2b1c1a2833b16ae2de43ac8a230df237bc12789550456292459e4a3f8cd628e61028b79145b04dc19c8b56940b19ac3ef91e9140a19ac3ef91e90d12278c19d8b790eb2288c51b8f29001928669748bd6940b020c56349db82de1f7413a8a7d069225d24e8cbd713a255a45ef49d18cd615443ab984e938b09cc5c645b1938a2f6c5ef8b8d158e0d240ec87d1010229f495592e111262eb4414929f13a2146c2d88bd293a3152ca7592e5177127165ef8b8d158e4b545eb499f84f25cf24cbd5e52b8e59b438b8a0a840b4e7c13a8205308126069548bad17522e94272898117521ec43f387df16fe5f544cf98851472608cb33498184e62eb45d48ba509ca528c5bf8a39084604dc911924530a525f61a480bc8a6f14dc21149638ba6173c87349618caa35b24afc10f1bc2586a02ecf7700ba41d249ecdd91f81239637f88e49277398c7248e66923f206c9254913849e16ac90c47a18f422446a23824e921b15044ba48f9a606093a47bcc5730ce53ba47ad5e513a10bceabb82f28f8b32b43e248f385563a2a472ccad312d238e02d83a3224a259246dcc01180e4bd456748d98f3215a246bc6af0019235646a8043007e3b0246ad3d71e491a363468df91c6600e474840ab942200d4055912090572a54415811f02791e366a08990827717ac09d45bfa7ca02ae05581d48b53063c55c458183e623f223dc7d12e7216a220bcaf717210eee2f59306875316440d0429b9a7626420a3c163280601241d48147269e031437f8ff3053604f20a3c3a9028d054669d824e828f051c1f69403009205441dd839905f2320c380916923ea5e9c36782f482a30f340a843bb83760be20a8c3bb20a63a8c0a88bca8777415c78c905311a6286460c43a9828e099e042808100b626440af81590b7d051ea0880492d96500c89e85a5028e099c04081631fe60a6c09e82cb02c604740af8049104e2bec5cf8b8d14fa093ca8a93b5105a09bc5dc92c917b50a6e09881212f19099e0a38049073e5044a018453025a058c7f9929f162e41520a3d411009244f42d39403011a017c0b1813707763fccbc6412580ca11ea08ec1ed2322) (ReplayFast.packedGroup 6 0x5d949a68845024e058c1bc851d1a2e401c1e081551e3e5c8c03441279d7a147c8038b4120623f6c1678f88824b03b409b8021010e31a49c280c5152a1fbc63197f5023a1bfc1e68ebd31aa08f2043c02101da04bc09a813703c60a54127826b010e61fc0f38244810f16b41118311189e5dd2010c0ed026e078c02d8021010e0a54092812704ba04aa093c081024e033c0f18137026a04bc0768087024a05e40d181c702b2052c8888b1b07f505e60e482e112e616cc63e4127824e04940438295004203b409b81e300b609bc095c531220a059a093c087024a04bc09a8137018a020458c812704ee09740d1815902965e9c0a685a32e460e1cb5341279cd204d4b6580870eaa049414a802101da04bc09b81e3220a06ac5f6817702f6086c13293850e220bf422b4125826a02040928127019e5b2c0174127824a056c043812f026a04dc0408b1912da068a092c163010e04bc09a81e3024a049c0e482e11c3a62fa093c081019e056c0b180ed026e078c02d81d5024e068c0bb806f04ba0e849818a3507f504960ad8087052a00840978135026e078c0929787227a168c2d2897313aa068a092c087052a0084c5980870eaa056c0b182950042078c09281d502f6324417e8b90824b021c14a80211f65042e3bf8098810f042c043802101da04d409b81e30102049409596cb005e1f749c2824d03563ecc0bb817b04ee09a4c6495072cee116c22b412b825e04d409b808100b6093c13b8c6705c205240d141258216021c010812f026a03140f1805b024a04ac0ba824f033a319c06b8a17073e397403682fb2d36613c196412b826a04dc0f1808102b22bec0e48175034504960858087026a04dc0f18081024a056457d86b10392068a092c10b2d7e020c04380c500da0bec358824f01ae1254648832c8217021c097813503c6020402d85ab033a319c06b8f57142e042c2bb83f48217021c04085ab01ae3d5c0ce81e300b604bc6338a1707f5021e09781e3026a042c1b8817b024a067401080c50492071c0768137010e321c09584630f4104ae4b3846116922e445d28b7117522dfc27183392c45021e092810b018a04d4097802103c60dc40ce817b0492016c4da81c704760b840768137010a05543a897c9010e117c922408788c658445b88b7f16920ce404341258216031409a812f0042078c1b8819d02f6092402d89b5038e08ec07681370f3e04940bc97c908be21342d38b01025505e69d583b9078244f42d394b502f20becae69519314505e63fa93a70257147c61c8a86824b078c097813502160dc401080c5033a05ec12481c701da04dc0c484630f3e1e844b384d915da3c7475d906d0da64132085c24703c600840bc80ed28ca04d409b80c5010231e40d585a50b6a1e74324817b0256613c6c7810b05f60b9c2318967094e2bb463d410b826e078c0108c7902f202043ce8649309e363c07685b5296a06ac322813517da3ecca3280c502a63af48e9810b010a04942f741798496190463c402182f209240108081026a05e40678917026e04bc0ba8277005e0b8413495df0132505c3bf40218102078c09a819f02f2033c57d8917026e03b402d8c3b0eaa05d413b802f00420784648895108d1079e1b88d3b029631f20bcc19f026e04bca0c813503c6016c127837102f230ec63e897f029634ea0bcc137025e50640f1819f049e03b4062805b02f209044bf8a1703ce4d342da94b50a3607ac3548c0f31a907ae17d95190be5079e02d812f026a067c0f181372832093c0bc824112de07545088371096905e60408137025e50640f1819f026a093c1b882770a3603b4062910f0d061fbc9ec8c6300da03a437f93a702f230e46794179a74e6352085c159026a016c54a88650256019426740ed81da020402d812f026a05e42fd87ef1422190c13b817502160a540f3824e821704dc04080ed0c8609dc0ba82050dfe17ec18a805b025e04d40bc87ef1422056c0b180c503c6042c19783cd078a0ccc80381ea86670f34b5f8c90865f2f2c37f823da00e1c0a085d3830b7a261a076c05b025e04d40bc85fb0fde28440ad81630c864d7409b80c503c60c441398c7d065e08f42de83330eba0ca43b1875929c61bfc12482471c9603b4269876108ba17041cc810b0f89134e09b85fb06220cbc0f18135025e05e49ae864304e60ccc06282490eb21bfc0ad85bd0f72134c63e81630c4e0f348038bcb0e073d4c74390f91b5a3e1a199c31100b61fbc50883330e0a169cad983790e0517ee3218179025e04d40f185fb23223c0c2bf464382f204bc09a813703c60b84a6d8ecd27b21d7493245fb810209dc0ba812f026e17ec127832f0c861f723fad3872351042e1fd95e7160e042a3e2c6ff0f891f760978137241e22ac8d447cf855e3e3a3aad2a3029a04bc09a805b00de440c50881268ea304bc09a805b142206bc432452d8a5a3ae2388c05b1c3d1b563978f4681d703acc1146d3886e1d52348c66d0d2105560aa98d68cd7043c4a342eb838e0baa249c7110925107600c841c8b731784ac8449d8d5e12721dbc665076d009e01280268b635dec6694533886e3752298c1630da914768828c9a8a271b4ca96431f863e2faa281c36919150e3e02d838e8953176458843ab80b625aa178c14b1a1109c61e68c3483d707ac6ef423f80b614720f0c2011ed1)) (q (ReplayFast.packedGroup 6 0x88e33680210c724aa43378568834754fc88892a31f2e212a0ccd5411289029e7ab80a70b1e020413b8199047203bc92a87b3035609a20ccc627014e163c040827700b606640318263011207bc68141998346029ca178223230e06640628ab88447189c1f780a70b1e020413b93ab2eca10920ccc1890332029c2c7808104ee068ca17918704463fac2c78d830a6d088e99d968e8333189c1f780a70b1e020413b93ab034650bc03982fb14861f24bb28425230e2e8c537899b16fd029e7ab80a6819f033c24740a783320204a1781a3230e427c11180a700565e8cbb284252756094c13b8379004234cc46c4253a85e06640d19187213e088c053802b2eca10949d580810746016c62085692cfe09da111c3ef0c4d068e04080cf0c4d029e3138199285e5d9484f9187280a016c04480a7152906660cc85d9008e34e402d81a32eca26e426b41a383323b6c152942f210e3cfc5ca92de8333011c69c808100e6181c0108ab903322ea45d58a6f2d862e94c0f95f7269627c433c859f174506665ca81a3008e34e40408607044606640108ab9034604c40238d390102016c303878d1fba094c5508aa526962a9a129c05b0346011c69c81310f1a3f74a17967d0c0e2ea42728cbf29c2335a111c13100b601cc6618cc5154632541118085197a1e347ee41a382c6068a111c0e30cfe1eb20d1c0470332068c015821f804236220d1cb491fe23af20ccc0850c4d00be0178021158900be5e0808114f6075c0cc8bc90132136c0178b7703462f5429a914511fe46943d291cd04462d520d1c02f16ee06645e480990e122f0426d81890b1e590c0d1882117a1068e2c78099171600bc5bb808114f62f04ba08bdd0a82094c412895c805f06645e480990e122f0426d808114f6075c0d18b550dce00bc2c78b8b068a0c0c6ed402f81322f040d18b550dce06645e484db010229ec0eb818917aa21ac29a91452ab200bc48088ff17160bfc46e893f16ce12dc515847d08fe2f745e882bf148d068e0cc8bc901321c245e084db010229ec0eb818903462f742a087cb0dc2087c5ea914524de46d44808bd10c0e238425a81c116ce284cb9d92cd0ad2111420983a727e62edc5ce933125b9087e0d18bdd03322f2404c87091782136c0f7858f1716253c1a482fb2a92254c0a5982302fa2f443dc8601030a0cda0d1c21f17aa1f848898b8b0eb206645e480990e122f0426d808114f6075c07595491b5e1b7475a86910345087e8898bc103322f2404c84db0af614d40759549043d0afe0c287630a2a4b4c3d4856907fe104c9c58bb684472f7488992271715066615f858f171607bc0a6805b0132066417d83032a922d549c195990e325d6c425841d02724f2c1114199810229ec0eb82bf0b1e2e2c1e08bdd17821504370849317a20d249ba88931052066405b85391755124e1a487d104a90f069a782bf810229ec0eb8bc117aa14d415f8bdd07822d5424a809910d64514373955912022e2c4a487e303da28ac8c88b6705f654ba1e0cbd51782124c15f8bdd22262e2c5e08bd50a6a020453d81d72452242444a83c12a92140a1e0c2bf17ba2f548898b8b178203ac9138b76857f2f5415f8b55092a4754484889507820bec189937517150f065ea808114f60afc24a81d723aa47345bb88fd118a2d540a68bc100b655dc5b384d308fa0264741954903da46443d887af09aa0e9c13591f716764b5c5db83c11321134e8ea890111ba2f0429a80990dc212da25acbc10a6a28c45c5449597aa2f04249c4e501310afe5ea814d01322f04374834b0a6a020453d81d7141e451475f84e505fe240447f874326822d9c43691a50e320afcc6e819888d308dc7d84461ad4653548714151961602140af815913222c540a8445b8032008c10d89a288af360c9c043e988aa42121e2c67f0fb24e2a199d2010f050cbe84f8bf5230d0bf6161813c85cf54fc37a42b1937a1d7a14ec08500b6042214ac02109dd092e3a391a9241e1c1c13c887f056108f60b68747088d088e0ea8a1f07d10816263829c83d70a947e341e78736124cb0e41e38bee48620f0c187142d071e35a87e3010206ae2fc827704ba244a09ec121004204f20d1c7990b6e1e6a0cfcf4525be42320bdcb0f11ee38420bcc1d7016e25820bbc021085605dc2928abd0a862f120bbc17702f614fc0bc8bbe833b033c3cf417b82ee2b0c0bcc51b0b1505de215981e826b474c92e856c825f2eecabd8aba82575f14558834916b9049e11c85ba824b1fec82d40eda1b63cfc15c905280e30fd403883fa814b31c449d4087ab0648448cd4069a0823db41b28e52805f137c865920b1fa900860408135004209cc03480cf2d9600bc08e4069810e016c097813500d2284417081c903c600840768137018a06a463380d713f2285c052808301d2049472e83f7233904963f1918a814b1bfc803853d21c1021e040805b025e04d40348a1105c207240f1802104e603b409b8fb3049e443c0528ccf28ca1694bb28979010e4a9c2a9884d2c220fdc72e88e4810f03b40348021049e443c2da81e30102016c09781c9014a19242d6813505c2073c3e18a11199e47ec2bf805b06220de4aba8d5880d300841358137024a071c0d1805b026a04944da817b02ee067c07681370042021c634938504e6031412388b3276a4c0c2d685a50b6a) (q (ReplayFast.packedGroup 6 0x11c0b1808100b60234b58912500c60a541529113030e189c13b81c90ce219d433282492d9609341658cd927e633a481a966f053d072614a808102c6011c04680632226061c313827702be2bec0e496b10746030c58e932f0af26184165823715fa0a8c3f085a72e4611620c3c1590102011cb58829502be058c1d1808d00c6321c010834102a6444c313844f1a9e133c3c5827712aa061c2a68459a7e65a9a227c6270df21bdc889808100b609dc242932f049208ec98e860511f5061e1d18afb224a061a214d7d10fc615a2213cc0b1d190f069a28110866f06f442e89b285c350e437d86c909a10a8611c932e85330a640519698845f05dcb3441c78d5e569a0a8c22517e10346068862702a2012c0688c870102016c0d385d90d621ad435795830c4a365411785490bee3ccc1d1912509521e04260845882a303442ec81510bee18920a8c0d1034e17640a88c871b29054606885d929e2071c04091252806016cac1862713724aa40a841c7810235da0a8c5d90c4a17d451a86b10d32560c2858425218e13747688f3f217a557c86c410d8076458461040d18542091c0a89245085617646f781a707e249748e9804f07d6016c117844f01a21d9c9a791ed054a04c4416849d038e1874254810d04de18acb798bcb24cd071e02d81c708be481c0568c9c85430204150822f01a20f042d5415182a20a86117911301a10546040805b034e176411782a1026204e4213810d066e188413b85f702a20b8411c8c9c884f1764903826f14190f06040805b089e04e409886f70bb2091c19b85f9240e25c43429213038d0cde04081a70bb20434ad389d285430344117c05b045d069e0d382c9054106960d2894d1b2d0a862ec95130bb209cc18a814b2bea186c02d934d07810a3e2e7983084db3f4c7ce90cd21b2414c2938f3e845f1764c028d8d078218820ecc1dd03b22982035c67f00d508067bd807c838f2684c2741bfa21a39e20d5c68100d71f4c353405f80b20a9a012c9770246129a00ec46317490036012801d0356175c2ed805f038e01ac797800d163a169c10082cb098e0a3c27181be838f093c608845c837f10ac152804b19f24e041fa917a80d7175c01180c92651009600e85f900ce175c3cf805f0106197c9c981ab0aa205840ea80750ade093c06485b0803b00740358024803b169c02f85d701862c740e3879f0a36020c7e381bf0542472c00e8f2f23ba635419b41bf80be169c7e385d701862c740e385db01063ffc137826d04ba189c12783cd25965bb42b9945308562e9a035c1610d56197c2eb825d049e09b42fc806700ea2c540ea879f0b622c12012c5a700be175c3cf85a5255e008c01282450542093c0358e1d0b6202043de406b8bae2c7446085a700be4abc01282a100d60bd42fc8067037e1fba0e3c5f9010609ac32392af118221dc012806b06ee4dea0d5c1ab0596071c135830d1181071e0d582cb0bae1e7c02f85a50102071c12e81b9049d071e26c80230f7a4c5a0d5c05f272659fc02f93930b4e020c00e84990102017c2eb85a5038e06ac127826f2bc250a20e3c5d70f3e146c061800d00be176c2e0808301624b14a2992132e0a4abc1378627014e0fd40e5975d045e49343e481c71c8a464c23780532c664e6c03f41c7ad1e2e94c3990390962416a00ec5d7003a00ac01292af285209b406c824e80bf176c2eb85a70bf2020c02f8427038e091c04087590f3e017c3e48f031ffa3ad451182771e42478c0b48759066202c43cf851b1ffa3ad421580d512f604a416182a51c6a2e9a213ca231729017e3ac89c2801b2e541e6800d0bf209bca9f92b12422176c648400d8d5e109c358879f0fbe10a43e3875700be0f3469f9583001a212464885f7092e460cb5a4497a3f64772214c4270d622c72213c05f001a0f34ac1805b078217dcb6a8c9080bf003435887df079a560c13a805b224a500c02296b900be17641e084a90a921e04a7184590d96257a02fd4d100be09d4892805b008a25bc35887df0746237c3cf98411a5e061c471400d801a0f3402d86af0d621f7c21385d92b06152421484a90eb20f3493f85f715c2427cc1a98e300425a3a214c5d90d5e1ac402d8d6a884f1ac43ef83cd0f32610421391332da6006c13788f8884f0f34ac186b130821f7c46f800d04ea34fca1b806d224a0e8c24c8427021a431c5a4400d879a10a4a1b800d0d622c743ef88df08520f3435795831a7e058c8fd8c910bee4774b5a960b04e1003621487df0d5e0f34ac1805b001a17dcb988163192110a621483cd2d7d10a635883cd08c6117413a85510852125c28f85f71446277c489451f8d62288c416824e88530f34ac1842900464494a3a8c9080f307bc03c451da34a0dba28ac3b508264db2277c7a30f521a9a271c0631321136613b92af2ca22bc226bcf191caa3dbc82b803b00ae250a26ac0211e45134e0fc81ff1df912d68458f77297e397a249ca8b15062a345428a5d0e1630aa111c49304463b7a24aca5b14f214ec53f449396165e1c625448fa1ba119c69290ac883b300c2478bff083a4aa4602448f8ece2ff45ab846b8dfe55f426d90da883b1d9c4ad8bfb01c619fc4ad8bfb03d24a7c92a814d08ae152c3d884d1074e11f4235932511b50f0635a88d6866f0cfc67942bf846e6322134c1c9037e01d2129ca1717c9) (ReplayFast.packedGroup 6 0x5bf45328a7914d62854bdb90fa821f000c7ca824711aa3c94016908b297a20dc3f986991d82004413a908d1cb65d542cc8613079a4fcc02396b080270c5c00980031f2a091c46a8f25005a422ca5e883b110e1a6404b8ec1207209bc0088073085658448bf80b730fa5bf41a9834d0132043c7fd89cf21f60b140708be0821f00b48458735210d004e0018f95048e2354792802d211652f441c89251076221c760903900225a6c13a8699211a423c90282b90eee004c89d40978022423483d86311e4a3b048c3975480bb094412e84b4805b0174008908d01a2423c30380031f2a3c946e58099048e40e476082b90eee5a8c41d8887005a00bc05387d30856421c52c871f1171017604b85f91eee397c2fb8f7b0bca3c9401d8011211a034484785d300063e5412383b310d240e4760883b05721ddc443802d0c0e189c04c802f079a017204bcf2501a2423c72f8011211a000c7ca9039238620ec44387770572091c760802d0c423c940018f950022423481c82471d82034484782b90eee470c41d8887005a174c303802f0c4e02641e6805d012e09743458f76812f034484780031f2a40e43bb82471d823c9401d85d3167e00340418f77155a015c43491650b3202dc6b2405d8d0206ac49791ad04ae47248b2402d848e034434c827504de4ae48639465062e288c009c353016e29fa008c00304923e52001d039000642341118ffb04563c94159805b0022423c2e980130ece00b48458e412eee1a5c65488370b361afc7e087f30c2a42149f984551f7640d430188f4805b004c3b38f250022423c001908d04463fec159822b0d62175c0168b57240e0b2c34b86bf07d100b6001908d0d62004c016841b211100b67928011211e174c001908d04463fec2eb86b1240e22bc41d8887106a2104009876705662c2c12681e31d8201740c7830106a9004e001908d0026093476040139e4a004484785d3000642341118ffb0566372c01f80932e2e20d441e883b106e1af440a892d10f21fcc0168ec523ae3b942cc859d0c6a18dc009908b1c821bb430887cd0ef210c43528937125e230c8d68441017a341c1a486c305ae0c1a009cf250022423cb8b88350d7a00b48eb907b1d8a18ac009883d102a00fc001908d148a4fe404b402d802600bc18c8fc106360c5c0098f250022423cb8b883b10f224b441a86bd0126174c001908d04463fec1598dcb005a5e2c10282cd043218fc5228e41060e043c340867b046508667928011211e5c5c18b802d06323f04001908d0446004cbc58205059a0c6c41d8879125a20d435e85d31ff60acc6e5907b126a1a0424c8307021f12641b5833d08621aec376402d8006423418d8f250022423cb8b883d102a20d435e8093007e174c1118ffb0566372c21580bd27c60cec844844b20f624d434084990615004e7928011211e5c5c41b87f3007e174c001908d04461a64358908b1c820eec30885ed14ae3dda008c003211a00447608013005a043c35686b316126092087c003211a3c940088ec1002600b41118ffb056603448459777106a1af4762862b091641ec46a883d102a177433b97b1012f10ac9f19088805b3c941118ffb0566034484597771076221c3b3879506a6063c8444013862e0c64a578fc08023000c126908c80073c9431982a30022397c81c8013021e00b47fd82b3012e423c068908b2eee1f0441a86bd046a475c001808f20f6484c844877b1aca0d4c21581892c35025e31985cf0eee025c35e82350006023c896883b1072221c49283532382062421592c4812f1ddc442892106a647040c4842b12bd00b600881631cbd004e1518f250b9e3b0446a941d0d7a20d41054011a0723c94151803b0b9e00b47fd820b106a1af48eb907b092e18cc1188681046a025c0478013001620ec443886110821fdc2548ec10096372c1598df500223f040908285093a166c10c8f77185a096c67c91ad0c3e41d224ecf250076173c10588351082012c0fc890b0982422c068849c8983022c2f58f7719f241d2142c2cd22121272008c2b3046a025c008800b046236f4142854f05a61b1439d825a893b3fec79282b30076173c1058839124a20ec443908f0eee47041a9842b031244a407d93dc805b3c9401d86330b9e40e401682a505860b248968fc1211e3e3441a402d89523b0481c802100963c9401d82a30c66173c016908f01a2422ca6a88350d7a21041188251093a3ddc8a382cd22123f046ec911f210900b62548ec120720084792803b054618cc477883510721af449282352382023c215802c89533c9401d82a3283a1af441a94d52116034484788ef2071125e792803b054618cc2e7820b15ce5e2441a842b0d7a507411a8ec1011e125c13a802e892f2c1481c877b21110df6c458cec8547131c8478f25092e3fec15b84c1062e18cc2e781f91b960484267943305460df435c903906361ddc97f8697106a20e449284a92b29133e1668f25098e423c24b8ffb056e4bfc41d8879210e1cc418444978982125c760804b05f9131e2608317295d13067e08319207112a67b18498894f0f841b2449da11e0344792953f20ea4fcc63f44998e421cac3978410892f08ac4d3445fa7e60fdc53643bba0ea422c9f983ba88b34a049c4924a889f161c2c487b12b850a7e36a809883932a4405b8adf15dd061e3b3815902be))))) (q (q (q (ReplayFast.packedGroup 6 0x5d541f1883506960d0c1a4818b114a14ccb7b840d0af6163ca73841d118e0b24476925f1bb23f4c7d687350615083e75b8f1920925a8c4f48631012a20d4baa83e3114a1f3407f82552ded080e10c87670462181c016807307f602e410b85c3294a146c1e6804f0042080c6da8e6b1d6e3c6482d80392d4611bc64487690ede4c1c41e883700aa03fc2f385e911d21fcc0f983d10c2e23f447091c509ea131427942038c0e170c3bb8f471db200ec230846f0d1620f441b800b1f0a20543f982031fb65e44b8f8fa484071ddc2e1860722560a94161877f203a185c185865512f902e62298d630352168c2b48081013b06a49098b0528a6027492a80790b0a0f2a016c231294a0f34101802d028e0fb40408777216617ac05c84531e6502e67a386071db200fc05c9306840708c42e186070ece0f3402785e1248a50fc2c883a5085608cc11a83fb06fe17ac0a384d3050e0a8c10190bb1d923f3c79b86c7041e20d441b890b0fe61944692420389a61d9c1428ea504063bf2151c5e128710a1e0b18ea2850b18c42f5837f0b860a147498ecf28c64bfa142c6310bd60dfc2e1876704063cfc79e84bd0d8e20cc48585a10686203c45383b12881080e2f5803f040508d6922842b009e17841d28591287e41148538ec71f923cc401f82ad13d214cc1a1854b1bb250048544233a48a10ac02785e1074a1644a1f82310b860fb472a8e471c5e39bc71b803f055a27a429983430a963764a008e708463529411a825b046208cc1f590450eee42ca119c23320ad096e87183eb216108d6a5283cd046a438c1f88e7904b60344873425b80b23d142e9846e846b529410b8231005a051ca0182338eee4392118d2450856013c2f083a50b2250fc068905721823b547eb8f430b9e00fc15689e90a660d0c2a58dd92802434210bc3a700e60fec02c82168433414c3bb90da842f03441e682170eee172c2378f18842f0a9c7a3420380661ae437d410f800602a664380a9021d063615c94088153088c0548c87009e063404c96bf073e5f74735842b01da3dfc86d8f3f21ae436437987770dbe4ae42ca8699217a1b44222879e83375634243418d809e5b4c04c858f0446321c735929f2d52156421592991d86615cc3d82a509ce436c79f90d721b21b8430692b88153013c1cf842b2d7e02a40b182230422321c04c8e6b031a066cbee80ed21b63cfc86b90d91da21ca438e877714b24ae4319862f0c1a3e74201825d165d066e111858f03d24a64c2b987b09ce093cb8f95e6831b013cb5f839f190e02640108453025a044c94f850e8153321c0548098821f5afc08540fba38e098c11040bb80c601bc1fd40b982c61dfa054c77f0bb6484204bc5c528165dda045c0651fe101de2e18f4480bb013c09e402d9cf2611472a401385ca0ddc1bc832a80070044846802d2116000c7ca82031e4a091c81c8ec12d4620d4420801304a2097411c823700ba09ac7bb85ed042e01441d58991067d004e81c8f2500260acc7fd80031f2a01dc21582470022461c84f864b280a5844232908d1e4a3b04b5188350fee00b484581631cbe4e7483a84710fdd004e03b80031f2a091c008918728ca0c5c8468f251d825a8c41d88872072004c045834f06d239a2045c0770022004c8468655005d01de0018f952072004484680770eee423c3b3824701161174a32831708c623540168e5b1e4a379c8428dd904323f0203bc0031f2a091c008808b08ba519418b8463211a3c9476096a31072249441e880b11aa40e4016908b0cb629642ce862f00ee03ec1198189012e397c054951501720a94159912b1ff61fbc69189ef08e241d205cc0031f2a091c008808b08ba51948468f251d825a8c231831700ee03ec41d88872072004cb1e834e81530044846802d21161a6c18b8f2500063e541238ec12d4620ec443883510c2235481c8e5b1f825cf41568dd9050e0d3c8428359280232a484740778022423479280031f2a091c76096a3107a205446a802d211602ec05c800b00ee025e0018f95048e062446a9039005a396c7928047012e423c6f38341127a421204bc011211a3c940018f95048e3b04016908b0db6043a03bc011211a3c940018f95048e3b04b51883d1016235403b8e5e811700448468f2500063e541238ec12d4620e4492883d102a202c41a88d110821fdc46a9039005a422c101809720f602b4a328443288e61f423284f7030a02a405d916f0172063c0c6818b0336002c04890890cb629647e681210d3a1a6c2ce862f210a123425d8f9b011625947bb8e5f273a5bd483a83cd254502a60018f95012e41eca328317288e00448468f25048e3b04b518839124a40e40fc82310cb602a4119818f175e2cc40fb891f175108ce07d8011211a3c940018f95048e3b04b51883b110e40e4009963d06a108c60018f95012e41ecc3e8011211a40e43b38777211e086616386fe833740e4008908d0eee423c1a582c71691025e008908d1e4a000c7ca82471d825a8c41a88a511aa18c40cd80950da6103c6b2915d21110176016800300ba3e52009cf25005a422c0098e5f0d32396c0018f9529aa0f6441b90750fe65c7c7bb8acd2ea5004e34c80031f2a004c4ef8247012d004e81c80131e4a0acc087c1631ff5004e34c80031f2a091c04b8273002209d4016810f085658448bf8013288e) (ReplayFast.packedGroup 6 0x86c09f8b47061e4054043817d005e2cbc340828503ee2e84c2b92ab0a8211ec3b2888b17321c942048a1516dd07de1b4821b027e2d1c187901502fa2cbc043802f018a2adc0ee87d72dce265c1198b9703ee2dbc5918b99070a0dca142c36902fa2cbc043802f0e5e1b843b28ba1132e2c8a09fc0c5156e07740f787d706061b9cada813f1b5e22345cc87a7127e16345238ba08437031455b81dd03de1f5c1b48e610e3215e417d830f1b2e2d1c9b9888f0dce0d143e3886d05761f8413c821b2f9628ec0b480f70fdd09563a391be844b0d7c1d6419fa24a018c6b4417dacde05f417d8135033d086e55b8b7d30ae24345d0419facde0bec0438b9b0042189c04c8b7d156e4b545d089971646234cb11417d810259bc892817d043635a20bed66f01020becaa991a920be1efc0be8e6d275201cc5368b931736573496e417d818a021cb3782fb241e09e40a5817d030e0902043c25504de59bc0a5873d00b605d413a82fb010e560c2ed8137044a05f40369125033e091468d4225acde0bec39e826f00b6021cac182250bb20bbc16542258bb6000c2ec81370b8209d48d4982325664abc006805100460894122828528a6247472a428582ea093a12ad66f0e7a05d417d94731d624b2cc1182790042090655b8b6f174210b45be419f8e7a59bc17d8003054a10ac96f8081074644940ba805b033e090401a806323521ee438b947324fe04dc90282251e3109060018699085600dc06a8e0308ba18cc4ef8ef2846b0384192844710be0b5436142338c9e5e642ff423183ae0774577421d879a53dc087417b80b64fb20bad2a90d6205d4111866f0cda05ec2b48099202e435439a90dc8433321c1654217867e135a015c08115f5006e015801b0541083e10e82da840705b40de418b8e16090a0b9c777051d04ee591932d30ad04b67498f45087e3d0208dcc8f1e7d03fe1c693f3312e589c7a18f0b1e621cbc09d40fda16254fc7c140ed8dc24eca074cb1f0ef9031e33896388177183404c40a18caa05ca04ec04f075101ee001810f005a2c2c03d8033021603a43cf80a1048e358c09685a30cd60fec04e8561085225040dc833e813b5c5404e40a1a69e03a47e5879f0176026417d842914aa093c040827704be08dc3f7963f0912139405040bb849e058c3cf8445163a016c1fd80a1179647741de814d02c20a6c26a40a19da242f486c80ed0a663cfa03dcb0b0f3e013c2bb85510856176c1d2960907d6632c310909b00f617948fd90db215642f486c8f7f219a0dfc31885cb03f65322019cb0b0065026e398809880673c641e681471caa4164019905700760fec2e194d5107220dc49287f3012e026c9838e6b248a10aca6c8f912e3e1a2c7b7409b8c12026204bc5c3018e2b9a019c1471caa0fac822805920b20f3478c85cf006501ee1f585db0f3e2c74b04924f0aa2426c94c956b179500ce2378e54805b00b43b3810f079a000c5858033012e01ec3bd90d50dfe0a94164948b28f2173c104809b107a1cd440590dd07e20fac73a8bef2159026ea45877b28f2173c45788370fe6026c73a83f107da43747ad90ac8137173c457883b10f220f440582b30ef60f3401d846f0d16457c18480511f0242b41668603044d01ee82a9053161600cc04b85e10ece50e437f90510592128403d948a812f066c3f6905a812b048cac591ea806741640cd803305920252019c0330335025682c819b248a178486f8767291600cc04a9401264e1b34b94850f00b61a1c9d691052c39025686f90d921a6128403dc2c70042143c2c7844f2ce500ce3b386fe805b043c001802d294a436482c8231009e3d1401990c3074a0a042f090d321ce129435f872d0572025a019d4a51e8a436482c82310c0e1d9c0198fa300f63b5c22980b901023ccc1fd407b8b925294a91807b106a439c35e859129623f62019c231294a3d142e490d920b21d9c0198ed7007e01ec87392450b2210ac7ec89e90686376415190d280f71724a9188370fe600fc70583cd0ee21dac3969307112e185a019c453014213aa016c003021e08c43038767009e170c016807307f602e410186dd0bc249142c883a50856083c03d8ec91d263a9401d94d5055a20d435e886101363a7c04a8ecf0d8e0a2401982cd0bca17b405d8e9c80f708c42e1802d0ece181c03983fb0172080c36e804f0bc20e94922842b294a083c2c884d3079a01ec79b8fcf08c20ab4bc88835106e3e6443087f3012a42ec1c186c705120b3407e846d0c2503f630385e50bda3df405dc0bb29650256922805b046501ee01680390462170c3b3860700e60fec05c82030dba013c2f083a5248a10aca52820f0b22085c1e6818b1dfa01ec04a80ff01f9025604a86310cb222c4490834b06862184452811b2dee3cf427b940080f7025401c93ff101e204445288072dee01ec27b805728022ba477440fd9dfa025401c92450856181c03983fb0432510440788a501fa5bdc27b84fb28023cf210ccefd0ee61db4922842b00b60d2c1a18219117e214c433941f1de6046c79e823389aa4c9c36684c9077a587412089908237046c14542198d36357404a86310b865bdc20684f729ce50044658f3d071617a441940fd81fa357404a8039114a5bdc20684f729ce50044678f3d072a01543db418b812a18c401c842b0b86181c28d846113d2)) (q (ReplayFast.packedGroup 6 0xb404bc0ef2d4620dc3f98839124a00fc04b8a290cb5026e02080ef013606ec0688e7b03ca0f7486d41e582ea3bec87341bb871a06ea04dc38d013606ee020826f01de2b340ba8699037617540ba86992a463bec41b90e3222e42c20ddc5d5074e548c77d883721c603f6bdf80fc81370e34020817501de06ec04d843d2e41026e0dd85d5071a03bc01f804102ea1a6404d9379225a12c441c892520a644ecb90409b8dba026c15c860702ea03bc0b98f9103ca41620ddd627013617541c6804102ea46048ca81bb0d16357a0ddc175213e10ac13782e70742183c51a409b871a0104137817501de01b4173809b2c4e10ac21e9195213e5a6421082b70a0a27f499b409b84de0e34020806d2a7e1b740ba869901de4e3caa79535087a4de404c86e1257101060ba804101a2500c8db800311aa026c0dd8163008e34e4a9b8285093e05d434c9379225a20e449284b10466196c86c4285a1b60f3c85942338dc202620ddc2750082026c1e69583224a500c00181750856465421286891aed026e0b1809a82e71a3c354409b82e60104a01800301a205d4119809b203a5a64b9b8fea8137026c0dd423382e60104a01800302ea40540dd82b721424b7a0ddc1730082500c00180d102ea5604b1341738082500c001817501a21a640778f451e8e627c639889d124a44ec78c404182c601020a2c1bb21c901de2e48076808305141e6810f028a0e3445b8175028a0f341c693f30c7a1adc3f387e50f920e9ca39807304ea010452b97dd23525edc1f39662808305141ed8f3f028a0f6c0b98175079a0e349f9863d0d6e1f9c3f287c901de0104a39826f04ea1a646f6883b10f20264a9f872523522da4bdb9663046628bc1c495790c5e18b42c0423382ea43620b9c175071a03bc21e977307b643620a2c26f02ea1a640778233028a0e34b299769087a5dcc6f688370fe605ca0a2c233000610ac04c81450efd08ce13780ef02ea1a641198041050a589c7a28e030b3251fa142d6271e8508ce0ba8699000626041198f4321c65d54b51863110724304492844521ba537c0a342338466172401f94bd107220dc49287f32ea6184c2cc85e50cb24ac47c142339e8a170c11989230fe634944138f3084673d1432d91531e6e1114a3c41cd8b86000c087802d07da196c5868f3082e73494ba980fc81df03bc76c81cd013a0a1c0b98ead003e1a64749809d1bda20dc3f986170e6a3b420b9c01f0c0e1a64749809d1bda20dc3f98cf11d8e17541c681631c5e55bc3458a571d3903be74982850dba007c0ba8ed70d3202741c688d51d263adc8a7877702e603bc41c86310c6612cc50489251d923a7c769865b08563f32077d14f02e620ec2ce8f58803f03bc76c801f013a3a4c1c6828b1c5e0a6c1198d4d1d8e20f4a9f880b1d3a30841e686272add0a6e14d80ef1db2007c04e8e93071a235475682231dae3adc8a78777107620e444389251b7e3b24040822304ee0da41a7831728ca093a14dce9301de0a1476c428b81de3b64749828b056e0a6a145c08101de3b6400f809d1d2617541c688d504ee0da40b18ead1da21cc418540ef81de0a2a14dc1631d590a2e04e8e9301a23b54b13828787b63b4210dd001256103be077801f013a0e342158287232a427c10d824f29da61f4144c0470681086e04e838d050e427c8ca8e9305120f347688dd104350a2604e8287232a03bc2158081003e0a2475682770746093c18983112bd661f2144c09d071a03bc21580a71daa3a4c2ea88d5041620dc3f982891d3a51f47684289813a0e341438ed701de10ac053801f2a7e4fcc20b428781de10ac0538ed5003e027474985d5071a23541118ead041620dc3f98ed10e6a51f4a0782871d8d03be077809d1c5e3b441ee801f1d2617543458287aa7e3a72077c09d1c5e3b441ee8e930baa31fc763401f9da2027400f8ec7079e3a4c0778ed909624cdc142c2b91d6d03be768809d003e3b1c1e78e930baa03bc63f8e2e81df094400f8ec701de02741c6804700c60234084c0d107e503be7688e9d013a0f3c7499477115a211c25d84bd11423b3c9e2932709623b6200fced1013a3a4c2ea838d11aa0a14756801f1c5e03bc25884ad09463b647698ecf1bce11dc0688ed507fa36ac8818e9c81df02747688e931d4238ba00fced11d2602741438ed507b64fbc0328251003e027425884ad09463b647698ecf2802042428480ef15290a1e1428ead1da23a4c04e85f7014e0fbc215927f1db212c4c4e428582c63b447178223013a0f74749838d27de589c76584b1232a427c7678de71db108ce1e985628437379c767409d9da23b04087802d009e2c2c02d8eb7079a3b5c10d85e1248a02742158ea51d26173c15682091072249432e974d0b3218c474f8ec9074a02b40688ed518321cd475682c9149a162c4b498d484373b6475b821b1d5a0ad47688731005a3b040878b0b1dae172c1e6804f1d2622bc34b88390b3a166c49291c1183210ac2bb8ed4843700b4760810f16163b5c2e58eb71da23a4c15c8209107620e449689251e923b3c26a82c31d4a1b046068c451da63b5414094511d9210ac31d41f7879a043a0e6c0d11da904fe17581cd03a9021e06287d706d22adc043873f027e1d5c3ac8c55070a2c8c4ba413f956e0da45d0985725564bb48df4087818a2adc0ee87d706d2) (q (ReplayFast.packedGroup 6 0x18c8928990825b2c2c0cf82231616440c0ba802f0226528c00f810f043a1a3422f80ff16fa2e4c092c7db233d02be9d581131616088c02d806f0c06444495182f302ae23d438c81250bba016c268808f15ea04cc057841f2ed904960ba943101e9044e58582230ce6199c08981a308f1044e58581750c9e440c089962531d9044e33a8b0b054a044c5be8137316d044e215817527e653dc575832308a20274233818f1c9e324a07ed87b117902f60408175017a03e613b80d984462c2c08e40bd81022c2c124826b319205d4017864f017a2df45c98a6d03ba19fc0be965a817b2b3458580a8813f367c00140958d9a025204dc25f046e3452047cff30131017e152809e809b225409740418066058c313810a807f02041d19125006600840b180471fe2061c0af96b115f6018c01f8041023a09dc010827904d6189c9f9824080830204019811d064e09dc99787bf2352189c9f9877f2cde32ec63b8b0306923faa01fc033221252bc63491a9064e335413b4033809a05d434c805f01de0104068803f011e00cc001809b1e8a3c647a3877722ce025e2588f3e8067017c04780ef008200fc02681750d320e34087802d079a0fac0198f451c6e3cc432d8357125100ce1c6802d009a017c0688175021e023c1e680ef008200fc07e80330d32258c10492b9107a39e41ab825a811f0134215945102ea000c04d989e80bf017c001804b04ea01340ba808f242606a404b8f4521b237b441e88a1017a589cb9083cf1a7242c205ec17500060134215895f01a2464ca7c90e6812f023c0d482752426017c001804d02ea025c215842f2c0239144af8ded01a239bc41e88a92189025e02f80030b9a023c13a921300961a6404b86311a0224a449588a1107e37b406c8de10179036600181991c6d02f679f8003009a09d434c8d392a6e5f9c137969501f2128c79e96f91529025e0268f37217a589c43783cf1cde34e4853408f80be000c025808f009a05d434c8f4121be43546f68839124a340485f80a3012e589c43783cf1cea34e48564097809609d4215802101b1017e047804d02ea0e34a0185db021e358c1e683eb1e82437c73a805f2159023e02680d1011e05dc28d8175012e1e7c5d780d726aa143a047c17701de010401f80fd02ea146c02680d1012e1a640478f472572439a01fc03f007238da047c0fd02ea146c02680d1012e1a6405e808f102e2054495883d2e3a081c7a240bd81de05d434c818f19de106482c408f81fa05d4127826f01de510405e808f024a0c5c0968f19131a044a096c0fd009a03440ba869912c644b441d92b9110e0d4c82c412582ea1a644ef82451e6e430c315828e822703bc0ba86991076249cb8b913b1e8903f60ba824f009a03440b9849e809b05d401990e301fa3e843198f430d32093c82b804d05660ae4156901921ca3f5c0b194af0042151c73b89412552437456e9788809b03f40ba824f0066438c7d08f4304ea1a6402680431fee10ac219843901462c1486e404d8066415c07e8175049e438c7d086331e86173c34c8003009a36c40f2842b028903f60ba803321c63d0c12380fd079a06ea07ec0331e86091c04d810e812f066c092403384de04b407e86070d3200cc04d8003021e00b41e68096806708cc08980d70856181c13981cd025a03f434c8033071a07da019c12d01fa181c0ba86990006043c0169655037e00ca119c11301ae10ac139812d0c0e09d4119838d045a589a119c12d01fa181c0ba8699000600b4b2a8147037f2b2461b92b882273d5c0e681bf0c0e05d409680fd00ee09d434c8113071a37b40fb8837085e10e43f997530c2617941198f7d24263e02089c175000659540019245021e00b41fd8baf013202e40bb8112837f04b41e681bf0086043a0dfc12d02ea01dc1058839124a06fc7a58002837f04b407e860702ea09d434c838d1a0207dc5f983df242606fa119d53f23321ef4247422d808a0f347cf41f79bda20e449296272b2638fa0f2d5950572359c49541cd848e073407e812d0c0e06ea0e6c12d013607da096cf1902ea073413780ef01fa016c34c822d08565da4c4f812d315e4914087804f249e3d1c0f283cd0b4e3c2c1438919124a56543198ef31ece0b0c270422d82ea09bc07e80770d3208b4087802d079a196c49187f31a4a5d4c798953f1dd108b60e680ef008238dc01c80fd0d320f7c70185992c6107360e683cd021e0f34303838d29fe1bf4ab041cd81fa091c779817500ee1a641168e3702c63c2c0e682332296248c3f9828782ea01dc34c8d252ea63cc452b8ee884670e3407e817504ea08ca0e6c0fd0d32000c0f281cc845b03f430382471de618cc139817504de02c403b82750d320a1c1c69655005a2e3c79f8a7f167e195c97d828512465efc116428781fa091c779863302ea09d434c8003007a380c119ce45242615c207ec1751e8a17240ba869921b208cc077826f008200fc73c83e1297a0f6407e8836846708cc04c81750c0e51cc86c80032d36016c39690e70bc250fc9aa828715e226644ab85b918b22f2a143c175000650fc86f93550bc209d4a1c8511004207c2142c735013108ce2e481750d3243641ed8233050a3e0a119c09b071a181c119826f06f908ce0ba8699046639e2142d3052ea508ce52b83d9216107962159245053d06ee34c809b0006) (ReplayFast.packedGroup 6 0x3ad4c2b40618032088c01180c52552018418986272d520b24bb590572d1e2b3475a8d7880c34d3c663934f00c24aa401196a90dfe189c589406180324aa42c7802f018a0bec0f7806d05c20182036cab916fe3fe4447886d1812327c0b6816f18a632642c68ca1133e5d62030cb7f157200bc0df8a990fb625d200cc019004649340f780c502ce04d42c7934f02925aa4138966f15a23faa015c0330c4d006694f802306fa04d4b54801900da09bc1104019804607bc09c829f018a0df409a96a9249a163c92a934f04e21ecc2b3966f00320a6413f822703de008c09c829f121e006c734402383de011c0159255023e058c0ac804703de1ecc0118025860e019405540238fd21f843d88f57008e00cc05381ef018a162407796a917ea159c0c1802300ca018c99a93f323520722011c7e90fc21ec402381830a1201940308022803300640f7858d25520094286802328a25aa44ac83fb0b4a350454a820f0849009692a87af003207bc2c6802328a25aa44ac804f07f6169c04291ef0615008e954802307e6029c1fa4023a55205cc5d28b7f024a06fc64f80872cdd006692a87b10f5e1ecc106801907724a7c01197452242126c0e782b501e203d46b4959c80472e940f7858d0a1a11c420f85050fde2a546b483170dfe108c4f6401980320f242d785a3041a49543d781ef0b1a0e745d2980523de0094b9380751cfa143420f83190fde35a413895a313d9006692a87c9018a2ae448381ef16fe00640118065142e0a7c0b4818505f65a3c1ba889310520654170c51b253d083692a87e503de16345bf820d07865424a4285a302ce0e7417d82e10249083694f92550fca1ecc3d887c9018a2ae448381ef0b1a2dfc28d839f05f60dd44498829074208340b181ca841b031455c890703de08321d0cb7f018a2ae448392550f9207bc2c687b10f661f941cf82fb06ea224c414851b07460f2c106c20d07423204b4743a38b46493a1d0c875142d0e7e91791a907420e7c1f68e6900360c5a1d0c0a706fa361a1cfcba51c4216bcc02966723de27b21cbc0b106350e5627f88fc8713015c049438784a20d62141c1410fe1024e3198093007201f43f8880510121af4485881305061fe21b3c0e306cd06de26f8709098606dc0204385a41609f21bec019004607bc14f43738f56292a1b5c81b0b050ce65798339068a2b921aecc8d046109561a18254822707740894359806639a20bac75912a901e60628078819f05d4067433d82ea5ec206cc0d910890b9e173918a866f088c2db427f82ea09fa17cc2a5015d0b9e2ad801e8557007c91e400187aa0002003c2ab000d0b861e6838680230044c2942d7808e20aa129c2531865083e07b8e6882534764094418b86ba062a05ec35f05ae0b6419b401f803e02ba020c4ed2ff9007e5858011008205d412686731ae2007a020c04102ea189c05e4083849a020a065cb4b0996171c5a940af961602bc0ba8626815f0b9c37f804d8cea032c00840418446047400886750ce6199c0ba87eb008205ec4e6820f015d01061118021023a004433a824900e6010480a81751cd2598c1758ce703be2ec428b92dd009a2422020d5cd002219d40208673029a0b82173c22305f1078e30695628107007c05e401182ea0044126824904fe0b9c111833d021500461268175161603bca51801105ce088c24f836b014e020c06781e306b232442ff843b147a62b21b5c2e70446042a173cb0b049a4ab4585835709221e541ac878f0f12177433282e686b303bcb4390530b524352173c2e72b990d5e0ba8d54836b45f40da939a86ab0d7c070839486a711742df9800864f19fc987412f80420c9a040c081025d016e02d8692824b020409240fd810203f204ac05b0129083e02d820e845b020411641d9810207620e4c08103910d460408492819f0204067434f81021252093c081024d079e02d81e6869b016c47d419d810206721a0c05b19390cf604089128677020447140ab80b602aa199c05b0cd10cae040879c864f02041cb432380b6319a18dc0810b5505c602d81708633016c4b2431780b6165a186c05b1db90c2e02d85188613016c630430780b633fa179c0812afd0bbe0408e8485d70204bdb42e780b634a216dc05b0e290b5602d8d0285770204b6142b78102484a15ac05b14a50a9e0408aa885470204200418380b6060a150c0812c6d0a7e02d899c8537016c4ca428f8102514a145c0811a690a1e02d897084ef016c4b7427581022a3a139c0811509096e0408a8284830204544403580b600d2119c08114e908c60408a62843b020453742098102299a103c08114b5080e0408a6a83ef020453441e5810229c20e6c08114d906fe0408a968377020455541a9810229ca0d1c081267d067e0408a788337020453f4199810229da0b9c62727e5055e2878af506650036068800c828b0d6c101413f8246087a057c081015d04ce3188899113a2294492840f1b7e13dca4e412f84ba0e8413b830d06ee0de471d85fd027d04b61818098824b328464f8a97192e325426d870c8227077c11880c518e903e63678984803f020400f80af82ea03e200fc2491616020402d826b04c6099400f812f015d007e0ba802f04ca098c135824916160204881812d0bba04cc089801f073a000c9f9845f16fa2e4c0928b9082670204585819e825f)))) (q (q (ReplayFast.packedGroup 6 0xdeb138002804b2c2c00f8025009a162c94c8337019e10d404c4025803e088c01f802503d2033c1ab810a804b007c92a87b1004a177401f943923ba1ebc05781ef02620934124833d01a202a446a800305f20b1c00c833129866014215854b1a6242bc01b4025807e092412680af04460b2c09080a911aa000c00f801903de495409c842b0896152c36c87b10f660a6c268816700560094a4280fe807f4a7c00f40378006088c00f890f01fe05442ee91d90df5001e7ab842b007e2c2c7a2800701ae00dc001802d280611240a38f4305123cdc03b80de806f00fc003838d006e3c2c0d3923a806f00fc5858f450b9a0e3479f83cd008a00dc1c9889b0fe601947a183f328fa022c774406581a2001a01bc007006e03447a14037871a00fc303803707e500fe032838d008a33b437e9537007d019604f8006807f3ba40038109011a00fc0b18efd02a63c2c1678b5e806f00f471b8037071a019479f8d39011a3d0c91d82851e15022e30180652332057c0ac8263162a0b52031c38d1c8a0adc2b84007800e3cf479f809702060e34022816302be05647ab8b150856018ca9b8d390235018e7a38f0b0e621afc2e88391113e24b447386f109e23af40458f30800f3cfc04b8103071a3d1c022812302c6057c0ac8f0b162a1cc401a829d00c6019401f8ee92a6e001c77e40978206025c7a341039e8e0114001802d021e50eca0183ed17c63cfc7a18f310e5a3d6c48d892d0206311437796050d725fa42578f3d23de0bf436c8f412706141c22984eb23ee0812081c163093d037e77e8ef72281037611d93a28047008c0484009816e040c29780dd01be00243f84171871226ca0a7c7d92f56240c499911b11fa21f48d6890902de148c0ef868110c603841aa89b323925ffc50d93fb292201542f685c3012503be5a292d5155d02b60568557003102ee05d802e815b5f74056943f00661e543b38003217a3cfc86c9601008618c489a802b045a2b32056c46500661e543b380ef015a42f479f882f21b102b6077879508ca00cc3b380d10042321c087875b08ba461c72d8561054e13dc05980ad1c2a102c87188a5113252ea056c1c5218100ce3c58791006602b4215844502221be4068814f02e610540b8834d05b613f4ae693f3303105ce3ca80ad089a1544a4f824e829f044437b86f9015a11343ca814f23fa093a0a7c7910f1602b4068844509fa0fca0a4d3ab06b1044606880ad190611142158033029e0444b89817305ae05220b9c0ad029e0444222842b006601940a4cacd02910446056844507fa053c03280ad089a15443c587910f2a05cc0888b09049e527ca3283b51a2e070ca328089052d05ce1e680ad0aba1134222855100661e54127826b293e08dcb6e8172829f053c056844507e6061a0e1c3331fa1053e0568445089a154421580330f161e443ca824f293e20b42b593ab0d1a3cac1fb93f30006086c1c984cd1c46228c3df8229101a20fc100820b1c6d02b615b8795006609bc28281c301a2143410b91ed0d9e1c042f0814f015a4fcc10d8e232211086eae690a1303102b60a7826f0386143410b91ed0f2a1e4417380ad1906094c33091090e32471c1e4414f84de070c286821723da1b3c38085e1265a1e543c8878b01a202b4122821b07e61b3c9a6842504a60ed468b8855029e016a122c6cf0e0217841fe42178f2a1e44019826f05ce070c06880ad049e4d34212850d105a0914129825104ba09ac33091690bc2085c1e683b502e72f2c0b942178676085a056c0ad049d070e15b86f70df209bc3c587910f2a093c22191fd02e213f423c93ab105a070cc3e82c52322002a137c03300421582019c2b70aae15343ca8910801700cc00540818066020207ec03301f9076601981d8830f00cc0c3425380660f02121c03306a100be019802e845f00cc1954227806615120cbc033032d08860198360841f00cc43540e78066039a106c0331a59078601996ae839f00cc4c14111806604420e4c0330a050716019976a837f00ccc5041b98066426a0d0c0332ec906560199206831f00cc310418d80661faa0c1c033184905ce19f852c82d31ddc82b415580661e4a0a4d7dd303104960f0803482030a1c326986a81eb0ab47ed40f182aa2f2a055c603237a33e204ec09d01562ed42f88b8881571f5487d939b01c62e02053c22f1721027610190fb033d024606f810680f3028c0e24049854a0ce2005d5111cd100060018e4d00f24054a0190191e16170c005900d0c62043c01683cd07da40242f580490002306425d84bd093e4c9c80940499e1640642e1877f0bc249146f7842b1d4622ea005c0492806029c80e989b202e0ffc7858d99203240546439517248a00b47f583cd201210ac22481a10bd60274751977718324a5c0c788350e461ccc316862f19261fdc121800b012252dc1d740a7a032170c78590150e5a029c80b8775095e06347f540a78dba0a0480984a5005a01ec67a40799c9a1c6c80d406d886e354a030d1db292a328c069402380aa015c9e04019814e01b403080190446008c92a87b32d523244566918700f20402053c06d004607bc94f96a919222b342fb9583280a094a043cba1156e4b845be406dad52163c00c806100da04bc0628087269e2b42036c0610032031418996a9037201b4043c223307501b659182c90446) (q (ReplayFast.packedGroup 6 0x8dca888b870e8a06b41b38ec3170211dc45a828d106101660058b89269e2e3c101802f00d62e1c5c18059170202fc5c2845724aa05341d387b101be134205fc02f00d62e1c0058b89170601645c0867f269e2e3c04c87d30e12136c6fe95a880b3033c0058b8906b24d3c5c7874500b202640a4895b08ee0e9c5c283ff08fe136c25f406b801614e45c440598a36002c94f8b888017002c06980588017002c02cc0211569002e0178203001615ec00f81df019e02643e9818900b22bd419f80bf170e1d5c0358b7f00da15445c0931d0f3e038c33f84592a1e1bdc1ff83a72702559a05fc05916da00bc101924b11fa23ac9d083ff2b2e002c1a189031266033c1e680990fa626dc4dd8097029e2cb4035847717062e049a584812dc61014501406b805e080c02c8b6d249605b428e88fe80b300bc101924b11fe469405f8941170e05bc02c836f16fd01660178203013202fc04b8941170e492c4818933136e26ec21580590f521d143a4874d09de280cbfd4059805e080c04c80bf012e25045c389bb136e247c596924b120624cc88d81df019e0f343e98a010a020ffc23b8b8101c619fca87806b267a476c203840500b2182c05a848328d1002e0178203019e0d640778b6d046e002c5c380f7249623fc8d280ed156a0e5ca6e40ed805e080c07b924b11fe24fc0778b6d00162e1c1ac809927322e3c0768b8281ef03bc5b6800b170e0d642918521156a4e645c740ef80422ad4069802f01321f4c01088231569034e29a8b82817f08ac04c8203005e08dc59698df017d033e5be8099019e034a06fc47d10a1034e0e7802b21ad033e2738b82819702f4ab940bf8f6a5b7a05ed10706b101d607b869500ea0c3204fc18d1a090246a5f809129f5022e1658ebd007d01b62a8934f003e4bac045406385fe09f201fc03f00c6163c5a2406396ae00bc01f934f16b2018c05e8aaf019601b4265803f06924aac449888d1122233449f8933013e2e9460b89f313ea15048df80ed0f0a256c8c680bf0f521d043a184ef0ca602cc071936a813f4aac446893f112622241a4803f24aa4a7c3d8854b013e03b497a97a9184d027e26592ab112224cc446893f069200fc9a786ff00da30a4618957d237e256c86d84ef013e308a065c0bd00da132c01f865525c2032c56c895b15a9032e05e84cb06d200fc9a78ec32925018e01f8b4d00c600fc9a7846a817f132c0ee81830142304a036cb57007e4d3c5ac802f0fb6132c03696b7111e22444a48933168e183498787ab169a55f4273873680db0d2403640bd818a00fa04fc0e30c0e1cd43c3859301a500fe5a6803f00db0084557403f96ae132c5a9802f0a6a025c272806d007e182c37296da812f182433e949880db2d4c0ed802f0a6a47144d789ab11fe24fc0c4825501de2d0c135881b164d00fe5a981db005e14d48e280bf085600fc4d789ab012e13944818933223623f447588c5235a2d6405e96db0c0e06fc06780cb0cba248449587f7114a21ec0368b4b01be0d641b4830480db076c1e294e723b64cf40369413013e14a206fc0f70d2a4a4cb6e912116a22d3c1ff915081972d4c01791c5120624cc3ec801f2d261a940658b270cf203dcb4891210222437a067cb53005e1f6433d86a50c6618bc31891c9078a28045938b4b25262d4205ec5350dbe1cbcbbf94990cf6455201fc4cb012e2d040178b5309ca076c05e803f030214d48e288fd235a24044a480df0dba449c38387ab019d037e4d789ab0fc602fc5a9802f003e28845a8814f0aa900fe5ac802f16a6076c01f80bd012e14d48e288fd235a520438387ab1682033e0a5831105ee084413586c3164d00fe5a9802f03b6060405e809704ea096c13986e1062200fc93c81ed2342090205ecb5309ca02f45a240bf96a6139405f8b45262602fc5a9853516a600bc3ec8423099602dc0da40bf96922d4c0c4826b044d02f69898b52813f18bc3a2874922a9025e04b81ed059a2d4c27281db005e14d48e289011292062400f826b017a2d64b3f87e31a92027c17d9501079a09f436e84cb164e26bc46f814f16a102f638582cd16a6076c0178535238a23fc49f948104aa0bcc5a18b27135626bc40d4097812e2d4a054c90111c24b341d3847508e6036c3dd8114813f06245a984e5013e2d1438581db005e14d48e28901129202a437081bf260102a60f68b53005e1f640df80bf05f60dec5ac409f859a00bc5a983010d42090a04bc4e5168a0c04989408d89d2078a045c413253628842a8946102fe145468540658e8e05b41ad806505b20b4c0de888080cb1d1c1ad832500ca220c168884e80ef0074726406583ae08f2031d34f16b101368fd94010ea61e62024d4bf00ae5332023c68101c20d7c05e8234803b2c2c00e83cd00e6000401f93ef1e2901161c68063084d007678583cd161601cc000803f02be01140108047027a087c08f804d00ca00749e2889d124a0e3437f8767022247b41bd8dbf1d564b7c0248fe8803b00fc0398001071a2c2c67d801c80cb011c1e68073000200fc022813d1eae10ac75192de809b0f340398001007e0114023813d009a3d5c2158ebd25bd01361e6803f00e6000499b8efb023101161529336807f099c0398047000240542518b0b079a04f409f90231e1a3ebc0228eaf1eae10ac01f40459f5e10f401fc3e51fd9) (ReplayFast.packedGroup 6 0xa0a023c02f0fb21a041af819b069e0824385801511fa46b420481f304ae07dc3a2822b12820662019c02f002e1f640318681004207b41af8311008e07048c880990f626184108953f270200cc0ed805b03360d3c0fb82331faa1d1c384858080b700bc34086c310ba24149c88629179900ce01786810065011e18880908067081c55f86c3250618a200bc06317b2005c188809102960c4401787cd033e03840108ac30d0207b41af81c123222dd43d8824b05ea084413c89b310ae213a00bc19f005e2f640108ac326462ea43e681d701c21a040f68b65002e0c4c8c88047179e016c5ba9735068605b4032803280b7067c0178f0326a25cf44a082930456016c8e491a110ba3e4c46683ff0826037a023c02f0f9a067c0eb80e10d021d140b7804700673e6c00e91a1178d005e010803f18a2294437f905a802300842c7801f00c61f8cb3f911301320bec188803f00222d940cf8ac303ae005c5e7875711be21145df80330aa20c845d4973d016e0b745ba40178132083c5df816f09ee067c0eb80e116ca1c2c4ee89d9007e00bc340801f06be1b9cb3a917316ea3ff4094822b2392089442c885d10b605040a1894910520e2c39c81930e921d343058609002d0046b3f831105f6163c10780990fc6018c01786810042007c1af8011040e08240ed870b00da005448088fd129207cc39f879903521b74272912680db146c29180d2802b47140174011acfe0c4417d858f041e02643b3802f0042018c070881f002a00441bf83830702263c96b88631396271c03689d70a460e54bd54015805e07ec0ff89b1136621cc16f4011805e077c889803f2cfe0c4417d858f041e02643f180630d0200840f6801f0022005402080b101ee5a4cbfd8bcb0a360534bc087970cc60c6a020c02f03be038404c8681020a0104a74881d09ca146c5b180d90e7e062a07bc3cd016203dc28d80d90f3e1d4c98f846281ef0384340924b2922286c47e85c30c1246b443e80ef82e2472200ac02f174a607c5b084e50dce0e149254011807e00bc340842b02ee218c00894e92ff6247c5598ab128460052004c029112620743ed800902d600a44498829068a02dc0c840e989ca583a072c45307e502ee7f7803e812f099c08e4091a2ea0bc4010862280c7024400580630b1e2ce2048c36906b1018e1ac8b3500422ab411881df005e1f644d289a90a6a160c4818905223607b403182a52226026459f84e5012e4bf437080e916565b6c32986510d360704594818b0eda1d143a08a27166e242c4218185106a024463e97771dcd018e118802f03be1f640108aad0a6a160c480894911ba15ec01f81b5016202dc05a80b306ba026427286e72db6018c25c84b70176182c594838d072611f451582ab167e1bfc5998f5d069606cc09983c481834ba43c1407b81a2022a038cd69007d006e2ed819501a201c4b5f83eb2806013c92e96cf00363fc4045401ba80601c42ed8195038e49740d0817b0372034400d81ed23223c0c6a1808a80e301c40d382fb2d7e0fac1c6860706b2002c9d5802d805e00b403d8bbb292a066a038c58f0bb6083c0c781b903420e34b5f802f034e2c2c1f594030c0e01c412780f704d608acb9280c10d4e00b403d892f01de2eec8d680e504b101c6038803f130a1aa207bd6bf034e2c2c1278379221e28dc19486a901db0c4c01f401b80360d62071c24706461b5c455845a81bf4a045da40cf81a23af2062ce5507c2415a046c099005e023406780bb269e0f340158989018a2f1480386ff09ce43da062c989007e031405d834b20ad031605d80c5269e081c564898904d600fc55681ab0dc6038449889fb0ffe252455f82112f9e2ac438582ff1bd5033e05d808d018a4d3c1e6802b06b2002c01780cf040e2b240ee9057183e2bd4234981101c61ddc35140cf811a0d64067802f0176037c0058345007e0d24062934f03362bd4931823708d2339c5dd40cf805e01cc0058359017602341e6802b019e0bec07b80fd01fe139c1eb80ed03760c9c33f921d126e06c4a6240ff8176435a07ec3cd003103de039800b01760f3401588f109ce03dc076801881ef03149a780fc81db11dc94f84450e1d033e05d83cd005640640468359079a00ac00580bb018a4d3c18080cf15ea415a067c00b025a00fc234812b20ad0236046800b06b20084b308099017600bc06780e3060600fc07687ab0e4e57dc56197b501ee49f2076c00b0176598401783cd01c60c0c01f802b20ae03b4bda80f788d258fa076c4e92601037e05d80de81c70dcc0d240cf8dba0f34046800b0042598404c802b086a0f346cb97dd019d02361e6802b0132008410780bb20ae03dc1888313011a00fc1bc801f01c61b741578b1d11be030c026831d23ba57347ef40e3879a0264010820f01ee0c4407680ff2fba038a07fc02f017613a40c096db0576081a046cc5109d2023207bc3cd0239023601780bb011a0d3ca4796db279a03bc3ba9268811b00bc05d857d0aea023448087ab0d022524904816901df09ac59f40ed879a0bec08e40e3805e02ec5b2826b0e162ce439b95272d79037e1e6802b20ad034e15080d8819f00bc57f8098817f15440ce400d801a0652035cced01790166bd683588017002c5c480c500162e249a78b8f005e02643e98203156a075c02c8b7f05de19540bc855f16da))) (q (ReplayFast.packedGroup 6 0xe64127910704760c22011c0010142010404580d1190e3cac21580010116321c03780d7019235a40288019011a073455b846f03ae3934023890f2226008a037c093007d015600080191c86399471e87cf1ccd01060508041048e0bec017830f062602340058359039a00a4449881d19ce028a020c0a1005e00fc17d808d01321f4c02a826b062201040314055811a073406b8ab703ae00ac01782470162000400c800b06b20d1402b97851caa415c4498b930b924eacc64846f00de014c02a8117028a2dba050c42b014202941278137011a073455b81d7014e243c0f6837b0045029e0468137000208641ac8047046e2c8c57c40a5814210ac01f80a501270244049886f011d02960508001190e022a050c42b049e023405282a5010208ac01580a104d608dc005802f003207e44e0809900422c8c5b78ab71caa415c9d2874f0e9604342e486090e8e45547b940a5814a00fc046824f003200ac79580a704d6441c11b802115c601a472a40a7885600646fc835906f200fc1158311010700bc031868106be000400c81cd2c4e02641058b5f23921f4c41e870b10be202c192873f305e020c6108e55055a390a052c03f014a02341278001014e09ac883823b061217042f0868b008626b2053c359190e00fc052801b011a093c00080190086415c2c7951900fa00848ba81971fc626b2052c0010032321c60a40a3805e002c0e68b930226018204dc6f7018e0402049c093055a3f9a049c0011f6a0acc7d54091803239541598e4c811f000480a82b305523ee2041c0011ebe0ab47b64069844600fc000806920ae0ab47538fc51fbe3f941ee8efa80d300fc0478083044600041b2806910de3a641568e9b1df63dca034c03f000201a41568f5e811f000400c90eb07be0f841568fc2810700fc000808306ca2322041c0011ee20ab47b0407d80320314066868a8087000415c80f48003010c02e800080270de4172801304ca0c72021c2c300020b1c00d810a8003000401f807d01a2029400c808d03721a7c021825d02aa02448e9802103d648ccb13932d128207c421585671271010e000807d01a200ac021802102421a3c87f831a80030b0c03e80d1014a00649e580210106474c135808d005606e45858205236e544411b93972eda093c3dd822100020a3cb76408380fa008413c8019051a45d409a800b0342007c0068af50a1e030200fc01f2aa661845e5838f010501f6052826b011e01f418a8021014a023c03e822305ca023404c80930d9e04840b0809b21fe093a049c021007e088c79580a501261b9c090953d21fe029c8498efb1411023e161807d814a09ac03e8121015e023ca578237049e038c87f408f8032023c01091d3067e4cb4761407d858e01f2041c157001501f6052826b0032023403e80210272474c051808d04d6002c0418099011e178c09d83f9222202a4a198b5b060227b2054c2371cfd028e00c82a523a6008400580a92ce64cb4c3d85de80fb0484052801905220a340108139026a007c2f18485011a09ac00c808f16462bd41fc807d0c0633e412e910701460402054c08f004259aa052c09706b203e4046809706b20de4052803f04460064054802122ea144c0028ab701860d2c5d040a9814a02cc00c82b122ea45aa049c0a9012502ce052801906b202cc0dc91752a5902ce052809706b2004c01f82231e56023404980f901530ae400c93ef1cce1a2c7bc4093803239549f78092814f006484e90a31cce129c7bc4069803201a2052c09701430c4c1ac409786b2001408e4001854a006421580c91ad2014423780a50001010e01f8091008602bc8db80bb0032082c41e809705660ae47268f6b21321a2a04bc8a110163954a7c83dd1a3e3dd2049c68b1ed902467fa8f552085021e77d907280fb46cc06e817a80930944024401982c601f40398077003200fc00a812d04d6002a03ec019052901060e680b101ae2adc0eb858f004601045cd4065839a10ac01782fb0042029c9a780868033058c04b826700ca00640468047030e0cb2032c2670856058c152807300c901b6375821c80034de4b39800080cb023402392df0001016e072844d30d1015e1b6948d03b1011e1ac808d02f9008e0178b9b039a2e8455b89bf13824e4497e802316dd00ee0178177014100ce1358062804709ac40d8062802f00ec0244015800a0d62008d34f0132002c0cf820703525e6c07484e5244e0bac01f80eb03ed0016010858f079a018c0178011002e1f640198015040e2b244c7898b1562077c04c80051566143c1b540058e16077c340861901c21f641af8747081200142088431064a206442d860b0c12220cbff80ef020d00562c780110066005c03181db005e1f64340802103da0d7c04c802303360d3c10486190e16087400a88fd235a10240f981f70e8a06644a0818504560964a4d80db03ca2b4c2098233034602a2011c0210046076c0178681079a0384023853b27224bf4bfd94e9143623f432880b500ae01f48d688051d660962023c02f10c603840fd81db0fb21a041e6835f13d62dac38582150426011c47e8903235a21f40f9911b1266096427797ff020e4fec3058092808f00bc287924a8047076c0178681079a011c07086c310b221748d68871120a207449796df27225ffc0838a1d0e6a1c8c4f589e716d602cc05a82e30046) (q (ReplayFast.packedGroup 6 0x2c940188c5b000600b402d8025002e1ddc01e827a808f003c00d804d2a7500fe03481ca801f004c585800e803f007c01f4045808e00fa000c001008901d6133803e80c7049c031407386e2018a037c2510cc501b6bf7803e80630004018406b854a200a034c2a5130d0196c64806280c30a948e3405f854a1cf202ec06317ee00fa02dc0012fd10166c30803e80af00fc9e5806280ab0a9456d4053854a52d2028c131007d013e161803e809b0c3c01f404980023c1a021c0011e2501060008f10807709740314039827200fa01bc0011e0900d60008f0c805f000478a402980023bb2013c0011e2d00960008f44804708dc031401980023c2200bc0011c6d003e00b8015007e099c1fe8017002a00fc1338001000a0d6400b8015007e002c78c802123a6003c12382a30132074418082c70bc23b3418f8b5a801f000400b8015007e0014098813923a60d649e58021220e0c6c06e800f0472026457a8d69068207441df834c802f00040028f0a802b04b4005400980023c2a002c08d0042005c004801506f20014152815b0032008c8e380250aa2013401395cd23ba0f1c0568b1c804f000479f402580025aa40978f43313e0712011c009108a1e7c98e8757190e50048ee80012b9a3d3c38981e0803300040048005054a1bfc6568f46802f00541bc83770ff90056010808d05f600240028017054a0d6418a80152b9a317c091953d21fe032a00bd34f00020a9456882fb195a0b04436800b111e015a00ac00101ce3d3a004c16300420024009c26b0029002600083590016001417d800300224d3cb3081c9111e21b400486dd057a09e40ba82e8801300140048011054a2c74401805d07f900461528ec2801f0d6411b83350f760162004c005054a00241fe8377062203ec69b4009800a0a9400480bd03a604bcbe1805a801300241ac8263001e017c002400f817a00260fa8379000a004c8ba82a522220fe40049339149900260008f19054a1e7c78081f127b62dea003c03d0872252c3ba859d2049001601f8313000a02341ac800b005e01cc17d800700d600840e681dd0052224c40e91db17260afc5918002800f00fc1898005000e00fc189800502ba05941ac81270112021401a824f04be09a46a24005800200fc16482c300123d4477f8f1b1ea6003c12380051de9003e0008e391e9e093c74a808100723bac046804906b1002601f80092fba0024164934f00420004046809930ae13e2004c009001e0d6401081610096091c05882c905860bec097815b279604c404c80c900ea07542d8850f0139003e004824f06b2020411c825f01e235a2004c009269e0fec94f80b907f900269a7824f06b2000416482370042026457a84f8800f000400340058f9e10ac09740039e3200060128011000a00040678011054a000c0108009051643fa004c0050032008400882a5000600040458091049e025c922823704d63cac566806f067e002c0bb8021005e004415281f908de01fc00b800f24a207749a78ac303fa0022008c005000201ec0084017805e1f6c237807f00a6077401d8c4325850046010803f0272000c0089245000a000400c91d3159a025c1358ecd002e002c058824700f2008c57a8b231392026c1fc860317ed008e01787db000600449228f2b0032395403f846f00a64b0a00bc24f003200148e98f2b000209ac76682391ad201442378e5515ea2c8c063801680230014000808a800b00bc17d8003025e05840ad80050036069c8db8011007e0c4c015808d0132002c1ac81270fa64f2c1278d690fde09840288027065e11bc0364011800a069c021801b236e0064001812f1bf20004105883d114233f460a95191d1e0f74a7c8086800b000c0118005007e0c4c00840058032000c09780231bf22b3479580210002093c115803704d60de41888005010661f48c34037849e0a9400c800b06b2441c11b806905d23952011c15b02c2000c09782fb00320e340279245021e023404c80cd002a008c01f81310626002c127812704c200d4028802708de00b46268e728047000c9228043071a043c00a812f000200641358c15017a546403e89ac8023006456683fd00ca2e42001c0010006004404580d101aa03241238023079a10ac00c8277246601046b4803700020064229844907320d8c04a83bd179609b2020c0990002022c215803f00de4c7c04784d51a262ef2008c01100060354064824700460f3421580192c4e0054135804100c2069c8db8d6900a211bc02a8e5480c3008c008801907f9010613b8001003200fc18a8cfd034e05841fc807500820bb4055401185f6000c06a80d7019202c401180190036114c224839906c60e9c017809904ee4a7c00a826b08ee002cb308d97013a224c287881d076e004403081e7176606dc5da40038046000400c8003011603441fe802307320e6c00180178002022c068824f079a006400a825104d6441c11b825f04c208e411d82772466027c00b834d026235a41df8340802f00049078021007e0cfc2b9809120ae005c7b240038126000c1278023062604e41ac822f04be08e413b816100ea0d4c3f740938046000c127808106260d6411b825f047204dc16483130736006c1e68019019a04c46b481611a1a0144092846f1caa02fc57a4041a5f203cc623400380460f3421596270006008c00a826b0002) (ReplayFast.packedGroup 4 0x46800100060014003805f0011001e001800102390016010800300020474046802b001601140218037041a07841a48ba1269e5e6c5cd400384460014015800180260044000801d002a01d2000c0030022003c068808b00362c2c1e6800b002a06e41c3802f006e01240298347187e000401191350c6600a2001c011070e003c0d081b901a2022c13c803900a200848e980030076008c039820503de007a001c0110116003c00380210036005c036800300ba1efc02c4003801e003457a8002802f59cc81a8030800f003c008801b16160f3403b8049187e034401b802f004e022c3bb8007000244d4020859d0c6209ec00c84ab2f4a00d2008c011002e003c0d381b9062200843828025048e012c030823f16010096007801b1616069c012801106ee06e418887050066056c01081a1049e01bc7fe973d13ee118a012c017001e06840078b0b034e04bc0088033049e1a3c1bb802102b601bc7fe973d0b1e15942958f00802f03b4008c1630042003c1c3801b1616005c0b0984b004a0044123806500c200fa008cb0b001e005c0b08025034e093c347806b163a00440014025817a17e4033804b00a9005e00781b900160e1c023804f001e069c17d801b0c0e2c2c1e6815b02c2014401c805700c60d0403883bd035e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36201 : (runProg 6 (evenMask 217) (s36201,get4 s36201 0) p36201).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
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
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [19, 44] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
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
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h20 h40 h74 h76 h82 h84 h86 h88 h94 h104 h106 h108 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36201 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3335,Z7648,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4406,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1873,Z5537,Z1873,Z1873⟩,⟨(R u113 Z2635 113),(R (R (R Z6635 u40 40) u104 104) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3595,Z7746,(R u76 Z172 76)⟩,⟨Z1251,Z4803,Z1251,Z1251⟩,⟨Z2089,(R Z5732 u106 106),Z2089,Z2089⟩,⟨(R u63 Z2815 63),(R Z6874 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z375 u40 40),Z3760,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1401,Z5153,Z1401,Z1401⟩,⟨Z2318,(R Z5872 u124 124),Z2318,Z2318⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z7223 u82 82),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z658 79),Z4032,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5260 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2477,Z6402,Z2477,Z2477⟩,⟨Z3200,(R (R Z7379 u40 40) u104 104),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3451,Z7674,(R u65 Z23 65)⟩,⟨(R Z964 u84 84),Z4542,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1918,(R Z5559 u106 106),Z1918,Z1918⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z6686 u108 108),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z226 65),Z3639,Z7766,(R u65 Z226 65)⟩,⟨Z1286,Z4868,Z1286,Z1286⟩,⟨Z2137,Z5760,Z2137,Z2137⟩,⟨(R Z2881 u24 24),Z6959,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3810,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1467,Z5189,Z1467,Z1467⟩,⟨Z2351,(R Z6011 u108 108),Z2351,Z2351⟩,⟨Z3075,(R (R Z7247 u82 82) u94 94),Z3075,Z3075⟩⟩,⟨⟨Z706,Z4178,Z706,Z706⟩,⟨Z1761,(R (R Z5276 u20 20) u84 84),Z1761,Z1761⟩,⟨(R u49 Z2524 49),Z6471,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3229 u94 94),(R (R Z7471 u40 40) u104 104),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3498,(R Z7694 u94 94),(R u1 Z42 1)⟩,⟨(R u86 Z1059 86),(R Z4660 u106 106),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z1945 u40 40),(R Z5615 u124 124),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2733 113),Z6806,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z275,Z3675,(R (R Z7800 u40 40) u104 104),Z275⟩,⟨(R Z1314 u10 10),(R (R Z5068 u20 20) u84 84),(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨Z2212,(R Z5797 u106 106),Z2212,Z2212⟩,⟨(R u49 Z2921 49),(R (R Z6994 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z524 15),Z3848,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1507,(R (R Z5222 u20 20) u84 84),Z1507,Z1507⟩,⟨Z2367,Z6090,Z2367,Z2367⟩,⟨(R u63 Z3125 63),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4215 u20 20) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1809,(R (R (R Z5295 u20 20) u84 84) u106 106),Z1809,Z1809⟩,⟨Z2541,(R Z6522 u94 94),Z2541,Z2541⟩,⟨(R u127 Z3259 127),(R (R Z7590 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3553,(R Z7722 u94 94),(R u65 Z116 65)⟩,⟨(R u88 Z1159 88),Z4765,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1975,(R Z5689 u106 106),Z1975,Z1975⟩,⟨Z2781,Z6842,Z2781,Z2781⟩⟩,⟨⟨(R u15 Z308 15),Z3719,(R (R Z7829 u40 40) u104 104),(R u15 Z308 15)⟩,⟨Z1364,Z5127,Z1364,Z1364⟩,⟨Z2250,(R Z5833 u124 124),Z2250,Z2250⟩,⟨Z2977,(R Z7028 u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),Z3881,(R u76 (R u74 Z603 74) 76),(R u76 (R u74 Z603 74) 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5238 u20 20) u84 84),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2396 u106 106),(R (R (R Z6207 u40 40) u82 82) u104 104),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 Z3165 127),(R Z7327 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z4245 u20 20) u84 84) u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1838,Z5427,Z1838,Z1838⟩,⟨(R u113 Z2575 113),(R (R Z6574 u40 40) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3293 127),(R Z7626 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3353,(R (R Z7653 u40 40) u104 104),(R u1 Z7 1)⟩,⟨(R (R Z886 u20 20) u22 22),Z4420,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1892,Z5542,Z1892,Z1892⟩,⟨Z2652,(R (R Z6643 u40 40) u104 104),Z2652,Z2652⟩⟩,⟨⟨(R u76 Z182 76),Z3613,(R (R Z7750 u40 40) u104 104),(R u76 Z182 76)⟩,⟨Z1259,Z4820,Z1259,Z1259⟩,⟨Z2107,(R Z5741 u124 124),Z2107,Z2107⟩,⟨(R u127 Z2840 127),Z6882,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3764,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R Z1418 u12 12) u20 20),Z5160,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2328,Z5978,Z2328,Z2328⟩,⟨(R u63 Z3024 63),(R Z7230 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z671,Z4048,Z671,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5264 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z6422 u40 40) u104 104),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3208,Z7394,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3456,(R Z7679 u108 108),(R u65 Z27 65)⟩,⟨Z969,(R Z4564 u106 106),Z969,Z969⟩,⟨Z1923,(R Z5567 u106 106),Z1923,Z1923⟩,⟨(R (R Z2699 u84 84) u124 124),Z6710,(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z237 65),Z3645,(R (R Z7776 u40 40) u104 104),(R u65 Z237 65)⟩,⟨Z1290,(R Z4874 u124 124),Z1290,Z1290⟩,⟨Z2142,(R Z5770 u106 106),Z2142,Z2142⟩,⟨(R (R Z2885 u24 24) u40 40),Z6972,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z449 65),Z3816,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1491,(R (R Z5209 u20 20) u84 84),Z1491,Z1491⟩,⟨Z2355,Z6022,Z2355,Z2355⟩,⟨Z3082,(R (R Z7252 u82 82) u108 108),Z3082,Z3082⟩⟩,⟨⟨(R u74 Z715 74),(R (R Z4195 u20 20) u84 84),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1770,(R (R Z5281 u20 20) u84 84),Z1770,Z1770⟩,⟨(R u113 Z2528 113),Z6483,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3238 63),(R Z7567 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3506,(R (R (R Z7705 u40 40) u94 94) u104 104),(R u65 Z65 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4694,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z1957,(R Z5656 u106 106),Z1957,Z1957⟩,⟨(R u113 Z2744 113),(R Z6813 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u86 Z283 86),Z3683,(R Z7811 u108 108),(R u86 Z283 86)⟩,⟨(R u74 Z1330 74),(R (R Z5072 u20 20) u84 84),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨Z2230,(R Z5801 u106 106),Z2230,Z2230⟩,⟨(R u113 Z2940 113),(R (R Z7009 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3860,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1516,(R (R Z5226 u20 20) u84 84),Z1516,Z1516⟩,⟨Z2372,(R Z6182 u82 82),Z2372,Z2372⟩,⟨(R u63 Z3136 63),(R (R Z7278 u82 82) u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4222 u20 20) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1815,(R (R Z5300 u20 20) u84 84),Z1815,Z1815⟩,⟨(R u49 Z2545 49),Z6539,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3264,(R (R Z7598 u40 40) u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3563,(R (R Z7726 u94 94) u108 108),(R u65 Z127 65)⟩,⟨Z1181,(R (R Z4772 u20 20) u84 84),Z1181,Z1181⟩,⟨(R Z2001 u40 40),Z5704,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u86 Z2792 86),(R (R Z6849 u40 40) u104 104),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u79 Z331 79),Z3730,(R Z7833 u108 108),(R u79 Z331 79)⟩,⟨Z1371,Z5135,Z1371,Z1371⟩,⟨Z2259,(R Z5842 u106 106),Z2259,Z2259⟩,⟨Z2984,(R (R (R Z7181 u40 40) u82 82) u104 104),Z2984,Z2984⟩⟩,⟨⟨Z618,Z3885,Z618,Z618⟩,⟨Z1606,(R (R (R Z5245 u20 20) u84 84) u124 124),Z1606,Z1606⟩,⟨(R Z2400 u106 106),(R Z6218 u82 82),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3182,(R Z7338 u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4250 u20 20) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1844 u40 40),Z5472,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u49 Z2596 49),Z6587,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3300 127),(R Z7635 u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3373,Z7665,(R u1 Z12 1)⟩,⟨Z917,Z4482,Z917,Z917⟩,⟨Z1897,Z5550,Z1897,Z1897⟩,⟨(R Z2669 u20 20),(R (R Z6650 u40 40) u104 104),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u1 Z195 1),Z3617,(R Z7754 u108 108),(R u1 Z195 1)⟩,⟨Z1265,Z4828,Z1265,Z1265⟩,⟨Z2122,Z5751,Z2122,Z2122⟩,⟨(R u127 Z2849 127),(R Z6907 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u88 Z393 88),Z3773,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u76 Z1426 76),(R Z5172 u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2342,Z5991,Z2342,Z2342⟩,⟨(R u127 Z3056 127),(R Z7234 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z692 u10 10),Z4142,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1733,(R (R Z5268 u20 20) u84 84),Z1733,Z1733⟩,⟨(R u49 Z2509 49),Z6438,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3215,(R (R (R Z7437 u40 40) u94 94) u104 104),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3465,Z7684,(R u65 Z31 65)⟩,⟨(R Z1045 u22 22),Z4600,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1931,Z5572,Z1931,Z1931⟩,⟨(R u49 Z2706 49),(R Z6752 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z247,Z3654,(R (R Z7780 u40 40) u104 104),Z247⟩,⟨Z1297,(R (R Z5060 u20 20) u84 84),Z1297,Z1297⟩,⟨Z2150,Z5774,Z2150,Z2150⟩,⟨(R u88 Z2898 88),(R Z6977 u108 108),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u76 (R u74 Z488 74) 76),Z3828,(R u76 (R u74 Z488 74) 76),(R u76 (R u74 Z488 74) 76)⟩,⟨(R Z1495 u94 94),(R (R Z5213 u20 20) u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2359,Z6050,Z2359,Z2359⟩,⟨Z3087,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4201 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1789,(R (R (R Z5285 u20 20) u84 84) u106 106),Z1789,Z1789⟩,⟨(R u113 Z2532 113),(R Z6498 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3249 127),Z7576,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z88,Z3524,(R (R (R Z7712 u40 40) u94 94) u104 104),Z88⟩,⟨Z1129,(R Z4714 u124 124),Z1129,Z1129⟩,⟨Z1967,Z5662,Z1967,Z1967⟩,⟨Z2755,Z6828,Z2755,Z2755⟩⟩,⟨⟨(R u86 Z289 86),Z3697,(R (R Z7820 u40 40) u104 104),(R u86 Z289 86)⟩,⟨Z1344,Z5105,Z1344,Z1344⟩,⟨(R Z2238 u108 108),Z5810,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u113 Z2952 113),(R (R (R Z7017 u40 40) u104 104) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z551 79),Z3868,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1524 u22 22),(R (R Z5230 u20 20) u84 84),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2382,(R (R Z6191 u82 82) u94 94),Z2382,Z2382⟩,⟨(R u63 Z3140 63),(R (R Z7285 u82 82) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4230 u20 20) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1821,(R (R Z5304 u20 20) u84 84),Z1821,Z1821⟩,⟨(R u49 Z2549 49),Z6546,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3268 63),(R (R Z7612 u40 40) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z139,Z3575,(R Z7731 u94 94),Z139⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z4776 u20 20) u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2016,(R Z5710 u106 106),Z2016,Z2016⟩,⟨(R u86 Z2797 86),(R (R Z6863 u40 40) u104 104),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u79 Z341 79),Z3741,(R Z7844 u108 108),(R u79 Z341 79)⟩,⟨Z1388,Z5139,Z1388,Z1388⟩,⟨(R Z2266 u12 12),(R (R Z5848 u106 106) u124 124),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z2989,(R Z7194 u82 82),Z2989,Z2989⟩⟩,⟨⟨(R u15 Z630 15),Z3978,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1629,(R (R Z5249 u20 20) u84 84),Z1629,Z1629⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6266 u40 40) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3190,(R (R Z7348 u94 94) u108 108),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z792 79),Z4378,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1860,Z5523,Z1860,Z1860⟩,⟨(R u49 Z2610 49),(R (R Z6603 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3319,(R Z7639 u94 94),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3392,(R (R Z7670 u40 40) u104 104),(R u65 Z19 65)⟩,⟨(R Z941 u20 20),Z4510,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1905,Z5554,Z1905,Z1905⟩,⟨(R Z2673 u20 20),Z6663,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u1 Z211 1),Z3632,(R Z7760 u108 108),(R u1 Z211 1)⟩,⟨Z1280,(R Z4861 u106 106),Z1280,Z1280⟩,⟨(R Z2131 u106 106),Z5756,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2859,Z6919,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z421 1),Z3795,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1452,(R Z5177 u106 106),Z1452,Z1452⟩,⟨Z2347,(R (R Z6003 u40 40) u104 104),Z2347,Z2347⟩,⟨(R u127 Z3063 127),(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z696 u10 10),Z4158,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1750,(R (R Z5272 u20 20) u84 84),Z1750,Z1750⟩,⟨(R u49 Z2514 49),(R (R Z6465 u40 40) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R Z3225 u94 94),(R (R Z7461 u40 40) u104 104),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3491,(R (R (R Z7690 u40 40) u94 94) u104 104),(R u1 Z36 1)⟩,⟨(R u86 Z1052 86),(R Z4652 u106 106),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z1941,Z5583,Z1941,Z1941⟩,⟨(R u49 Z2719 49),(R (R Z6759 u82 82) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3665,Z7795,(R Z270 u22 22)⟩,⟨Z1306,(R (R Z5064 u20 20) u84 84),Z1306,Z1306⟩,⟨(R Z2162 u10 10),(R Z5786 u124 124),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z2912,(R (R Z6987 u94 94) u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u76 (R u74 Z499 74) 76),Z3832,(R u76 (R u74 Z499 74) 76),(R u76 (R u74 Z499 74) 76)⟩,⟨Z1501,(R (R Z5218 u20 20) u84 84),Z1501,Z1501⟩,⟨Z2363,Z6070,Z2363,Z2363⟩,⟨Z3093,(R (R Z7267 u82 82) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4210 u20 20) u84 84),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1798,(R (R (R Z5290 u20 20) u84 84) u124 124),Z1798,Z1798⟩,⟨(R u113 Z2536 113),(R (R (R Z6507 u40 40) u94 94) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3253 127),(R (R Z7583 u94 94) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3539,(R (R (R Z7716 u40 40) u94 94) u104 104),(R u1 Z92 1)⟩,⟨(R Z1153 u24 24),Z4726,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z1971 u104 104),Z5671,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2776 u22 22),(R Z6835 u94 94),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z295,Z3706,(R (R (R Z7825 u40 40) u104 104) u108 108),Z295⟩,⟨Z1351,Z5109,Z1351,Z1351⟩,⟨Z2244,(R Z5816 u124 124),Z2244,Z2244⟩,⟨(R u113 Z2958 113),(R (R Z7021 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 (R u74 Z593 74) 76),Z3876,(R u76 (R u74 Z593 74) 76),(R u76 (R u74 Z593 74) 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5234 u20 20) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2389,(R Z6202 u82 82),Z2389,Z2389⟩,⟨(R u127 Z3154 127),(R Z7291 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4237 u20 20) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1828,(R (R Z5309 u20 20) u84 84),Z1828,Z1828⟩,⟨(R u113 Z2569 113),Z6558,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3272 63),(R (R Z7616 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3585,Z7740,(R Z163 u12 12)⟩,⟨Z1235,(R (R Z4780 u20 20) u84 84),Z1235,Z1235⟩,⟨(R Z2028 u104 104),Z5716,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2806,(R (R Z6867 u40 40) u104 104),Z2806,Z2806⟩⟩,⟨⟨Z349,Z3749,(R Z7848 u108 108),Z349⟩,⟨Z1393,(R Z5146 u124 124),Z1393,Z1393⟩,⟨Z2300,Z5865,Z2300,Z2300⟩,⟨Z3009,(R Z7215 u82 82),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z647 79),Z4006,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u88 Z1650 88),(R (R (R Z5256 u20 20) u84 84) u124 124),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6322 u40 40) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3196,Z7361,Z3196,Z3196⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4392,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1868 u108 108),Z5533,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2624 113),(R (R Z6630 u40 40) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3324,Z7644,Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3341,Z7649,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4408,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1874,Z5538,Z1874,Z1874⟩,⟨(R u113 Z2636 113),(R (R (R Z6636 u40 40) u104 104) u108 108),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z174,Z3596,Z7747,Z174⟩,⟨Z1254,Z4813,Z1254,Z1254⟩,⟨Z2102,(R Z5734 u106 106),Z2102,Z2102⟩,⟨(R u63 Z2826 63),(R Z6875 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3761,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1407,(R Z5155 u124 124),Z1407,Z1407⟩,⟨Z2319,Z5919,Z2319,Z2319⟩,⟨(R Z3016 u106 106),(R Z7226 u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 Z659 79),Z4034,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5261 u20 20) u84 84) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2478 u40 40),Z6410,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3201,(R (R Z7381 u40 40) u104 104),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3452,Z7676,(R u65 Z24 65)⟩,⟨(R Z965 u84 84),Z4550,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1919,Z5561,Z1919,Z1919⟩,⟨(R Z2696 u84 84),Z6698,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u65 Z227 65),Z3641,Z7767,(R u65 Z227 65)⟩,⟨Z1287,(R Z4869 u106 106),Z1287,Z1287⟩,⟨Z2138,(R Z5761 u106 106),Z2138,Z2138⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6960 u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3811,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1470,Z5191,Z1470,Z1470⟩,⟨Z2352,Z6014,Z2352,Z2352⟩,⟨Z3079,(R Z7248 u82 82),Z3079,Z3079⟩⟩,⟨⟨(R u74 Z708 74),Z4186,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R Z1762 u106 106),(R (R Z5277 u20 20) u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2525 113),(R Z6474 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3232 63),(R (R Z7472 u40 40) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3500,(R Z7696 u94 94),(R u1 Z45 1)⟩,⟨Z1065,(R (R Z4668 u106 106) u124 124),Z1065,Z1065⟩,⟨(R Z1950 u40 40),(R Z5652 u124 124),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u113 Z2738 113),Z6808,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3677,(R (R Z7801 u40 40) u104 104),(R u86 Z276 86)⟩,⟨(R u74 Z1317 74),(R (R Z5069 u20 20) u84 84),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2214,(R Z5798 u106 106),Z2214,Z2214⟩,⟨(R u49 Z2927 49),Z6997,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u15 Z529 15),Z3849,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1510,(R (R Z5223 u20 20) u84 84),Z1510,Z1510⟩,⟨Z2368,Z6094,Z2368,Z2368⟩,⟨(R u63 Z3126 63),(R (R (R Z7275 u40 40) u82 82) u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4216 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1812,(R (R (R (R Z5296 u20 20) u84 84) u106 106) u124 124),Z1812,Z1812⟩,⟨(R u49 Z2542 49),(R Z6526 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3260 127),(R Z7592 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3557,(R (R Z7723 u94 94) u108 108),(R u65 Z117 65)⟩,⟨(R u88 Z1161 88),(R (R Z4769 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z1976 u104 104),(R (R Z5691 u106 106) u124 124),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u86 Z2783 86),(R Z6843 u108 108),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u15 Z309 15),Z3725,(R (R Z7830 u40 40) u104 104),(R u15 Z309 15)⟩,⟨Z1366,Z5128,Z1366,Z1366⟩,⟨Z2253,(R Z5838 u106 106),Z2253,Z2253⟩,⟨Z2978,(R Z7030 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u76 (R u74 Z605 74) 76),Z3882,(R u76 (R u74 Z605 74) 76),(R u76 (R u74 Z605 74) 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5240 u20 20) u84 84) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2397 u106 106),(R (R (R Z6208 u40 40) u82 82) u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3166 127),Z7330,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R (R Z4246 u20 20) u84 84) u124 124),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1839 u40 40),Z5430,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R Z2593 u82 82),(R (R Z6575 u40 40) u104 104),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3294 127),Z7629,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3357,(R Z7655 u108 108),(R u1 Z8 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z4470,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1893,(R Z5544 u106 106),Z1893,Z1893⟩,⟨Z2658,(R (R Z6645 u40 40) u104 104),Z2658,Z2658⟩⟩,⟨⟨(R u76 Z185 76),Z3614,(R (R Z7751 u40 40) u104 104),(R u76 Z185 76)⟩,⟨Z1260,Z4822,Z1260,Z1260⟩,⟨Z2108,Z5747,Z2108,Z2108⟩,⟨(R u127 Z2841 127),(R Z6904 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u88 Z382 88),Z3765,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R (R Z1420 u12 12) u20 20),Z5161,(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2329,Z5982,Z2329,Z2329⟩,⟨(R u63 Z3025 63),(R (R (R Z7231 u40 40) u82 82) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z679,(R (R Z4121 u20 20) u84 84),Z679,Z679⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5265 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2503 u108 108),(R (R Z6423 u40 40) u104 104),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3209,(R (R Z7416 u40 40) u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3458,(R Z7680 u108 108),(R u65 Z28 65)⟩,⟨Z1023,Z4572,Z1023,Z1023⟩,⟨Z1924,(R Z5568 u106 106),Z1924,Z1924⟩,⟨Z2700,(R Z6714 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z238 65),Z3647,(R (R (R Z7777 u40 40) u104 104) u108 108),(R u65 Z238 65)⟩,⟨Z1292,(R Z4876 u106 106),Z1292,Z1292⟩,⟨Z2144,(R Z5771 u106 106),Z2144,Z2144⟩,⟨Z2886,Z6974,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z450 65),Z3817,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1492,(R (R Z5210 u20 20) u84 84),Z1492,Z1492⟩,⟨Z2356,Z6026,Z2356,Z2356⟩,⟨Z3084,(R Z7254 u82 82),Z3084,Z3084⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4197 u20 20) u84 84),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1786,(R (R Z5282 u20 20) u84 84),Z1786,Z1786⟩,⟨(R u113 Z2529 113),Z6486,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3241 63),Z7568,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3517,(R (R Z7707 u94 94) u108 108),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u86 Z1112 86),Z4696,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z1958,Z5659,Z1958,Z1958⟩,⟨(R u113 Z2745 113),Z6815,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3684,Z7813,(R u86 Z285 86)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5092,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2231,Z5803,Z2231,Z2231⟩,⟨(R u113 Z2943 113),Z7012,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3861,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1519,(R (R Z5227 u20 20) u84 84),Z1519,Z1519⟩,⟨Z2376,(R Z6183 u82 82),Z2376,Z2376⟩,⟨(R u63 Z3137 63),(R Z7282 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4223 u20 20) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1817,(R (R (R Z5301 u20 20) u84 84) u124 124),Z1817,Z1817⟩,⟨(R u49 Z2546 49),(R (R Z6541 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3265 63),(R Z7600 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3564,(R Z7727 u94 94),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z4773 u20 20) u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2002 u40 40),Z5706,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2793,(R Z6851 u108 108),Z2793,Z2793⟩⟩,⟨⟨(R u79 Z334 79),Z3733,(R Z7835 u108 108),(R u79 Z334 79)⟩,⟨Z1375,(R Z5136 u124 124),Z1375,Z1375⟩,⟨Z2263,(R Z5843 u106 106),Z2263,Z2263⟩,⟨Z2986,(R (R Z7183 u82 82) u108 108),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z619 15),Z3886,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1619,(R (R Z5246 u20 20) u84 84),Z1619,Z1619⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6222 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3184,Z7342,Z3184,Z3184⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z4251 u20 20) u84 84),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1847,Z5511,Z1847,Z1847⟩,⟨(R u49 Z2597 49),Z6590,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R Z3316 u124 124),(R (R (R Z7636 u40 40) u94 94) u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3375,(R (R Z7667 u40 40) u104 104),(R u1 Z14 1)⟩,⟨Z934,Z4494,Z934,Z934⟩,⟨Z1899,Z5551,Z1899,Z1899⟩,⟨(R Z2670 u20 20),(R (R Z6651 u40 40) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u1 Z200 1),Z3618,Z7757,(R u1 Z200 1)⟩,⟨Z1267,Z4849,Z1267,Z1267⟩,⟨Z2125,(R Z5752 u124 124),Z2125,Z2125⟩,⟨(R u127 Z2850 127),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z401 u104 104),Z3774,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u76 Z1432 76),(R Z5173 u106 106),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2343,Z5994,Z2343,Z2343⟩,⟨(R u127 Z3057 127),(R Z7235 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z693 u10 10),Z4146,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z1735,(R (R Z5269 u20 20) u84 84),Z1735,Z1735⟩,⟨(R u49 Z2510 49),Z6446,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3217,(R Z7443 u94 94),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3467,Z7686,(R u65 Z32 65)⟩,⟨(R Z1046 u22 22),Z4604,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1932,Z5573,Z1932,Z1932⟩,⟨(R u49 Z2707 49),(R Z6754 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z249,Z3656,(R (R Z7781 u40 40) u104 104),Z249⟩,⟨Z1299,(R (R Z5061 u20 20) u84 84),Z1299,Z1299⟩,⟨Z2153,Z5778,Z2153,Z2153⟩,⟨(R u88 Z2900 88),Z6980,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u74 Z491 74),Z3829,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R Z1496 u94 94),(R (R Z5214 u20 20) u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2360,(R Z6058 u94 94),Z2360,Z2360⟩,⟨Z3088,(R (R Z7260 u82 82) u108 108),Z3088,Z3088⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4202 u20 20) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1791,(R (R Z5286 u20 20) u84 84),Z1791,Z1791⟩,⟨(R u113 Z2533 113),(R Z6503 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3250 127),Z7577,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3525,(R (R (R (R Z7713 u40 40) u94 94) u104 104) u108 108),(R u1 Z89 1)⟩,⟨Z1141,(R Z4716 u124 124),Z1141,Z1141⟩,⟨Z1968,Z5663,Z1968,Z1968⟩,⟨Z2764,(R Z6829 u94 94),Z2764,Z2764⟩⟩,⟨⟨(R u86 Z290 86),Z3699,(R (R Z7821 u40 40) u104 104),(R u86 Z290 86)⟩,⟨Z1345,Z5106,Z1345,Z1345⟩,⟨(R Z2240 u108 108),(R Z5812 u124 124),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u113 Z2953 113),(R (R Z7018 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3873,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1525 u22 22),(R (R Z5231 u20 20) u84 84),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2383,(R Z6194 u82 82),Z2383,Z2383⟩,⟨(R u127 Z3151 127),(R (R Z7286 u82 82) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4232 u20 20) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1822,(R (R (R Z5305 u20 20) u84 84) u124 124),Z1822,Z1822⟩,⟨(R u49 Z2550 49),Z6547,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3269 63),(R (R (R Z7613 u40 40) u104 104) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z141,Z3577,(R Z7732 u94 94),Z141⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R (R Z4777 u20 20) u84 84) u106 106),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2024 u104 104),Z5711,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u86 Z2798 86),(R (R (R Z6864 u40 40) u104 104) u108 108),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u79 Z343 79),Z3742,(R Z7845 u108 108),(R u79 Z343 79)⟩,⟨Z1389,(R Z5141 u106 106),Z1389,Z1389⟩,⟨(R Z2267 u12 12),(R Z5849 u106 106),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z2990,(R (R (R Z7195 u40 40) u82 82) u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z3982 u20 20) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1630 u24 24),(R (R (R Z5251 u20 20) u84 84) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6307 u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3192,(R Z7351 u94 94),Z3192,Z3192⟩⟩,⟨⟨(R u79 Z793 79),Z4385,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5528,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u113 Z2621 113),Z6618,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3320,(R Z7640 u94 94),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3395,(R (R Z7671 u40 40) u104 104),(R u65 Z20 65)⟩,⟨Z960,Z4518,Z960,Z960⟩,⟨Z1906,Z5555,Z1906,Z1906⟩,⟨Z2679,Z6670,Z2679,Z2679⟩⟩,⟨⟨(R u1 Z213 1),Z3633,(R Z7761 u108 108),(R u1 Z213 1)⟩,⟨Z1282,Z4862,Z1282,Z1282⟩,⟨(R Z2133 u106 106),Z5757,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2860,(R Z6921 u94 94),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z426 1),Z3797,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1456,Z5183,Z1456,Z1456⟩,⟨Z2348,Z6006,Z2348,Z2348⟩,⟨(R Z3068 u124 124),(R (R (R Z7243 u82 82) u94 94) u108 108),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R Z697 u10 10),(R Z4162 u106 106),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1751,(R (R Z5273 u20 20) u84 84),Z1751,Z1751⟩,⟨(R u49 Z2515 49),(R (R Z6466 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3226 u94 94),(R (R Z7468 u40 40) u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3493,(R Z7691 u94 94),(R u1 Z38 1)⟩,⟨(R u86 Z1053 86),(R Z4654 u106 106),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1942,Z5589,Z1942,Z1942⟩,⟨(R u113 Z2727 113),(R Z6761 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3666,(R (R Z7797 u40 40) u104 104),(R Z271 u22 22)⟩,⟨(R Z1311 u10 10),(R (R Z5065 u20 20) u84 84),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2189,(R Z5788 u124 124),Z2189,Z2189⟩,⟨(R u49 Z2914 49),(R Z6988 u94 94),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u74 Z502 74),Z3842,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1503,(R (R Z5219 u20 20) u84 84),Z1503,Z1503⟩,⟨Z2364,(R (R Z6074 u40 40) u104 104),Z2364,Z2364⟩,⟨Z3094,(R Z7270 u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4211 u20 20) u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1799,(R (R Z5291 u20 20) u84 84),Z1799,Z1799⟩,⟨(R u113 Z2537 113),(R Z6510 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3254 127),(R Z7584 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3540,(R (R (R Z7717 u40 40) u94 94) u104 104),(R u1 Z103 1)⟩,⟨(R Z1154 u24 24),(R (R Z4751 u20 20) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z1972 u104 104),(R Z5678 u124 124),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2777 u22 22),(R Z6838 u94 94),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z300,Z3708,(R (R (R Z7826 u40 40) u104 104) u108 108),Z300⟩,⟨Z1355,Z5111,Z1355,Z1355⟩,⟨Z2245,(R Z5819 u106 106),Z2245,Z2245⟩,⟨Z2961,(R Z7022 u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),Z3878,(R u76 (R u74 Z594 74) 76),(R u76 (R u74 Z594 74) 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5235 u20 20) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2390,(R Z6203 u82 82),Z2390,Z2390⟩,⟨(R u127 Z3162 127),(R Z7292 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4238 u20 20) u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1832,(R (R (R Z5310 u20 20) u84 84) u124 124),Z1832,Z1832⟩,⟨(R u113 Z2570 113),Z6562,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3273 63),(R (R Z7617 u40 40) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3587,(R (R Z7741 u40 40) u104 104),(R Z164 u20 20)⟩,⟨Z1236,(R (R Z4781 u20 20) u84 84),Z1236,Z1236⟩,⟨Z2029,(R Z5718 u106 106),Z2029,Z2029⟩,⟨(R u63 Z2808 63),(R (R Z6868 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z353,Z3756,Z353,Z353⟩,⟨Z1394,Z5147,Z1394,Z1394⟩,⟨Z2313,(R Z5869 u124 124),Z2313,Z2313⟩,⟨(R (R Z3012 u106 106) u124 124),(R (R Z7216 u82 82) u94 94),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z648 79),Z4014,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1655 u94 94),(R (R Z5257 u20 20) u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2454,(R (R Z6323 u40 40) u104 104),Z2454,Z2454⟩,⟨Z3197,(R (R Z7363 u40 40) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4396 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5534,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u113 Z2632 113),(R (R Z6631 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3325,(R (R Z7645 u40 40) u104 104),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3351,Z7650,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4410,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1885,Z5539,Z1885,Z1885⟩,⟨Z2645,(R (R Z6639 u40 40) u104 104),Z2645,Z2645⟩⟩,⟨⟨(R u76 Z176 76),Z3598,(R (R Z7748 u40 40) u104 104),(R u76 Z176 76)⟩,⟨Z1256,Z4816,Z1256,Z1256⟩,⟨Z2104,(R (R Z5736 u106 106) u124 124),Z2104,Z2104⟩,⟨(R u127 Z2834 127),(R Z6876 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3762,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1415 u12 12) u20 20),Z5156,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2326,(R Z5962 u82 82),Z2326,Z2326⟩,⟨(R (R Z3017 u106 106) u124 124),(R (R Z7227 u82 82) u94 94),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z660 79),Z4036,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5262 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2479 u40 40),Z6411,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3202,(R (R Z7382 u40 40) u104 104),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3454,Z7677,(R u65 Z25 65)⟩,⟨(R Z966 u84 84),Z4554,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1920,Z5563,Z1920,Z1920⟩,⟨(R (R Z2697 u84 84) u124 124),Z6702,(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3642,Z7768,(R u65 Z232 65)⟩,⟨Z1288,Z4872,Z1288,Z1288⟩,⟨Z2139,Z5762,Z2139,Z2139⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6964 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z446 65),Z3813,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1471,(R Z5192 u124 124),Z1471,Z1471⟩,⟨Z2353,Z6018,Z2353,Z2353⟩,⟨Z3080,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3080,Z3080⟩⟩,⟨⟨(R u74 Z710 74),(R (R Z4193 u20 20) u84 84),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R Z1763 u106 106),(R (R (R Z5278 u20 20) u84 84) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2526 113),Z6478,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3234 63),(R (R Z7473 u40 40) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3501,(R (R (R Z7698 u40 40) u94 94) u104 104),(R u65 Z62 65)⟩,⟨Z1075,(R Z4672 u106 106),Z1075,Z1075⟩,⟨Z1955,Z5653,Z1955,Z1955⟩,⟨(R u113 Z2739 113),Z6809,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3680,(R (R Z7802 u40 40) u104 104),(R u86 Z281 86)⟩,⟨Z1318,(R (R Z5070 u20 20) u84 84),Z1318,Z1318⟩,⟨Z2215,(R Z5799 u106 106),Z2215,Z2215⟩,⟨(R u49 Z2930 49),Z6999,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z531 15),Z3854,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1512,(R (R Z5224 u20 20) u84 84),Z1512,Z1512⟩,⟨Z2369,Z6098,Z2369,Z2369⟩,⟨(R u63 Z3127 63),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4218 u20 20) u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1813,(R (R (R Z5297 u20 20) u84 84) u106 106),Z1813,Z1813⟩,⟨(R u49 Z2543 49),(R Z6530 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3261 127),Z7594,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3559,(R (R Z7724 u94 94) u108 108),(R u65 Z118 65)⟩,⟨(R u88 Z1162 88),(R (R Z4770 u20 20) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1977,(R Z5692 u106 106),Z1977,Z1977⟩,⟨(R u86 Z2788 86),Z6846,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u15 Z320 15),Z3726,(R (R Z7831 u40 40) u104 104),(R u15 Z320 15)⟩,⟨Z1369,(R Z5131 u106 106),Z1369,Z1369⟩,⟨Z2254,(R Z5839 u106 106),Z2254,Z2254⟩,⟨Z2979,Z7032,Z2979,Z2979⟩⟩,⟨⟨(R u76 Z608 76),Z3883,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5243 u20 20) u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2398,(R Z6210 u82 82),Z2398,Z2398⟩,⟨Z3175,(R Z7332 u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z786 79),(R (R (R Z4247 u20 20) u84 84) u124 124),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1840 u40 40),Z5467,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2594,(R Z6582 u108 108),Z2594,Z2594⟩,⟨(R u127 Z3298 127),Z7630,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3359,(R (R Z7660 u40 40) u104 104),(R u1 Z9 1)⟩,⟨(R Z888 u20 20),Z4476,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1894,Z5545,Z1894,Z1894⟩,⟨Z2664,(R (R Z6646 u40 40) u104 104),Z2664,Z2664⟩⟩,⟨⟨(R Z190 u84 84),Z3615,(R (R Z7752 u40 40) u104 104),(R Z190 u84 84)⟩,⟨Z1262,Z4823,Z1262,Z1262⟩,⟨Z2109,(R Z5748 u124 124),Z2109,Z2109⟩,⟨(R u127 Z2846 127),(R Z6905 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u88 Z385 88),Z3767,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1421,(R Z5163 u124 124),Z1421,Z1421⟩,⟨Z2330,(R Z5986 u94 94),Z2330,Z2330⟩,⟨(R u63 Z3031 63),(R Z7232 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z685,(R (R Z4122 u20 20) u84 84),Z685,Z685⟩,⟨Z1712,(R (R (R Z5266 u20 20) u84 84) u124 124),Z1712,Z1712⟩,⟨(R Z2504 u104 104),Z6426,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3211,(R (R Z7427 u40 40) u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3460,(R Z7681 u108 108),(R u65 Z29 65)⟩,⟨Z1038,(R Z4584 u124 124),Z1038,Z1038⟩,⟨Z1929,(R Z5569 u106 106),Z1929,Z1929⟩,⟨(R u49 Z2701 49),Z6721,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3649,(R (R Z7778 u40 40) u104 104),(R u65 Z239 65)⟩,⟨Z1293,(R (R Z5058 u20 20) u84 84),Z1293,Z1293⟩,⟨Z2147,(R (R Z5772 u106 106) u124 124),Z2147,Z2147⟩,⟨(R u88 Z2889 88),(R (R Z6975 u40 40) u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z452 65),Z3823,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1493,(R (R Z5211 u20 20) u84 84),Z1493,Z1493⟩,⟨Z2357,(R Z6034 u82 82),Z2357,Z2357⟩,⟨Z3085,(R Z7255 u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4198 u20 20) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1787,(R (R (R Z5283 u20 20) u84 84) u124 124),Z1787,Z1787⟩,⟨(R u113 Z2530 113),Z6490,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3247 63),(R (R Z7571 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3519,(R Z7708 u94 94),(R u65 Z68 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4708,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z1959,Z5660,Z1959,Z1959⟩,⟨Z2750,(R (R Z6822 u40 40) u104 104),Z2750,Z2750⟩⟩,⟨⟨(R u86 Z287 86),Z3686,(R (R (R Z7818 u40 40) u104 104) u108 108),(R u86 Z287 86)⟩,⟨Z1341,Z5103,Z1341,Z1341⟩,⟨(R Z2236 u108 108),(R Z5805 u124 124),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u113 Z2946 113),Z7014,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3864,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1521 u22 22),(R (R (R Z5228 u20 20) u84 84) u106 106),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2377,(R Z6186 u82 82),Z2377,Z2377⟩,⟨(R u63 Z3138 63),(R (R Z7283 u82 82) u108 108),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4226 u20 20) u84 84) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1818,(R (R Z5302 u20 20) u84 84),Z1818,Z1818⟩,⟨(R u49 Z2547 49),(R (R Z6542 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3266 63),Z7602,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3566,(R Z7728 u94 94),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z4774 u20 20) u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2003,(R Z5707 u124 124),Z2003,Z2003⟩,⟨(R u86 Z2794 86),Z6855,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u79 Z335 79),Z3735,(R Z7836 u108 108),(R u79 Z335 79)⟩,⟨Z1376,Z5137,Z1376,Z1376⟩,⟨(R Z2264 u12 12),(R (R Z5845 u106 106) u124 124),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z2987,(R Z7190 u82 82),Z2987,Z2987⟩⟩,⟨⟨(R u15 Z621 15),Z3903,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1627 u24 24),(R (R Z5247 u20 20) u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6226 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3186,(R Z7343 u94 94),Z3186,Z3186⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4316,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1848,Z5521,Z1848,Z1848⟩,⟨(R u49 Z2598 49),Z6598,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3317,(R Z7637 u94 94),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3378,(R (R (R Z7668 u40 40) u104 104) u108 108),(R u1 Z15 1)⟩,⟨Z935,Z4498,Z935,Z935⟩,⟨Z1900,(R Z5552 u106 106),Z1900,Z1900⟩,⟨(R Z2671 u20 20),(R Z6654 u108 108),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u1 Z201 1),Z3619,Z7758,(R u1 Z201 1)⟩,⟨Z1268,Z4850,Z1268,Z1268⟩,⟨Z2128,(R Z5754 u106 106),Z2128,Z2128⟩,⟨(R u127 Z2852 127),(R (R Z6912 u82 82) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z406,Z3793,Z406,Z406⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z5174 u106 106),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨Z2344,Z5998,Z2344,Z2344⟩,⟨(R u127 Z3061 127),(R Z7236 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z694 u10 10),Z4152,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1736,(R (R (R Z5270 u20 20) u84 84) u106 106),Z1736,Z1736⟩,⟨(R u49 Z2511 49),(R Z6450 u94 94),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3220,(R (R Z7446 u40 40) u104 104),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3488,Z7687,(R u65 Z34 65)⟩,⟨(R Z1048 u22 22),Z4606,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1933,Z5577,Z1933,Z1933⟩,⟨(R u49 Z2713 49),(R Z6755 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z258,Z3661,(R Z7788 u108 108),Z258⟩,⟨Z1301,(R (R Z5062 u20 20) u84 84),Z1301,Z1301⟩,⟨Z2157,(R Z5781 u124 124),Z2157,Z2157⟩,⟨(R u88 Z2903 88),Z6981,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u76 (R u74 Z496 74) 76),Z3830,(R u76 (R u74 Z496 74) 76),(R u76 (R u74 Z496 74) 76)⟩,⟨(R Z1497 u94 94),(R (R (R Z5215 u20 20) u84 84) u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2361,Z6062,Z2361,Z2361⟩,⟨Z3091,(R Z7262 u82 82),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4206 u20 20) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1796,(R (R Z5288 u20 20) u84 84),Z1796,Z1796⟩,⟨(R u113 Z2534 113),(R (R (R Z6505 u40 40) u94 94) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3251 127),(R Z7578 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3536,(R (R (R Z7714 u40 40) u94 94) u104 104),(R u1 Z90 1)⟩,⟨Z1142,Z4720,Z1142,Z1142⟩,⟨Z1969,Z5667,Z1969,Z1969⟩,⟨Z2767,(R (R (R Z6832 u40 40) u94 94) u104 104),Z2767,Z2767⟩⟩,⟨⟨(R u86 Z292 86),Z3701,(R (R (R Z7823 u40 40) u104 104) u108 108),(R u86 Z292 86)⟩,⟨Z1349,Z5107,Z1349,Z1349⟩,⟨Z2241,Z5813,Z2241,Z2241⟩,⟨(R u113 Z2955 113),(R (R Z7019 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3874,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1526 u22 22),(R (R Z5232 u20 20) u84 84),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2384,(R Z6198 u82 82),Z2384,Z2384⟩,⟨(R u127 Z3152 127),(R Z7289 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4234 u20 20) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1826,(R (R Z5307 u20 20) u84 84),Z1826,Z1826⟩,⟨(R u49 Z2551 49),(R Z6550 u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3270 63),(R (R Z7614 u40 40) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z154,Z3579,(R (R Z7734 u40 40) u104 104),Z154⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z4778 u20 20) u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2025 u104 104),Z5713,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u86 Z2799 86),(R (R Z6865 u40 40) u104 104),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u79 Z344 79),Z3745,(R Z7846 u108 108),(R u79 Z344 79)⟩,⟨Z1390,Z5144,Z1390,Z1390⟩,⟨(R Z2268 u12 12),(R (R Z5852 u106 106) u124 124),(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨Z2991,(R (R Z7197 u82 82) u108 108),Z2991,Z2991⟩⟩,⟨⟨(R u79 Z645 79),Z3996,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1631 u24 24),(R (R Z5254 u20 20) u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6311,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3194,(R Z7352 u94 94),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z794 79),Z4387,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5531,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u113 Z2622 113),Z6622,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3321,(R Z7641 u94 94),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3397,(R (R Z7672 u40 40) u104 104),(R u65 Z21 65)⟩,⟨Z961,Z4534,Z961,Z961⟩,⟨Z1907,Z5556,Z1907,Z1907⟩,⟨Z2685,(R Z6674 u108 108),Z2685,Z2685⟩⟩,⟨⟨(R u65 Z221 65),Z3635,(R Z7762 u108 108),(R u65 Z221 65)⟩,⟨Z1283,(R Z4866 u124 124),Z1283,Z1283⟩,⟨(R Z2134 u106 106),Z5758,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2870,(R (R Z6925 u40 40) u104 104),Z2870,Z2870⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3799,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1464,Z5186,Z1464,Z1464⟩,⟨Z2349,Z6007,Z2349,Z2349⟩,⟨Z3073,(R (R Z7244 u82 82) u94 94),Z3073,Z3073⟩⟩,⟨⟨(R u74 Z702 74),Z4170,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R Z1759 u106 106),(R (R Z5274 u20 20) u84 84),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2518 49),(R (R Z6467 u40 40) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3227 u94 94),(R (R (R Z7469 u40 40) u104 104) u108 108),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3495,(R (R Z7692 u94 94) u108 108),(R u1 Z39 1)⟩,⟨(R u86 Z1057 86),(R Z4656 u106 106),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1943,(R Z5596 u124 124),Z1943,Z1943⟩,⟨(R u113 Z2731 113),Z6783,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3668,(R (R (R Z7798 u40 40) u104 104) u108 108),(R Z272 u22 22)⟩,⟨(R Z1312 u10 10),(R (R (R Z5066 u20 20) u84 84) u106 106),(R Z1312 u10 10),(R Z1312 u10 10)⟩,⟨Z2191,(R Z5789 u106 106),Z2191,Z2191⟩,⟨(R u49 Z2917 49),(R Z6991 u94 94),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R (R u74 Z510 74) u106 106),Z3843,(R (R u74 Z510 74) u106 106),(R (R u74 Z510 74) u106 106)⟩,⟨Z1504,(R (R (R Z5220 u20 20) u84 84) u124 124),Z1504,Z1504⟩,⟨Z2365,(R (R Z6075 u40 40) u104 104),Z2365,Z2365⟩,⟨Z3096,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4212 u20 20) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1800,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1800,Z1800⟩,⟨(R u113 Z2538 113),(R (R Z6514 u94 94) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3256 127),(R Z7586 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3542,(R (R Z7718 u94 94) u108 108),(R u1 Z104 1)⟩,⟨(R u88 Z1156 88),Z4754,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z1973 u104 104),Z5679,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2778 u22 22),Z6839,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u15 Z302 15),Z3710,(R (R Z7827 u40 40) u104 104),(R u15 Z302 15)⟩,⟨Z1356,Z5114,Z1356,Z1356⟩,⟨Z2247,(R (R Z5821 u106 106) u124 124),Z2247,Z2247⟩,⟨Z2965,Z7026,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z599 76),Z3879,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5236 u20 20) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2394,(R (R (R Z6205 u40 40) u82 82) u104 104),Z2394,Z2394⟩,⟨(R u127 Z3163 127),(R Z7321 u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4239 u20 20) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1833,(R (R Z5311 u20 20) u84 84),Z1833,Z1833⟩,⟨(R u113 Z2572 113),Z6566,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3274 63),(R Z7623 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3589,(R Z7743 u108 108),(R (R Z165 u12 12) u20 20)⟩,⟨Z1239,(R (R (R Z4782 u20 20) u84 84) u124 124),Z1239,Z1239⟩,⟨Z2083,(R Z5723 u124 124),Z2083,Z2083⟩,⟨(R u63 Z2811 63),(R Z6869 u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z354,Z3758,Z354,Z354⟩,⟨Z1395,Z5148,Z1395,Z1395⟩,⟨Z2316,Z5870,Z2316,Z2316⟩,⟨(R Z3013 u124 124),(R (R (R Z7220 u40 40) u82 82) u104 104),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u79 Z656 79),Z4018,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5258 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2475 u40 40),Z6338,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3198,(R (R Z7370 u40 40) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4400,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5535 u106 106),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u113 Z2633 113),(R (R (R Z6633 u40 40) u104 104) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3326,Z7646,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3352,Z7651,(R u1 Z6 1)⟩,⟨(R (R Z885 u20 20) u22 22),Z4418,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1886,Z5541,Z1886,Z1886⟩,⟨Z2647,(R (R Z6642 u40 40) u104 104),Z2647,Z2647⟩⟩,⟨⟨(R u76 Z178 76),Z3602,(R (R (R Z7749 u40 40) u104 104) u108 108),(R u76 Z178 76)⟩,⟨Z1257,(R Z4819 u106 106),Z1257,Z1257⟩,⟨Z2105,(R Z5737 u106 106),Z2105,Z2105⟩,⟨(R u127 Z2837 127),(R Z6877 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3763,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1416 u20 20),(R Z5158 u106 106),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2327,Z5970,Z2327,Z2327⟩,⟨Z3018,(R Z7228 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z669,Z4038,Z669,Z669⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5263 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6414,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3203,(R Z7391 u108 108),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3455,(R Z7678 u108 108),(R u65 Z26 65)⟩,⟨(R Z967 u84 84),Z4560,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1922,(R Z5566 u106 106),Z1922,Z1922⟩,⟨(R (R Z2698 u84 84) u124 124),Z6706,(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3644,(R (R Z7769 u40 40) u104 104),(R u65 Z233 65)⟩,⟨Z1289,Z4873,Z1289,Z1289⟩,⟨Z2141,(R Z5769 u106 106),Z2141,Z2141⟩,⟨(R (R Z2884 u24 24) u40 40),Z6968,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z447 65),Z3814,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1490,(R (R Z5208 u20 20) u84 84),Z1490,Z1490⟩,⟨Z2354,Z6019,Z2354,Z2354⟩,⟨Z3081,(R Z7251 u82 82),Z3081,Z3081⟩⟩,⟨⟨Z712,(R (R Z4194 u20 20) u84 84),Z712,Z712⟩,⟨Z1765,(R (R Z5279 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u113 Z2527 113),Z6482,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3237 63),(R Z7479 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3505,(R Z7704 u94 94),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4678,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z1956,Z5654,Z1956,Z1956⟩,⟨(R u113 Z2743 113),(R (R Z6811 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z282,Z3682,(R Z7803 u108 108),Z282⟩,⟨(R u74 Z1324 74),(R (R (R Z5071 u20 20) u84 84) u124 124),(R u74 Z1324 74),(R u74 Z1324 74)⟩,⟨Z2229,(R (R Z5800 u106 106) u124 124),Z2229,Z2229⟩,⟨(R u49 Z2932 49),(R (R Z7002 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3859,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1513,(R (R Z5225 u20 20) u84 84),Z1513,Z1513⟩,⟨Z2370,(R Z6175 u82 82),Z2370,Z2370⟩,⟨(R u63 Z3128 63),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4219 u20 20) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1814,(R (R Z5299 u20 20) u84 84),Z1814,Z1814⟩,⟨(R u49 Z2544 49),Z6534,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3263 127),Z7596,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3561,(R (R Z7725 u94 94) u108 108),(R u65 Z126 65)⟩,⟨Z1167,(R (R Z4771 u20 20) u84 84),Z1167,Z1167⟩,⟨(R Z1999 u40 40),(R Z5703 u124 124),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u86 Z2789 86),Z6847,(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R u79 Z328 79),Z3729,(R (R Z7832 u40 40) u104 104),(R u79 Z328 79)⟩,⟨Z1370,Z5134,Z1370,Z1370⟩,⟨Z2256,(R (R Z5841 u106 106) u124 124),Z2256,Z2256⟩,⟨Z2981,(R (R Z7177 u82 82) u94 94),Z2981,Z2981⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z3884,(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5244 u20 20) u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2399 u106 106),(R (R Z6214 u82 82) u108 108),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3177,(R (R Z7336 u40 40) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4249 u20 20) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1843 u40 40),(R Z5471 u124 124),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u49 Z2595 49),Z6586,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3299 127),(R Z7633 u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3372,(R Z7662 u108 108),(R u1 Z11 1)⟩,⟨(R Z889 u22 22),Z4478,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1896,Z5547,Z1896,Z1896⟩,⟨Z2668,(R (R Z6647 u40 40) u104 104),Z2668,Z2668⟩⟩,⟨⟨Z194,Z3616,(R (R Z7753 u40 40) u104 104),Z194⟩,⟨Z1264,Z4825,Z1264,Z1264⟩,⟨Z2121,Z5749,Z2121,Z2121⟩,⟨(R u127 Z2847 127),(R (R Z6906 u82 82) u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u88 Z391 88),Z3769,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u76 Z1423 76),Z5164,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2338,Z5990,Z2338,Z2338⟩,⟨(R u63 Z3037 63),(R (R Z7233 u82 82) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z691,(R (R Z4123 u20 20) u84 84),Z691,Z691⟩,⟨Z1723,(R (R Z5267 u20 20) u84 84),Z1723,Z1723⟩,⟨(R (R Z2505 u104 104) u108 108),Z6434,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3214,(R Z7429 u108 108),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3464,Z7682,(R u65 Z30 65)⟩,⟨(R Z1044 u22 22),(R Z4596 u106 106),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1930,(R Z5571 u106 106),Z1930,Z1930⟩,⟨(R u49 Z2705 49),(R (R Z6724 u40 40) u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z244,Z3651,(R (R Z7779 u40 40) u104 104),Z244⟩,⟨Z1295,(R (R Z5059 u20 20) u84 84),Z1295,Z1295⟩,⟨Z2148,(R Z5773 u106 106),Z2148,Z2148⟩,⟨(R u88 Z2892 88),Z6976,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u76 (R u74 Z486 74) 76),Z3826,(R u76 (R u74 Z486 74) 76),(R u76 (R u74 Z486 74) 76)⟩,⟨(R Z1494 u94 94),(R (R Z5212 u20 20) u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2358,Z6042,Z2358,Z2358⟩,⟨Z3086,(R Z7256 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4199 u20 20) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1788,(R (R Z5284 u20 20) u84 84),Z1788,Z1788⟩,⟨(R u113 Z2531 113),(R Z6494 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3248 127),Z7572,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3521,(R Z7711 u94 94),(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z4710,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z1960,(R Z5661 u124 124),Z1960,Z1960⟩,⟨Z2753,(R Z6824 u108 108),Z2753,Z2753⟩⟩,⟨⟨Z288,Z3688,(R (R Z7819 u40 40) u104 104),Z288⟩,⟨Z1343,Z5104,Z1343,Z1343⟩,⟨(R Z2237 u108 108),Z5807,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u113 Z2947 113),(R (R Z7016 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3866,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1522 u22 22),(R (R Z5229 u20 20) u84 84),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2378,(R (R Z6190 u82 82) u94 94),Z2378,Z2378⟩,⟨(R u63 Z3139 63),(R (R Z7284 u82 82) u108 108),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z4228 u20 20) u84 84) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1820,(R (R Z5303 u20 20) u84 84),Z1820,Z1820⟩,⟨(R u49 Z2548 49),(R (R Z6543 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3267 63),(R (R Z7605 u40 40) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3572,(R Z7729 u94 94),(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z4775 u20 20) u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2015,Z5708,Z2015,Z2015⟩,⟨(R u86 Z2795 86),(R (R Z6856 u40 40) u104 104),(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨(R u79 Z340 79),Z3739,Z7842,(R u79 Z340 79)⟩,⟨Z1382,Z5138,Z1382,Z1382⟩,⟨(R Z2265 u12 12),(R Z5847 u106 106),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z2988,(R (R Z7191 u82 82) u94 94),Z2988,Z2988⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z3907 u20 20) u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1628 u24 24),(R (R Z5248 u20 20) u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6230 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3188,(R (R (R Z7346 u40 40) u94 94) u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4374,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1854,Z5522,Z1854,Z1854⟩,⟨(R u49 Z2609 49),(R (R Z6602 u40 40) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3318,(R (R Z7638 u94 94) u108 108),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3380,(R (R Z7669 u40 40) u104 104),(R u1 Z18 1)⟩,⟨(R Z940 u20 20),Z4502,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1901,Z5553,Z1901,Z1901⟩,⟨(R Z2672 u20 20),(R Z6655 u108 108),(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R u1 Z206 1),Z3620,(R Z7759 u108 108),(R u1 Z206 1)⟩,⟨Z1273,Z4859,Z1273,Z1273⟩,⟨(R Z2130 u106 106),Z5755,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2855,(R Z6916 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z420 1),Z3794,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1447,(R (R Z5176 u106 106) u124 124),Z1447,Z1447⟩,⟨Z2345,(R (R Z6002 u40 40) u104 104),Z2345,Z2345⟩,⟨(R u127 Z3062 127),(R Z7237 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z695,Z4154,Z695,Z695⟩,⟨Z1737,(R (R Z5271 u20 20) u84 84),Z1737,Z1737⟩,⟨(R u49 Z2512 49),Z6458,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3224,(R Z7448 u108 108),Z3224,Z3224⟩⟩⟩,⟨⟨⟨Z35,Z3489,(R Z7689 u94 94),Z35⟩,⟨(R u86 Z1051 86),Z4638,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1934,Z5580,Z1934,Z1934⟩,⟨(R u49 Z2718 49),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z262,Z3663,(R Z7790 u108 108),Z262⟩,⟨Z1303,(R (R Z5063 u20 20) u84 84),Z1303,Z1303⟩,⟨(R Z2159 u10 10),(R Z5784 u124 124),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z2906 u104 104),(R (R (R Z6985 u40 40) u94 94) u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u76 (R u74 Z497 74) 76),Z3831,(R u76 (R u74 Z497 74) 76),(R u76 (R u74 Z497 74) 76)⟩,⟨Z1499,(R (R Z5217 u20 20) u84 84),Z1499,Z1499⟩,⟨Z2362,Z6066,Z2362,Z2362⟩,⟨Z3092,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4209 u20 20) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1797,(R (R Z5289 u20 20) u84 84),Z1797,Z1797⟩,⟨(R u113 Z2535 113),(R (R (R Z6506 u40 40) u94 94) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3252 127),(R (R (R Z7581 u40 40) u94 94) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3538,(R (R (R Z7715 u40 40) u94 94) u104 104),(R u1 Z91 1)⟩,⟨(R Z1151 u24 24),(R Z4722 u124 124),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1970,Z5668,Z1970,Z1970⟩,⟨(R Z2775 u22 22),(R (R Z6834 u94 94) u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u86 Z293 86),Z3703,(R (R (R Z7824 u40 40) u104 104) u108 108),(R u86 Z293 86)⟩,⟨Z1350,(R Z5108 u106 106),Z1350,Z1350⟩,⟨Z2243,(R Z5814 u124 124),Z2243,Z2243⟩,⟨(R u113 Z2956 113),(R (R Z7020 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3875,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1553,(R (R (R Z5233 u20 20) u84 84) u124 124),Z1553,Z1553⟩,⟨Z2388,(R Z6199 u82 82),Z2388,Z2388⟩,⟨(R u127 Z3153 127),(R Z7290 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4235 u20 20) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1827,(R (R (R Z5308 u20 20) u84 84) u124 124),Z1827,Z1827⟩,⟨(R u113 Z2568 113),(R Z6551 u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3271 63),(R (R Z7615 u40 40) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3582,(R Z7736 u108 108),(R (R Z162 u12 12) u20 20)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z4779 u20 20) u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2027 u104 104),(R Z5715 u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2800,(R (R Z6866 u40 40) u104 104),Z2800,Z2800⟩⟩,⟨⟨(R u79 Z346 79),Z3746,(R Z7847 u108 108),(R u79 Z346 79)⟩,⟨Z1392,Z5145,Z1392,Z1392⟩,⟨Z2295,Z5853,Z2295,Z2295⟩,⟨Z2998,(R Z7200 u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z646 79),Z4002,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u88 Z1649 88),(R (R Z5255 u20 20) u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6314,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3195,(R (R Z7355 u40 40) u104 104),Z3195,Z3195⟩⟩,⟨⟨Z811,Z4388,Z811,Z811⟩,⟨(R Z1867 u104 104),Z5532,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2623 113),Z6626,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3322,(R Z7642 u94 94),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3399,(R Z7673 u108 108),(R u65 Z22 65)⟩,⟨Z962,Z4538,Z962,Z962⟩,⟨Z1912,Z5558,Z1912,Z1912⟩,⟨(R Z2694 u124 124),(R Z6678 u108 108),(R Z2694 u124 124),(R Z2694 u124 124)⟩⟩,⟨⟨(R u65 Z225 65),Z3637,Z7764,(R u65 Z225 65)⟩,⟨Z1285,Z4867,Z1285,Z1285⟩,⟨Z2135,(R Z5759 u124 124),Z2135,Z2135⟩,⟨(R Z2880 u40 40),(R (R Z6939 u40 40) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3800,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1465,(R Z5188 u124 124),Z1465,Z1465⟩,⟨Z2350,(R Z6010 u108 108),Z2350,Z2350⟩,⟨Z3074,(R (R Z7245 u82 82) u94 94),Z3074,Z3074⟩⟩,⟨⟨(R u74 Z704 74),Z4174,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R Z1760 u106 106),(R (R (R Z5275 u20 20) u84 84) u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2519 49),Z6470,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R Z3228 u94 94),(R (R Z7470 u40 40) u104 104),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3496,(R Z7693 u94 94),(R u1 Z41 1)⟩,⟨(R u86 Z1058 86),(R Z4658 u106 106),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1944,Z5598,Z1944,Z1944⟩,⟨(R u113 Z2732 113),(R (R Z6786 u40 40) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3670,(R (R Z7799 u40 40) u104 104),(R Z273 u22 22)⟩,⟨(R Z1313 u10 10),(R (R Z5067 u20 20) u84 84),(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2210,(R Z5794 u124 124),Z2210,Z2210⟩,⟨(R u49 Z2920 49),Z6993,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z512,Z3847,Z512,Z512⟩,⟨Z1506,(R (R Z5221 u20 20) u84 84),Z1506,Z1506⟩,⟨Z2366,Z6078,Z2366,Z2366⟩,⟨Z3124,(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4213 u20 20) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1801,(R (R (R Z5294 u20 20) u84 84) u106 106),Z1801,Z1801⟩,⟨(R u113 Z2540 113),(R Z6518 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3257 127),(R Z7587 u94 94),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3543,(R Z7719 u94 94),(R u65 Z115 65)⟩,⟨(R u88 Z1158 88),Z4758,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z1974 u104 104),(R Z5687 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2779 u22 22),(R (R Z6841 u40 40) u104 104),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u15 Z305 15),Z3718,(R (R Z7828 u40 40) u104 104),(R u15 Z305 15)⟩,⟨Z1363,Z5117,Z1363,Z1363⟩,⟨Z2248,Z5828,Z2248,Z2248⟩,⟨Z2968,(R Z7027 u108 108),Z2968,Z2968⟩⟩,⟨⟨(R u76 (R u74 Z602 74) 76),Z3880,(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5237 u20 20) u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2395 u106 106),(R (R (R Z6206 u40 40) u82 82) u104 104),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3164 127),Z7322,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4242 u20 20) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1834,(R (R (R Z5312 u20 20) u84 84) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2573 113),Z6570,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3292 127),(R Z7624 u108 108),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z3591,Z7744,(R (R Z167 u12 12) u20 20)⟩,⟨Z1242,(R (R Z4783 u20 20) u84 84),Z1242,Z1242⟩,⟨Z2084,Z5724,Z2084,Z2084⟩,⟨(R u63 Z2814 63),Z6873,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z364,Z3759,Z364,Z364⟩,⟨Z1398,(R Z5150 u106 106),Z1398,Z1398⟩,⟨Z2317,(R Z5871 u124 124),Z2317,Z2317⟩,⟨(R (R Z3014 u106 106) u124 124),(R (R Z7222 u82 82) u108 108),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z657 79),Z4030,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5259 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2476 u40 40),Z6346,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3199,(R (R (R Z7378 u40 40) u104 104) u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4404,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1871,Z5536,Z1871,Z1871⟩,⟨(R u113 Z2634 113),(R (R (R Z6634 u40 40) u104 104) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3328,(R Z7647 u108 108),Z3328,Z3328⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36201 ok36201)
