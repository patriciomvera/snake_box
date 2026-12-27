import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s30613 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 6936741474914936373286) (lf 57349)) (node (lf 1826967) (lf 1008885487811264528) (lf 1826967) (lf 1826967)) (node (lf 15638012101) (lf 8855446079352376918102) (lf 15638012101) (lf 15638012101)) (node (lf 9224444023324234301610) (lf 7305676339897124077576) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79791760533807327459983364) (lf 3342709) (lf 111062620389426) (lf 79791760533807327459983364)) (node (lf 90068884532267569981440010) (lf 819750793317351470) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728595) (lf 9932890132) (lf 1728595) (lf 1728595)) (node (lf 16712114405) (lf 91268860657676) (lf 16712114405) (lf 16712114405))) (node (node (lf 1224996691971784712) (lf 1080959579020197934) (lf 8117459212916736180292) (lf 1224996691971784712)) (node (lf 64325524332597) (lf 1008916274136809524) (lf 64325524332597) (lf 64325524332597)) (node (lf 9224371956382669815962) (lf 12819251250) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16443482301) (lf 6789140490831622602772) (lf 16443482301) (lf 16443482301))) (node (node (lf 88520954912905) (lf 119857706909772) (lf 88520954912905) (lf 88520954912905)) (node (lf 1548349) (lf 1117002666804314176) (lf 1548349) (lf 1548349)) (node (lf 7315693605) (lf 990902975072010314) (lf 7315693605) (lf 7315693605)) (node (lf 3522833) (lf 6789167521225479897124) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1204363) (lf 3162451) (lf 115459861659686) (lf 1204363)) (node (lf 15100813457) (lf 83567984410648) (lf 15100813457) (lf 15100813457)) (node (lf 129207314800843) (lf 945860934235734024) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194343) (lf 8560136001704948105224) (lf 16175194343) (lf 16175194343))) (node (node (lf 13490135177) (lf 89619861766160) (lf 9002857885863061717048) (lf 13490135177)) (node (lf 7315365925) (lf 95662612414510) (lf 7315365925) (lf 7315365925)) (node (lf 981902380672499858) (lf 1004403882979688484) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577781943) (lf 7453286323483111211020) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570207763) (lf 123158389325876) (lf 8707908145663846449220) (lf 5570207763)) (node (lf 101717107957927) (lf 1117010363385823284) (lf 101717107957927) (lf 101717107957927)) (node (lf 794719) (lf 990896933730746424) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 6789203541226405904404) (lf 2105591) (lf 2105591))) (node (node (lf 12550627475) (lf 136352529055828) (lf 12550627475) (lf 12550627475)) (node (lf 11806492703664705568800) (lf 131948912214080) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274567) (lf 14764728412) (lf 7047274567) (lf 7047274567)) (node (lf 3195173) (lf 97867541135396) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630814725) (lf 3244381) (lf 8707709972986590625834) (lf 4630814725)) (node (lf 56628540203047) (lf 8264979098121896673304) (lf 56628540203047) (lf 56628540203047)) (node (lf 59928551661581) (lf 860288693293219852) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194349) (lf 8707908112678497615880) (lf 16175194349) (lf 16175194349))) (node (node (lf 7453250302387237781643) (lf 1008913528579162128) (lf 9002956965054864048184) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 981880382318870574) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308438262509879316) (lf 1062972118612672548) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153058410315284712) (lf 8117414146134136815628) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 29138736029701) (lf 1008908582051905594) (lf 120960372670546) (lf 29138736029701)) (node (lf 66524279136309) (lf 1080963973643763766) (lf 66524279136309) (lf 66524279136309)) (node (lf 1153045214564941984) (lf 1004423675799896124) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034801) (lf 103364025614356) (lf 8658034801) (lf 8658034801))) (node (node (lf 14832607393) (lf 7895891089861657165840) (lf 14832607393) (lf 14832607393)) (node (lf 97926681115943859833552900) (lf 927851480038883400) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 66528037642341) (lf 1099005865245966440) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162419) (lf 8560136017098110894116) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9597689991) (lf 3178857) (lf 6936804531906789441586) (lf 9597689991)) (node (lf 12416508041) (lf 981868287690899480) (lf 12416508041) (lf 12416508041)) (node (lf 15101190345) (lf 860277698713649172) (lf 15101190345) (lf 15101190345)) (node (lf 16846332147) (lf 6567779557548658819084) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956875) (lf 1080971123154092056) (lf 8560181066288524214332) (lf 9731956875)) (node (lf 1089973376620322978) (lf 102260219002932) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133398278219) (lf 14966669354) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250171) (lf 8117477196528920117260) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268893319) (lf 123156241842240) (lf 10268893319) (lf 10268893319)) (node (lf 94905178124558541550665770) (lf 981886979388473402) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1990887) (lf 1044942878508122180) (lf 1990887) (lf 1990887)) (node (lf 3252619) (lf 8117513229723985657876) (lf 3252619) (lf 3252619))) (node (node (lf 221199) (lf 819734301314039824) (lf 221199) (lf 221199)) (node (lf 127008023060679) (lf 1008923970718318668) (lf 127008023060679) (lf 127008023060679)) (node (lf 16712016073) (lf 7231790284410349322248) (lf 16712016073) (lf 16712016073)) (node (lf 3350935) (lf 8117477209723059650596) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548869) (lf 3195211) (lf 6936804525309719674918) (lf 548869)) (node (lf 1318945) (lf 8265123208911926280208) (lf 1318945) (lf 1318945)) (node (lf 1044945627757707400) (lf 630578720997998600) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584194637) (lf 6936777487219280986120) (lf 7584194637) (lf 7584194637))) (node (node (lf 84122371432583) (lf 3506553) (lf 129754318340146) (lf 84122371432583)) (node (lf 837765199679471754) (lf 927837185984856110) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 50033483997203) (lf 1044940126843371540) (lf 50033483997203) (lf 50033483997203)) (node (lf 8121147447) (lf 6936741460621285212172) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187983) (lf 102265520603188) (lf 8707773037675025088580) (lf 1187983)) (node (lf 33538661720085) (lf 117653516156980) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133398294605) (lf 1062954527366152242) (lf 51133398294605) (lf 51133398294605)) (node (lf 1153058959936684220) (lf 7453223277486374420500) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 720660063086346376) (lf 123151745384515) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1548475) (lf 119852807848000) (lf 1548475) (lf 1548475)) (node (lf 15906709733) (lf 1062972121162809418) (lf 15906709733) (lf 15906709733)) (node (lf 3293461) (lf 7453250307880231714852) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597587) (lf 3342675) (lf 6789203553321033809962) (lf 1597587)) (node (lf 417827) (lf 981868287690702872) (lf 417827) (lf 417827)) (node (lf 981897982089117834) (lf 990866691188293640) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911055) (lf 107761266884616) (lf 16040911055) (lf 16040911055))) (node (node (lf 5033271307) (lf 89619861864464) (lf 107764488110136) (lf 5033271307)) (node (lf 1351139265865924644) (lf 1080959575597252654) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 51132995625029) (lf 882795693293994020) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306077753) (lf 8707664920497642422284) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10403094675) (lf 900827140072210486) (lf 120959567364166) (lf 10403094675)) (node (lf 100617327796375) (lf 1080987063388209204) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843423) (lf 1098983324787834936) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 97866467393556) (lf 2056439) (lf 2056439))) (node (node (lf 14698373275) (lf 1008926176385433690) (lf 14698373275) (lf 14698373275)) (node (lf 614467) (lf 1008926169741606976) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 15571083368) (lf 16040927463) (lf 16040927463)) (node (lf 3162407) (lf 9002812838871671652388) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221568645) (lf 3375457) (lf 8560172049193664806954) (lf 13221568645)) (node (lf 12282355879) (lf 83568521379864) (lf 12282355879) (lf 12282355879)) (node (lf 12249124504285601103884) (lf 909832137485139980) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175177961) (lf 6567707499954620760076) (lf 16175177961) (lf 16175177961))) (node (node (lf 9887797105876965343236) (lf 878304192119652376) (lf 134152767569976) (lf 9887797105876965343236)) (node (lf 16174669969) (lf 837769590141796404) (lf 16174669969) (lf 16174669969)) (node (lf 12618104422856248573974) (lf 11140849702) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1153058410315186360) (lf 7305793435686459179020) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10182981059645083369476) (lf 109964249595968) (lf 9003002015344788996178) (lf 10182981059645083369476)) (node (lf 35737953542169) (lf 981884780365316150) (lf 35737953542169) (lf 35737953542169)) (node (lf 942183) (lf 1099000917242314812) (lf 942183) (lf 942183)) (node (lf 8657969217) (lf 7453367392674450538516) (lf 8657969217) (lf 8657969217))) (node (node (lf 14832607373) (lf 9150269686876188377104) (lf 14832607373) (lf 14832607373)) (node (lf 1026930679425286276) (lf 8855446071655795523656) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282196226605860044872) (lf 6051162634893771505672) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3424565) (lf 7453367401470543560740) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208351879) (lf 3244397) (lf 9002839868166017318962) (lf 11208351879)) (node (lf 1351817) (lf 1008889885857841176) (lf 1351817) (lf 1351817)) (node (lf 15101190289) (lf 860285395295158292) (lf 15101190289) (lf 15101190289)) (node (lf 16577880243) (lf 7305649320498383061004) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222795) (lf 878304193596047406) (lf 9002920938456868274236) (lf 11745222795)) (node (lf 33538930286643) (lf 5100798004) (lf 33538930286643) (lf 33538930286643)) (node (lf 104576584825608357357895706) (lf 1062942977796333610) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846332093) (lf 8117513225325939146764) (lf 16846332093) (lf 16846332093))) (node (node (lf 14429642899) (lf 109964249628744) (lf 14429642899) (lf 14429642899)) (node (lf 103916399648923) (lf 900822185156345914) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925315) (lf 1062972120760156228) (lf 1925315) (lf 1925315)) (node (lf 3326211) (lf 129752305074196) (lf 3326211) (lf 3326211))) (node (node (lf 86441664369572614215221262) (lf 8264979093723850162192) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7896134315035445444742) (lf 981897974504915022) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742763) (lf 6272631650169745866760) (lf 7315742763) (lf 7315742763)) (node (lf 3473729) (lf 8117513238520078680100) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 103365233573926) (lf 1138821)) (node (lf 4362346513) (lf 7379481339386699038744) (lf 4362346513) (lf 4362346513)) (node (lf 58829979639883) (lf 801715506838388744) (lf 58829979639883) (lf 58829979639883)) (node (lf 131957302051044) (lf 7231952413996934955016) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13490004103) (lf 3416479) (lf 9003056040948131495986) (lf 13490004103)) (node (lf 8633913991695749628042) (lf 1116988373152989230) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63228026183699) (lf 1062972117538930708) (lf 63228026183699) (lf 63228026183699)) (node (lf 7986667575) (lf 7748398199865981878284) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187981) (lf 109964249595956) (lf 9002956971651933814852) (lf 1187981)) (node (lf 93091568025198314593337380) (lf 136347495530548) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1567305453124927572) (lf 882810542673657912) (lf 1567305453124927572) (lf 1567305453124927572)) (node (lf 1056879) (lf 8560027921910960783380) (lf 1056879) (lf 1056879))) (node (node (lf 828750302635262088) (lf 113262784577614) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 516143) (lf 113255335444544) (lf 516143) (lf 516143)) (node (lf 16443613413) (lf 14966997074) (lf 16443613413) (lf 16443613413)) (node (lf 3522841) (lf 8560054952304818077732) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1409359877) (lf 3408215) (lf 6936804527508742930474) (lf 1409359877)) (node (lf 1466531) (lf 819738699360550936) (lf 1466531) (lf 1466531)) (node (lf 51132458688581) (lf 1062924286098661384) (lf 51132458688581) (lf 51132458688581)) (node (lf 1974385) (lf 8707754990291166740488) (lf 1974385) (lf 1974385))) (node (node (lf 10403029131) (lf 107212048007184) (lf 9002893914660080746552) (lf 10403029131)) (node (lf 11142112669538808283150) (lf 9150485876150976970798) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 46734814781461) (lf 945860936114782244) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259417144) (lf 7453313345080875483148) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14161207443) (lf 1116992774085738550) (lf 8707908146763358076998) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 8264979114614571089974) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843297) (lf 891817742196850748) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 6936804515414115024916) (lf 2023663) (lf 2023663))) (node (node (lf 12684845197) (lf 1117015865977405536) (lf 12684845197) (lf 12684845197)) (node (lf 1663171) (lf 1117015860944044096) (lf 1663171) (lf 1663171)) (node (lf 16040911047) (lf 16376127604) (lf 16040911047) (lf 16040911047)) (node (lf 3326251) (lf 8560118002699601379364) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074183301) (lf 3490145) (lf 8707755008982864412714) (lf 11074183301)) (node (lf 15503515783) (lf 1080947480969347096) (lf 15503515783) (lf 15503515783)) (node (lf 12322920488879339913230) (lf 12818939916) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1974505) (lf 7748299120674179547148) (lf 1974505) (lf 1974505))) (node (node (lf 1171471) (lf 107212584878104) (lf 7305793462074738245692) (lf 1171471)) (node (lf 32439284441139) (lf 100061195714612) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804116164759) (lf 860290894329774122) (lf 135804116164759) (lf 135804116164759)) (node (lf 8255135803) (lf 8117450174931155845132) (lf 8255135803) (lf 8255135803))) (node (node (lf 83572884127876) (lf 13086851136) (lf 129757942218856) (lf 83572884127876)) (node (lf 12416639129) (lf 1008906378532257846) (lf 12416639129) (lf 12416639129)) (node (lf 942115) (lf 909834883244310596) (lf 942115) (lf 942115)) (node (lf 2105569) (lf 8560172037099036901396) (lf 2105569) (lf 2105569))) (node (node (lf 990895282853200012) (lf 819734300642934800) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 47834058006599) (lf 981897974504865868) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712016103) (lf 7305541231908302716936) (lf 16712016103) (lf 16712016103)) (node (lf 3506487) (lf 8560172045895129923620) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13356032135) (lf 3457393) (lf 8117414167024857743410) (lf 13356032135)) (node (lf 1515657) (lf 8265105198911463276568) (lf 1515657) (lf 1515657)) (node (lf 16174882961) (lf 1004406080929234964) (lf 16174882961) (lf 16174882961)) (node (lf 2007157) (lf 8117306059743079727116) (lf 2007157) (lf 2007157))) (node (node (lf 13892968591) (lf 900827139535339566) (lf 127555966140476) (lf 13892968591)) (node (lf 33538661834789) (lf 119852807749684) (lf 33538661834789) (lf 33538661834789)) (node (lf 121510733373595) (lf 1004403883919212594) (lf 121510733373595) (lf 121510733373595)) (node (lf 17248985325) (lf 129751768203276) (lf 17248985325) (lf 17248985325))) (node (node (lf 7896026202252887867526) (lf 963880284506996808) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 102816351084699) (lf 981886979388637242) (lf 102816351084699) (lf 102816351084699)) (node (lf 8929278100447367282850) (lf 13288333382) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260681) (lf 8707908119275567382548) (lf 3260681) (lf 3260681))) (node (node (lf 1564833) (lf 79170474868752) (lf 1564833) (lf 1564833)) (node (lf 1646665) (lf 8265105228598277226574) (lf 1646665) (lf 1646665)) (node (lf 16846266603) (lf 7305649318299359805448) (lf 16846266603) (lf 16846266603)) (node (lf 3178821) (lf 129753378816036) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3408207) (lf 107763280150566) (lf 1138823)) (node (lf 1319057) (lf 819738698689445912) (lf 1319057) (lf 1319057)) (node (lf 99739700883462732043010058) (lf 882810539452432392) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584211023) (lf 8707691939896383438856) (lf 7584211023) (lf 7584211023))) (node (node (lf 13490004101) (lf 3506559) (lf 103366441533496) (lf 13490004101)) (node (lf 4093992973) (lf 9150404811357684154414) (lf 4093992973) (lf 4093992973)) (node (lf 102158438020455122562727954) (lf 1004396186398179364) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130743) (lf 8707628891700623392780) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 13086916660) (lf 134153572876356) (lf 1204243)) (node (lf 31339772796967) (lf 123151745450036) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101305051) (lf 12348547128) (lf 15101305051) (lf 15101305051)) (node (lf 974943) (lf 6567806583544469602324) (lf 974943) (lf 974943))) (node (node (lf 1269907) (lf 1117005970372755534) (lf 1269907) (lf 1269907)) (node (lf 11806208975238779568160) (lf 1080977167783411776) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443547813) (lf 1062972121699680338) (lf 16443547813) (lf 16443547813)) (node (lf 3473695) (lf 6936777502612443775012) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 7231970447087142141994) (lf 2483134469)) (node (lf 10773348927598900822020) (lf 8264961083723387158552) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 51132458688525) (lf 860277698176778252) (lf 51132458688525) (lf 51132458688525)) (node (lf 1657395039200723052) (lf 120955406614536) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13624270987) (lf 963877532305375248) (lf 8117477220718175928376) (lf 13624270987)) (node (lf 11745452175) (lf 7896134300734210031662) (lf 11745452175) (lf 11745452175)) (node (lf 64327672045589) (lf 14966620196) (lf 64327672045589) (lf 64327672045589)) (node (lf 141303956283625) (lf 8707691942095406694412) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1220629) (lf 102265520750650) (lf 129755928952906) (lf 1220629)) (node (lf 9076653868811560468630) (lf 100061195796534) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450695200) (lf 12819333180) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958079) (lf 8560117993903508357140) (lf 1958079) (lf 1958079))) (node (node (lf 12684894357) (lf 6862873421732043227152) (lf 12684894357) (lf 12684894357)) (node (lf 97926681115943860034904130) (lf 981894675969966152) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15503777959) (lf 1062972122370768988) (lf 15503777959) (lf 15503777959)) (node (lf 3359023) (lf 7305757420083579682852) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1105927) (lf 3195235) (lf 129753781469226) (lf 1105927)) (node (lf 11208532105) (lf 8265042148516679974936) (lf 11208532105) (lf 11208532105)) (node (lf 16040714439) (lf 1062954524816015372) (lf 16040714439) (lf 16040714439)) (node (lf 7852679219) (lf 8707529812508821061644) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301739535) (lf 1008889885857439768) (lf 8560172059089269456956) (lf 5301739535)) (node (lf 92487031319405306755432466) (lf 1080963973643681844) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1108007568553951382) (lf 1004413778987139114) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056379) (lf 108861046964236) (lf 2056379) (lf 2056379))) (node (node (lf 3691192343) (lf 13086916672) (lf 3691192343) (lf 3691192343)) (node (lf 136351858475160) (lf 9150666024534118629430) (lf 136351858475160) (lf 136351858475160)) (node (lf 1990885) (lf 13154902084) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 111060607123476) (lf 3162371) (lf 3162371))) (node (node (lf 270359) (lf 981863889644191760) (lf 270359) (lf 270359)) (node (lf 98531217821732469624815622) (lf 123151745450060) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241481) (lf 8707493781512778776584) (lf 15638241481) (lf 15638241481)) (node (lf 3440955) (lf 8560181053094384680996) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13745036271621) (lf 3424627) (lf 8707746006181656166450) (lf 13745036271621)) (node (lf 1044936279761125512) (lf 8855419023669752184856) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 131955221397648) (lf 1004413777510744084) (lf 131955221397648) (lf 131955221397648)) (node (lf 112434528969722038816768052) (lf 6272640659568023879692) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 18143082815497) (lf 95668451049518) (lf 9003002003250161090620) (lf 18143082815497)) (node (lf 64324987412517) (lf 109956263641140) (lf 64324987412517) (lf 64324987412517)) (node (lf 9224371956933029675210) (lf 882803389875388466) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17248919741) (lf 8707908114877520871436) (lf 17248919741) (lf 17248919741))) (node (node (lf 10330428900450345598984) (lf 1117002671837872200) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9224227824150620029098) (lf 109956263641152) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047258181) (lf 1004418179181199434) (lf 7047258181) (lf 7047258181)) (node (lf 3375377) (lf 7453232293481722200100) (lf 3375377) (lf 3375377))) (node (node (lf 1564827) (lf 8265042144118633463824) (lf 1564827) (lf 1564827)) (node (lf 57729259970569) (lf 1008923970718318676) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 9002749773083725561864) (lf 16040943787) (lf 16040943787)) (node (lf 3293509) (lf 9003001990056021557284) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90117) (lf 3293511) (lf 7231889380094826070054) (lf 90117)) (node (lf 1564815) (lf 8043708236831480463376) (lf 1564815) (lf 1564815)) (node (lf 13490495625) (lf 8855446081551400173658) (lf 13490495625) (lf 13490495625)) (node (lf 1941613) (lf 93467615510536) (lf 1941613) (lf 1941613))) (node (node (lf 9740205138888510980100) (lf 3252619) (lf 9002920932959310135346) (lf 9740205138888510980100)) (node (lf 102816082649227) (lf 95661807009838) (lf 102816082649227) (lf 102816082649227)) (node (lf 50033618231379) (lf 14966489108) (lf 50033618231379) (lf 50033618231379)) (node (lf 136355885498596) (lf 8707610877302113878028) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1224996691971768328) (lf 1080971124630487086) (lf 8707755023276515573828) (lf 1224996691971768328)) (node (lf 31339638464533) (lf 1080973869248479284) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810525) (lf 11946156082) (lf 1810525) (lf 1810525)) (node (lf 15906611389) (lf 6936714443421567451156) (lf 15906611389) (lf 15906611389))) (node (node (lf 101715631349909) (lf 119859854393420) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362575931) (lf 113254932774976) (lf 4362575931) (lf 4362575931)) (node (lf 7852564549) (lf 1044946177043005514) (lf 7852564549) (lf 7852564549)) (node (lf 3522835) (lf 6936741473815424745508) (lf 3522835) (lf 3522835)))) (node (node (node (lf 1335435) (lf 3195219) (lf 127554489745446) (lf 1335435)) (node (lf 303139) (lf 927825091356950552) (lf 303139) (lf 303139)) (node (lf 120410416439435) (lf 12818907144) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194319) (lf 8707709954294892953608) (lf 16175194319) (lf 16175194319))) (node (node (lf 7379382255801213173892) (lf 107212047810576) (lf 7305793459875714990136) (lf 7379382255801213173892)) (node (lf 7315169293) (lf 927837185984954414) (lf 7315169293) (lf 7315169293)) (node (lf 1089988771729391762) (lf 860290893927120932) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577650871) (lf 97865930522636) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570453523) (lf 131952334995508) (lf 9003056050843736145988) (lf 5570453523)) (node (lf 101717107957911) (lf 1008926169741606964) (lf 101717107957911) (lf 101717107957911)) (node (lf 778331) (lf 990893079467360312) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 6936777493816350752788) (lf 2105583) (lf 2105583))) (node (node (lf 14698111123) (lf 981902379597906006) (lf 14698111123) (lf 14698111123)) (node (lf 1597507) (lf 136347495596096) (lf 1597507) (lf 1597507)) (node (lf 7047274535) (lf 14967079004) (lf 7047274535) (lf 7047274535)) (node (lf 3260709) (lf 8117369123332002562084) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9463472261) (lf 3277149) (lf 9002857878166480322602) (lf 9463472261)) (node (lf 56628540137479) (lf 900803493190172696) (lf 56628540137479) (lf 56628540137479)) (node (lf 59929625468941) (lf 882810539720867852) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194345) (lf 6051198665889813790732) (lf 16175194345) (lf 16175194345))) (node (node (lf 1155085) (lf 1080971122617221136) (lf 120958627840056) (lf 1155085)) (node (lf 8781505959233624260750) (lf 1008901980485746734) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12544308438262509764628) (lf 1098983323445657636) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9445854497302812360888) (lf 8560136003903971360780) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 46732801155093) (lf 1008913531397734458) (lf 127557442535506) (lf 46732801155093)) (node (lf 35737953558553) (lf 1116992771199598646) (lf 35737953558553) (lf 35737953558553)) (node (lf 843877) (lf 1062952873400983612) (lf 843877) (lf 843877)) (node (lf 8658034785) (lf 8560136008302017871892) (lf 8658034785) (lf 8658034785))) (node (node (lf 12684796045) (lf 8043465042451602014224) (lf 12684796045) (lf 12684796045)) (node (lf 125907571875973) (lf 1008916274136907848) (lf 125907571875973) (lf 125907571875973)) (node (lf 66528037642313) (lf 1099008064269221996) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195187) (lf 8707709969688055742500) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10134560903) (lf 3211625) (lf 101167015591986) (lf 10134560903)) (node (lf 15637880999) (lf 1008889885857775640) (lf 15637880999) (lf 15637880999)) (node (lf 16174932169) (lf 1004392886789505044) (lf 16174932169) (lf 16174932169)) (node (lf 16443662547) (lf 6789140486433576091660) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956871) (lf 1116982327987077144) (lf 111063291478076) (lf 9731956871)) (node (lf 1089971177395601554) (lf 1008908577555300404) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 67626206978123) (lf 990896932791222314) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846119099) (lf 8707773006888699510796) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282175639) (lf 123158389325888) (lf 12282175639) (lf 12282175639)) (node (lf 94905178124558541550665754) (lf 1008908577555349562) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892547) (lf 1044942872669577284) (lf 1892547) (lf 1892547)) (node (lf 3285391) (lf 9002956945263654748180) (lf 3285391) (lf 3285391))) (node (node (lf 188431) (lf 9150404794865009737744) (lf 188431) (lf 188431)) (node (lf 118210990497927) (lf 1008926169741606988) (lf 118210990497927) (lf 118210990497927)) (node (lf 9150666052579048063176) (lf 81372987424776) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3375425) (lf 8560199067492894195748) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155655) (lf 3244363) (lf 101166210285606) (lf 155655)) (node (lf 2214797329) (lf 8855419019271705673744) (lf 2214797329) (lf 2214797329)) (node (lf 1663051) (lf 666607518017028104) (lf 1663051) (lf 1663051)) (node (lf 13429734148749317144652) (lf 97865662087176) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9731907719) (lf 3539321) (lf 134152364916786) (lf 9731907719)) (node (lf 1053944579064422562) (lf 95663149187118) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 63227623530515) (lf 1044916484390510612) (lf 63227623530515) (lf 63227623530515)) (node (lf 7986896983) (lf 7231889365801174908940) (lf 7986896983) (lf 7986896983))) (node (node (lf 9731940489) (lf 107214866432052) (lf 9002920942854914785348) (lf 9731940489)) (node (lf 64325524299813) (lf 119852807847988) (lf 64325524299813) (lf 64325524299813)) (node (lf 53332555767885) (lf 1098983324385181746) (lf 53332555767885) (lf 53332555767885)) (node (lf 1153058959399813308) (lf 7748371182666264117268) (lf 1153058959399813308) (lf 1153058959399813308))) (node (node (lf 828750302635278484) (lf 123158389325900) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 532543) (lf 123151745384512) (lf 532543) (lf 532543)) (node (lf 16443580645) (lf 1099000918181838922) (lf 16443580645) (lf 16443580645)) (node (lf 3326229) (lf 7748398213060121411620) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 97867943788586) (lf 7158066364012550996100)) (node (lf 1351843) (lf 1008889885857579032) (lf 1351843) (lf 1351843)) (node (lf 1053955576127045770) (lf 1044940126038065160) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911023) (lf 8117450172732132589576) (lf 16040911023) (lf 16040911023))) (node (node (lf 5033385995) (lf 107212047908880) (lf 8117450199120411656248) (lf 5033385995)) (node (lf 1351139264657915916) (lf 1116988373153087534) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 64327672045651) (lf 1004410480049553444) (lf 64327672045651) (lf 64327672045651)) (node (lf 13872528070710259515496) (lf 9002812825677532119052) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12013707411) (lf 107214598144054) (lf 127556637229126) (lf 12013707411)) (node (lf 135801968418983) (lf 1117015860944044084) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827035) (lf 1099000916973879352) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 8560090972305744085012) (lf 2056431) (lf 2056431))) (node (node (lf 10403094669) (lf 1080983770423492698) (lf 10403094669) (lf 10403094669)) (node (lf 680003) (lf 1080983764853276736) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 15839256684) (lf 16577798375) (lf 16577798375)) (node (lf 3211559) (lf 6936804524210208047140) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3408225) (lf 8707746001783609655338) (lf 10000375941)) (node (lf 11745419399) (lf 963853888912883736) (lf 11745419399) (lf 11745419399)) (node (lf 1695823) (lf 1004413776973873164) (lf 1695823) (lf 1695823)) (node (lf 17248952557) (lf 6936642381429482881036) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731940491) (lf 89620398735384) (lf 8707854095871248138296) (lf 9731940491)) (node (lf 1974417) (lf 100059853537332) (lf 1974417) (lf 1974417)) (node (lf 103367511432038389123694614) (lf 14966636582) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153058410180968632) (lf 7453367388276404027404) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10182981059645284720644) (lf 5100797987) (lf 127558113624156) (lf 10182981059645284720644)) (node (lf 66524816023605) (lf 1008906378532192310) (lf 66524816023605) (lf 66524816023605)) (node (lf 942187) (lf 891820491177246788) (lf 942187) (lf 942187)) (node (lf 8657838145) (lf 7748515297854340235284) (lf 8657838145) (lf 8657838145))) (node (node (lf 846764701211852940) (lf 783705504295010320) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1026930679425286276) (lf 9150593976835685220424) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282196226605860028488) (lf 6272523563778688778248) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3359031) (lf 7748515306650433257508) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355835527) (lf 3285391) (lf 7231970451485188653106) (lf 13355835527)) (node (lf 1908901) (lf 1080947480969510936) (lf 1908901) (lf 1908901)) (node (lf 16174932113) (lf 860288693830090772) (lf 16174932113) (lf 16174932113)) (node (lf 16846315731) (lf 7453223273088327909388) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706443) (lf 95668450885678) (lf 115461338054716) (lf 13892706443)) (node (lf 31339638579237) (lf 113254932676660) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510733439179) (lf 1062972119015325738) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846266589) (lf 9002956940865608237068) (lf 16846266589) (lf 16846266589))) (node (node (lf 12282159239) (lf 927851487487967304) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393267) (lf 900822185693216826) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925283) (lf 1098986074036666436) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 134150351650836) (lf 3350935) (lf 3350935))) (node (node (lf 1319067) (lf 900799095143661584) (lf 1319067) (lf 1319067)) (node (lf 8486430125394151096454) (lf 1008919572671791182) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8255266891) (lf 6567779555349635563528) (lf 8255266891) (lf 8255266891)) (node (lf 3506497) (lf 9002956954059747770404) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 8707709970787567370278) (lf 1204357)) (node (lf 6509830161) (lf 7600842268271616311320) (lf 6509830161) (lf 6509830161)) (node (lf 50033081278475) (lf 860288693024784392) (lf 50033081278475) (lf 50033081278475)) (node (lf 1957999) (lf 7305739390291907379208) (lf 1957999) (lf 1957999))) (node (node (lf 9731907717) (lf 3359103) (lf 7231970454783723536440) (lf 9731907717)) (node (lf 4093992997) (lf 819750793988456494) (lf 4093992997) (lf 4093992997)) (node (lf 102158438020456222141603906) (lf 1098983322371915796) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130803) (lf 93467883945996) (lf 16712130803) (lf 16712130803))) (node (node (lf 10805715081) (lf 10939367476) (lf 120959433146436) (lf 10805715081)) (node (lf 93091568025198314593337364) (lf 1008919572671742004) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1567303803656110156) (lf 882806688410271800) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 1056863) (lf 8707601874500905631764) (lf 1056863) (lf 1056863))) (node (node (lf 1269787) (lf 1008919577168183374) (lf 1269787) (lf 1269787)) (node (lf 1564859) (lf 963883575726948416) (lf 1564859) (lf 1564859)) (node (lf 15906676933) (lf 1004423677276291154) (lf 15906676933) (lf 15906676933)) (node (lf 3359007) (lf 8707628904894762926116) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483101701) (lf 3424599) (lf 7231952432688632627242) (lf 2483101701)) (node (lf 1351717) (lf 7379517368183718068248) (lf 1351717) (lf 1351717)) (node (lf 59928551710789) (lf 1099000913752653832) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856946281) (lf 111059801817096) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 11476770955) (lf 927848735286345744) (lf 108863999754296) (lf 11476770955)) (node (lf 11142328850567594852366) (lf 95663149383726) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135158293) (lf 1004418176631062564) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775554793) (lf 101164465455116) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12013756563) (lf 102265520652346) (lf 115462277578826) (lf 12013756563)) (node (lf 9076653869361651925158) (lf 900819985864589366) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585337444088922204) (lf 1004413780195098684) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2023647) (lf 7231952420594004721684) (lf 2023647) (lf 2023647))) (node (node (lf 14832328845) (lf 1117024662070427760) (lf 14832328845) (lf 14832328845)) (node (lf 1728707) (lf 1117024657037197376) (lf 1728707) (lf 1728707)) (node (lf 16040911015) (lf 16375513183) (lf 16040911015) (lf 16040911015)) (node (lf 3391789) (lf 8707691955289546227748) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 8707773023381373927466) (lf 13221666949)) (node (lf 127005875364007) (lf 1116976278525181976) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893198023) (lf 9396019212) (lf 13893198023) (lf 13893198023)) (node (lf 2105585) (lf 81373255860236) (lf 2105585) (lf 2105585))) (node (node (lf 1140973579) (lf 927848735823216664) (lf 7453367414664683094076) (lf 1140973579)) (node (lf 63225878470707) (lf 963870381587218484) (lf 63225878470707) (lf 63225878470707)) (node (lf 135804116066455) (lf 882810541734133802) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056435) (lf 8560172032700990390284) (lf 2056435) (lf 2056435))) (node (node (lf 1237015) (lf 113260637044800) (lf 134156257230956) (lf 1237015)) (node (lf 16711622839) (lf 1116992771199762486) (lf 16711622839) (lf 16711622839)) (node (lf 106994141370981130044981282) (lf 1004413780731969604) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249018097) (lf 8707745989688981749780) (lf 17249018097) (lf 17249018097))) (node (node (lf 990895282450497676) (lf 79169132593168) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 98531217821735768226848834) (lf 1008919572671742028) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136905372803301) (lf 7453115184498247565320) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522871) (lf 8707745998485074772004) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 8560136024794692288562) (lf 7305658333200028598407)) (node (lf 1908921) (lf 8855401009271242670104) (lf 1908921) (lf 1908921)) (node (lf 16175079569) (lf 882810540257738772) (lf 16175079569) (lf 16175079569)) (node (lf 66528305913909) (lf 8560027917512914272268) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7600842263877932630150) (lf 95668450983982) (lf 129754989428796) (lf 7600842263877932630150)) (node (lf 33538661834773) (lf 123151745286196) (lf 33538661834773) (lf 33538661834773)) (node (lf 138003407855819) (lf 860290894866645042) (lf 138003407855819) (lf 138003407855819)) (node (lf 17248985309) (lf 134149814779916) (lf 17248985309) (lf 17248985309))) (node (node (lf 1253401) (lf 981894683016511560) (lf 1253401) (lf 1253401)) (node (lf 138001260109995) (lf 1080966172667183162) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876069) (lf 14966898758) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 9003056024455457079316) (lf 3293449) (lf 3293449))) (node (node (lf 1826977) (lf 981863889644290064) (lf 1826977) (lf 1826977)) (node (lf 57729259987013) (lf 8265123242996786741326) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726091) (lf 90169080578056) (lf 15906726091) (lf 15906726091)) (node (lf 3195205) (lf 134151425392676) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 8707745999584586399782) (lf 1204359)) (node (lf 1843361) (lf 837753097467363352) (lf 1843361) (lf 1843361)) (node (lf 99740291179273090748661770) (lf 1004410478170505224) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584210991) (lf 7231970428395444469768) (lf 7584210991) (lf 7584210991))) (node (node (lf 10268844169) (lf 109964249595939) (lf 8117414170323392626744) (lf 10268844169)) (node (lf 7315365931) (lf 837765192497971246) (lf 7315365931) (lf 7315365931)) (node (lf 102158438020456222074355730) (lf 860285396368900132) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880279) (lf 9002776796880513089548) (lf 16577880279) (lf 16577880279))) (node (node (lf 1543675923) (lf 117660831105076) (lf 8560280149878373056580) (lf 1543675923)) (node (lf 93694038668630720082395158) (lf 131948912214068) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1810651) (lf 12819300408) (lf 1810651) (lf 1810651)) (node (lf 909407) (lf 93468420816916) (lf 909407) (lf 909407))) (node (node (lf 1269899) (lf 119859854393428) (lf 1269899) (lf 1269899)) (node (lf 11806492703664705601592) (lf 117653516222528) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15369543845) (lf 1098993770618060882) (lf 15369543845) (lf 15369543845)) (node (lf 3490079) (lf 7231925407792333471780) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630618117) (lf 3490139) (lf 103365502009386) (lf 4630618117)) (node (lf 15369281669) (lf 8855256894083166552088) (lf 15369281669) (lf 15369281669)) (node (lf 59928551710733) (lf 1004392886252634124) (lf 59928551710733) (lf 59928551710733)) (node (lf 1657395039200723048) (lf 127552476479496) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11476885643) (lf 981874338628845584) (lf 8707773031077955321912) (lf 11476885643)) (node (lf 16040452267) (lf 8043708253324154880046) (lf 16040452267) (lf 16040452267)) (node (lf 64327135043605) (lf 990896932388569124) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303956283577) (lf 7231970430594467725324) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 29138736029715) (lf 107214866579514) (lf 134153975529546) (lf 29138736029715)) (node (lf 1515577) (lf 963870381587300406) (lf 1515577) (lf 1515577)) (node (lf 1585337444088922144) (lf 12617244732) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1827007) (lf 8707691946493453205524) (lf 1827007) (lf 1827007))) (node (node (lf 14832378005) (lf 684626312492679184) (lf 14832378005) (lf 14832378005)) (node (lf 97926090784102505085681668) (lf 1008916274136842312) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870068535266164902) (lf 1099000919389798492) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408175) (lf 7453331372673524531236) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2617319431) (lf 3260771) (lf 8707854088174666743850) (lf 2617319431)) (node (lf 1515687) (lf 8855337958876459368472) (lf 1515687) (lf 1515687)) (node (lf 13893165199) (lf 1062926485121916940) (lf 13893165199) (lf 13893165199)) (node (lf 7718199347) (lf 9002677717688710758412) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301723147) (lf 1008895936929988632) (lf 8707746011679214305340) (lf 5301723147)) (node (lf 102816619585683) (lf 1116992771199516724) (lf 102816619585683) (lf 102816619585683)) (node (lf 1108007568553853078) (lf 1004418177033715754) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846315739) (lf 8560181039900245147660) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838675991) (lf 117660831105088) (lf 5838675991) (lf 5838675991)) (node (lf 1531963) (lf 102259682181178) (lf 1531963) (lf 1531963)) (node (lf 1876163) (lf 13154115652) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 8117477200926966628372) (lf 3187075) (lf 3187075))) (node (node (lf 270351) (lf 1008885487811067920) (lf 270351) (lf 270351)) (node (lf 98531217821735768159698950) (lf 131948912214092) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803273) (lf 6051198663690790535176) (lf 136905372803273) (lf 136905372803273)) (node (lf 3473723) (lf 8707755005684329529380) (lf 3473723) (lf 3473723)))) (node (node (node (lf 40133315338245) (lf 3178869) (lf 9002893911361545863218) (lf 40133315338245)) (node (lf 1400875) (lf 8855446045267516456984) (lf 1400875) (lf 1400875)) (node (lf 131956429406352) (lf 945860935041040404) (lf 131956429406352) (lf 131956429406352)) (node (lf 13724904574675183108148) (lf 6936723446222775697420) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10035172900632860393480) (lf 107214061338670) (lf 8707908141265799938108) (lf 10035172900632860393480)) (node (lf 64324987412501) (lf 927851479636181044) (lf 64324987412501) (lf 64324987412501)) (node (lf 8191345281055680184474) (lf 1004413779524010034) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 17248788669) (lf 9003074034455920082956) (lf 17248788669) (lf 17248788669))) (node (node (lf 84122774184073) (lf 113262784528460) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227824150620029082) (lf 109956800512064) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047258149) (lf 13557555274) (lf 7047258149) (lf 7047258149)) (node (lf 3408145) (lf 91270471270436) (lf 3408145) (lf 3408145))) (node (node (lf 1826971) (lf 9150485859658302554128) (lf 1826971) (lf 1826971)) (node (lf 13490512069) (lf 1008926169741606996) (lf 13490512069) (lf 13490512069)) (node (lf 16846250187) (lf 91268592222216) (lf 16846250187) (lf 16846250187)) (node (lf 3342661) (lf 8707908128071660404772) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 93469628776486) (lf 155653)) (node (lf 1826959) (lf 8265069165716397735952) (lf 1826959) (lf 1826959)) (node (lf 128106595131529) (lf 9150593986731289870426) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722712141) (lf 8560054936911655288840) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9740205143286557491204) (lf 3424633) (lf 115460666966066) (lf 9740205143286557491204)) (node (lf 129204361715851) (lf 900815587817979950) (lf 129204361715851) (lf 129204361715851)) (node (lf 63227757764691) (lf 990896931314827284) (lf 63227757764691) (lf 63227757764691)) (node (lf 2023543) (lf 6567806579146423091212) (lf 2023543) (lf 2023543))) (node (node (lf 9731956877) (lf 1116999921649516590) (lf 111063828348996) (lf 9731956877)) (node (lf 64325255864357) (lf 1117002666804314164) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332555817045) (lf 14966734898) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153058959936815324) (lf 7231862348601457147924) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 101715094446217) (lf 123151745384483) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094124085) (lf 5637767232) (lf 4094124085) (lf 4094124085)) (node (lf 7852564517) (lf 1062960575552520266) (lf 7852564517) (lf 7852564517)) (node (lf 3178773) (lf 7231889378995314442276) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597579) (lf 3227987) (lf 129753513033766) (lf 1597579)) (node (lf 319523) (lf 83568521281560) (lf 319523) (lf 319523)) (node (lf 129206509461643) (lf 9127583752) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943823) (lf 9002857859474782650376) (lf 16040943823) (lf 16040943823))) (node (node (lf 1138699) (lf 837759150552727568) (lf 7453367412465659838520) (lf 1138699)) (node (lf 7315365901) (lf 95663149285422) (lf 7315365901) (lf 7315365901)) (node (lf 1089990970752647314) (lf 1004406082002976804) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9150697582724241866934) (lf 8117369110137863028748) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 82814444134824463330082835) (lf 131954482479156) (lf 9003074065242245660740) (lf 82814444134824463330082835)) (node (lf 135802102669491) (lf 1080983764853276724) (lf 135802102669491) (lf 135802102669491)) (node (lf 778327) (lf 1044940129259290680) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 7231925398996240449556) (lf 2105567) (lf 2105567))) (node (node (lf 12550627467) (lf 1080981571400237142) (lf 12550627467) (lf 12550627467)) (node (lf 565315) (lf 1008923970718318656) (lf 565315) (lf 565315)) (node (lf 7986798631) (lf 15570821224) (lf 7986798631) (lf 7986798631)) (node (lf 3309861) (lf 8560090981101837107236) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3293533) (lf 7305793452179133595690) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 83567984508952) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12249124496039062568972) (lf 882782499154460684) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1974511) (lf 6124985642184786214924) (lf 1974511) (lf 1974511))) (node (node (lf 1140957195) (lf 1116999919636250640) (lf 127555697705016) (lf 1140957195)) (node (lf 1433745) (lf 1080959575597416494) (lf 1433745) (lf 1433745)) (node (lf 1761367) (lf 1099000915631702052) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 8707709956493916209164) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10182836929063844724740) (lf 1080971125435793466) (lf 129756465823826) (lf 10182836929063844724740)) (node (lf 66524816023607) (lf 9150485880549023481910) (lf 66524816023607) (lf 66524816023607)) (node (lf 942181) (lf 1062972120223285308) (lf 942181) (lf 942181)) (node (lf 8658034753) (lf 8707709960891962720276) (lf 8658034753) (lf 8658034753))) (node (node (lf 14832279693) (lf 8264825971336519286800) (lf 14832279693) (lf 14832279693)) (node (lf 125357748953282) (lf 1080973869248577608) (lf 125357748953282) (lf 125357748953282)) (node (lf 13282160193960349040712) (lf 1099008066416705644) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3309875) (lf 9002857874867945439268) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208302727) (lf 3309929) (lf 8560118010396182773810) (lf 11208302727)) (node (lf 15637733513) (lf 1116976278525280280) (lf 15637733513) (lf 15637733513)) (node (lf 13893181585) (lf 860280997248581652) (lf 13893181585) (lf 13893181585)) (node (lf 16443662515) (lf 6936714439023520940044) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745239183) (lf 95668450787374) (lf 8117477222917199183932) (lf 11745239183)) (node (lf 1089973376418857106) (lf 1116994970222805044) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51133398212635) (lf 1044940128319766570) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846332141) (lf 9002920912068589207564) (lf 16846332141) (lf 16846332141))) (node (node (lf 14429659287) (lf 131954482479168) (lf 14429659287) (lf 14429659287)) (node (lf 94905178124558541550600218) (lf 1080966172667019322) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892515) (lf 1062957277017636932) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 120956211920916) (lf 3293443) (lf 3293443))) (node (node (lf 516119) (lf 837748699823554576) (lf 516119) (lf 516119)) (node (lf 127008023109831) (lf 1117012562409111628) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925227) (lf 8707529810309797806088) (lf 1925227) (lf 1925227)) (node (lf 3408193) (lf 8707773020082839044132) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260747) (lf 8707691956389057855526) (lf 77978150488493595035746308)) (node (lf 4362346521) (lf 783709901536215064) (lf 4362346521) (lf 4362346521)) (node (lf 50033081294923) (lf 860277697908342792) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177963) (lf 9002812823478508863496) (lf 16175177963) (lf 16175177963))) (node (node (lf 10268778631) (lf 3187075) (lf 9003001997752602951730) (lf 10268778631)) (node (lf 1053937981793255562) (lf 981880382318608430) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 50033618214931) (lf 1062954525352886292) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986798679) (lf 7305676342096147333132) (lf 7986798679) (lf 7986798679))) (node (node (lf 9731940489) (lf 10939269172) (lf 115461874925636) (lf 9731940489)) (node (lf 64325524299797) (lf 123151745384500) (lf 64325524299797) (lf 64325524299797)) (node (lf 12839366271999406669900) (lf 1099000916571226162) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 1126034063100707004) (lf 90169885884436) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 828746454143238280) (lf 131954482479180) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516155) (lf 131948912148544) (lf 516155) (lf 516155)) (node (lf 15638241477) (lf 14094426194) (lf 15638241477) (lf 15638241477)) (node (lf 3424537) (lf 93469494558756) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1089541) (lf 3490133) (lf 8117369126630537445418) (lf 1089541)) (node (lf 1368227) (lf 1080947480969248792) (lf 1368227) (lf 1368227)) (node (lf 1053962173196812426) (lf 1044909887320743944) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040714415) (lf 8707745983091911983112) (lf 16040714415) (lf 16040714415))) (node (node (lf 5033517067) (lf 900827137522073616) (lf 8560172056890246201400) (lf 5033517067)) (node (lf 1351139265865924620) (lf 900815588086579246) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 51132995624981) (lf 909832139095752740) (lf 51132995624981) (lf 51132995624981)) (node (lf 113643749955258445950943288) (lf 6936804511016068513804) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161191059) (lf 981891933365026870) (lf 129755660517446) (lf 14161191059)) (node (lf 135801968418967) (lf 1117024657037197364) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827031) (lf 882808887433527356) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 8707664924895688933396) (lf 2056415) (lf 2056415))) (node (node (lf 12684845205) (lf 1117012567442522202) (lf 12684845205) (lf 12684845205)) (node (lf 1614019) (lf 1117012562409111616) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 15838576735) (lf 15638257863) (lf 15638257863)) (node (lf 3309863) (lf 101166076067876) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074117765) (lf 3440993) (lf 9002893906963499352106) (lf 11074117765)) (node (lf 15503581351) (lf 981868287690801176) (lf 15503581351) (lf 15503581351)) (node (lf 12322848423038629232654) (lf 945860934504169484) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1974509) (lf 7231790286609372577804) (lf 1974509) (lf 1974509))) (node (node (lf 9731940485) (lf 900827138058944536) (lf 9003002001051137835064) (lf 9731940485)) (node (lf 16107552912) (lf 900819985864507444) (lf 16107552912) (lf 16107552912)) (node (lf 135804116164807) (lf 860285396771553322) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 7748515293456293724172) (lf 2056315) (lf 2056315))) (node (node (lf 10268876947) (lf 10939367488) (lf 129757136912476) (lf 10268876947)) (node (lf 66524279119897) (lf 1116992771199696950) (lf 66524279119897) (lf 66524279119897)) (node (lf 876579) (lf 891820484734795844) (lf 876579) (lf 876579)) (node (lf 2105593) (lf 107762072190996) (lf 2105593) (lf 2105593))) (node (node (lf 990879889287708812) (lf 8043564121643404345360) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 125357547602052) (lf 9150666034429723279432) (lf 125357547602052) (lf 125357547602052)) (node (lf 136905372803303) (lf 6936606350433440595976) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408183) (lf 107763145932836) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208417415) (lf 3375473) (lf 7453331380370105925682) (lf 11208417415)) (node (lf 12416491657) (lf 1116976278525345816) (lf 12416491657) (lf 12416491657)) (node (lf 16175079625) (lf 1004403881905946644) (lf 16175079625) (lf 16175079625)) (node (lf 16846315699) (lf 7748371178268217606156) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745222791) (lf 107214061174830) (lf 9002956967253887303740) (lf 11745222791)) (node (lf 31339638579221) (lf 5637668916) (lf 31339638579221) (lf 31339638579221)) (node (lf 138003542139091) (lf 1098983323848310826) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846266557) (lf 120955675049996) (lf 16846266557) (lf 16846266557))) (node (node (lf 14429642887) (lf 109956800512035) (lf 14429642887) (lf 14429642887)) (node (lf 103916399583387) (lf 102260219150394) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990851) (lf 1099000917779185732) (lf 1990851) (lf 1990851)) (node (lf 3178761) (lf 8707854076080038838292) (lf 3178761) (lf 3178761))) (node (node (lf 1319063) (lf 79169937997840) (lf 1319063) (lf 1319063)) (node (lf 8486466154191170060422) (lf 1117005965339295822) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7181262891) (lf 6936714436824497684488) (lf 7181262891) (lf 7181262891)) (node (lf 3522881) (lf 120957285662756) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3490125) (lf 9002857875967457067046) (lf 1335429)) (node (lf 6510092321) (lf 783709903683698712) (lf 6510092321) (lf 6510092321)) (node (lf 58829174300683) (lf 828737104602660872) (lf 58829174300683) (lf 58829174300683)) (node (lf 7584211051) (lf 101164197019656) (lf 7584211051) (lf 7584211051))) (node (node (lf 10268778629) (lf 3383707) (lf 7453331383668640809016) (lf 10268778629)) (node (lf 2885984269) (lf 7600878309163263246382) (lf 2885984269) (lf 2885984269)) (node (lf 102157552558725185994768402) (lf 1099000914557960212) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130791) (lf 8117333081340843999244) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187977) (lf 13086851124) (lf 127556503011396) (lf 1187977)) (node (lf 93091568025198314593222676) (lf 1117005965339246644) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1567305453124878412) (lf 1004410481391730744) (lf 1567305453124878412) (lf 1567305453124878412)) (node (lf 1007727) (lf 9002749779680795328532) (lf 1007727) (lf 1007727))) (node (node (lf 3959644179) (lf 1008919579315667022) (lf 3959644179) (lf 3959644179)) (node (lf 1564855) (lf 981897974504865856) (lf 1564855) (lf 1564855)) (node (lf 15906676901) (lf 1044950575089516626) (lf 15906676901) (lf 15906676901)) (node (lf 3408159) (lf 9002776810074652622884) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 101166478721066) (lf 4630585349)) (node (lf 3557072901) (lf 819738700165857304) (lf 3557072901) (lf 3557072901)) (node (lf 42336231399437) (lf 860268902083624972) (lf 42336231399437) (lf 42336231399437)) (node (lf 70926084186217) (lf 8707773004689676255240) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13624254603) (lf 89619862028304) (lf 8560181064089500958776) (lf 13624254603)) (node (lf 11142328850567594819598) (lf 1008901980485681198) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045637) (lf 12819136548) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775554745) (lf 8117396131735627300876) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161240211) (lf 107214866481210) (lf 120959835799626) (lf 14161240211)) (node (lf 9076653869361651925142) (lf 100060658925622) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585320401457348640) (lf 945859282216828988) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2023615) (lf 7748461254658811691028) (lf 2023615) (lf 2023615))) (node (node (lf 14832607387) (lf 684626311687372816) (lf 14832607387) (lf 14832607387)) (node (lf 1613893) (lf 109956800544840) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 16376389748) (lf 16577781959) (lf 16577781959)) (node (lf 3457325) (lf 9002839860469435924516) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221798021) (lf 3539297) (lf 8707809052178392956970) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 900803493458673688) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714443) (lf 14966423564) (lf 16040714443) (lf 16040714443)) (node (lf 1990771) (lf 8117234002149041668108) (lf 1990771) (lf 1990771))) (node (node (lf 1140973575) (lf 107212584943640) (lf 107764756545596) (lf 1140973575)) (node (lf 63225878437907) (lf 981884780365135924) (lf 63225878437907) (lf 63225878437907)) (node (lf 1108007568553951430) (lf 891817740988891178) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056427) (lf 8707745985290935238668) (lf 2056427) (lf 2056427))) (node (node (lf 1677910035) (lf 113262784528448) (lf 1677910035) (lf 1677910035)) (node (lf 136901614297241) (lf 8265123229802647207990) (lf 136901614297241) (lf 136901614297241)) (node (lf 1892581) (lf 945863686705791044) (lf 1892581) (lf 1892581)) (node (lf 17249018081) (lf 9002893894868871446548) (lf 17249018081) (lf 17249018081))) (node (node (lf 990895282853150860) (lf 900799095143563280) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 98530627489893313900199942) (lf 117653516222540) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835899593) (lf 76974940848136) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359035) (lf 9002893903664964468772) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3506545) (lf 9002857882564526833714) (lf 1122313)) (node (lf 1908873) (lf 9150548914451132366872) (lf 1908873) (lf 1908873)) (node (lf 131956429406408) (lf 882786897200971796) (lf 131956429406408) (lf 131956429406408)) (node (lf 13724918087124272316500) (lf 8707601870102859120652) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1187857) (lf 107214061273134) (lf 134153036005436) (lf 1187857)) (node (lf 64325524299827) (lf 131948912050228) (lf 64325524299827) (lf 64325524299827)) (node (lf 120410684874907) (lf 1004406082942500914) (lf 120410684874907) (lf 120410684874907)) (node (lf 17248985277) (lf 8707854071681992327180) (lf 17248985277) (lf 17248985277))) (node (node (lf 31337759285257) (lf 1008916280780783688) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001260109979) (lf 8265123232001670463546) (lf 138001260109979) (lf 138001260109979)) (node (lf 7315726437) (lf 1044943978019749958) (lf 7315726437) (lf 7315726437)) (node (lf 3326217) (lf 6272640672762163413028) (lf 3326217) (lf 3326217))) (node (node (lf 1269911) (lf 1008885487811166224) (lf 1269911) (lf 1269911)) (node (lf 40136939708425) (lf 9150593980134220103758) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726059) (lf 8560027915313891016712) (lf 15906726059) (lf 15906726059)) (node (lf 3227973) (lf 8560280132286187012132) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335431) (lf 3490127) (lf 108862791794726) (lf 1335431)) (node (lf 10805780625) (lf 83567179104280) (lf 10805780625) (lf 10805780625)) (node (lf 99740291233316286277107722) (lf 891817738707189768) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7449731119) (lf 7305757404690416893960) (lf 7449731119) (lf 7449731119))) (node (node (lf 110511187435657) (lf 878285499884830736) (lf 8560136028093227171896) (lf 110511187435657)) (node (lf 7315218445) (lf 7600896323561772761134) (lf 7315218445) (lf 7315218445)) (node (lf 120410953375891) (lf 1004400584444756004) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880247) (lf 6936777489418304241676) (lf 16577880247) (lf 16577880247))) (node (node (lf 1812111379) (lf 119859854393396) (lf 8707854102468317904964) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 136347495596084) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843421) (lf 12348809272) (lf 1843421) (lf 1843421)) (node (lf 115457138689183988937637950) (lf 8707628896098669903892) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1532059) (lf 123158389325908) (lf 1532059) (lf 1532059)) (node (lf 96718788228421268288241696) (lf 119852807913536) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9003074085041038983332) (lf 1099000918718709842) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3522847) (lf 7305712384087305895972) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483200005) (lf 3539291) (lf 8117414162626811232298) (lf 2483200005)) (node (lf 125355399856260) (lf 9150404799263056248856) (lf 125355399856260) (lf 125355399856260)) (node (lf 59929625468997) (lf 860280996711710732) (lf 59929625468997) (lf 59929625468997)) (node (lf 1657395039200706664) (lf 129751499767816) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13624369291) (lf 981891930814890000) (lf 115461069619256) (lf 13624369291)) (node (lf 11745419407) (lf 8265069182209072152622) (lf 11745419407) (lf 11745419407)) (node (lf 12544308438262509879364) (lf 1004423674189283364) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 136905641238713) (lf 7748479264659274694668) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 46730922074131) (lf 927848738104918074) (lf 8707854105766852788298) (lf 46730922074131)) (node (lf 35737953558581) (lf 981884780365217846) (lf 35737953558581) (lf 35737953558581)) (node (lf 17248821469) (lf 14966816828) (lf 17248821469) (lf 17248821469)) (node (lf 9445859000902036996286) (lf 9002839851673342902292) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12684894349) (lf 7379382255796850196496) (lf 12684894349) (lf 12684894349)) (node (lf 97926681079912863791333380) (lf 1080973869248512072) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 1062977068226936936) (lf 1908841) (lf 1908841)) (node (lf 3506479) (lf 103365099356196) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764803079) (lf 3309923) (lf 9003001993354556440618) (lf 4764803079)) (node (lf 1368201) (lf 9150485864056349065240) (lf 1368201) (lf 1368201)) (node (lf 131405532717255) (lf 1062972117002059788) (lf 131405532717255) (lf 131405532717255)) (node (lf 111830139851395719213236274) (lf 6125057699778824273932) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 5301723143) (lf 1008889885857701912) (lf 9002893916859104002108) (lf 5301723143)) (node (lf 133603213631667) (lf 102258876825652) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798001593970114710) (lf 12819185706) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315707) (lf 8707754992490189996044) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838921751) (lf 119857706909760) (lf 5838921751) (lf 5838921751)) (node (lf 33539064487979) (lf 927843783054721082) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876131) (lf 14966882372) (lf 1876131) (lf 1876131)) (node (lf 3195139) (lf 8707773011286746021908) (lf 3195139) (lf 3195139))) (node (node (lf 778273) (lf 1080943082922737680) (lf 778273) (lf 778273)) (node (lf 118211393167559) (lf 136347495596108) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712081641) (lf 6567707497755597504520) (lf 16712081641) (lf 16712081641)) (node (lf 3506491) (lf 9002902910864219226148) (lf 3506491) (lf 3506491)))) (node (node (node (lf 40133852274697) (lf 3277173) (lf 108863597101106) (lf 40133852274697)) (node (lf 3959808043) (lf 9150593950447406153752) (lf 3959808043) (lf 3959808043)) (node (lf 1080987069697294480) (lf 1004418175557320724) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 13724918087123332661300) (lf 7231871351402665394188) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 1224988445433233416) (lf 1008901984982138926) (lf 9003074060844199149628) (lf 1224988445433233416)) (node (lf 33538930286629) (lf 109956800512052) (lf 33538930286629) (lf 33538930286629)) (node (lf 9224371956933029675162) (lf 945860937054306354) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16443613405) (lf 6272631656766815633428) (lf 16443613405) (lf 16443613405))) (node (node (lf 101715094462613) (lf 13086916684) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224227824150619963546) (lf 1008916274136809536) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852630117) (lf 13556768842) (lf 7852630117) (lf 7852630117)) (node (lf 3457297) (lf 8707610890496253411364) (lf 3457297) (lf 3457297))) (node (node (lf 1237135) (lf 79170474967056) (lf 1237135) (lf 1237135)) (node (lf 15638012103) (lf 1080987063388209236) (lf 15638012103) (lf 15638012103)) (node (lf 16846250155) (lf 6936741458422261956616) (lf 16846250155) (lf 16846250155)) (node (lf 3162439) (lf 9003056033251550101540) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 8707628905994274553894) (lf 286725)) (node (lf 8191210140627507527822) (lf 1008885487811330064) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15638012041) (lf 9150666047623862812768) (lf 15638012041) (lf 15638012041)) (node (lf 7584194667) (lf 8707628889501600137224) (lf 7584194667) (lf 7584194667))) (node (node (lf 9740205143287027277828) (lf 3449251) (lf 127555295051826) (lf 9740205143287027277828)) (node (lf 129205167022219) (lf 95662612316206) (lf 129205167022219) (lf 129205167022219)) (node (lf 63228026200147) (lf 990873288258060308) (lf 63228026200147) (lf 63228026200147)) (node (lf 8121147479) (lf 6789167508031340363788) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956873) (lf 107214597963828) (lf 8117477227315245695044) (lf 9731956873)) (node (lf 64325255864341) (lf 5637767220) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332555817037) (lf 1044932977064927282) (lf 53332555817037) (lf 53332555817037)) (node (lf 1153058959936815292) (lf 7305649324896429572116) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 6789122479188201341064) (lf 123156241842252) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362575925) (lf 117653516156992) (lf 4362575925) (lf 4362575925)) (node (lf 6778560549) (lf 1062960569982378058) (lf 6778560549) (lf 6778560549)) (node (lf 3277077) (lf 7305676355290286866468) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335443) (lf 3277139) (lf 134151559610406) (lf 1335443)) (node (lf 352291) (lf 963853888912785432) (lf 352291) (lf 352291)) (node (lf 1053962173398212802) (lf 14966390792) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943791) (lf 7453367386077380771848) (lf 16040943791) (lf 16040943791))) (node (node (lf 2885787659) (lf 878304191582781456) (lf 7748515317645549535288) (lf 2885787659)) (node (lf 1351112876378849292) (lf 1008901980485582894) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 8929206034056095482002) (lf 882810541331480612) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 8560090967907697573900) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 100066497396790) (lf 115462009143366) (lf 10134659219)) (node (lf 135802102669463) (lf 1117012562409111604) (lf 135802102669463) (lf 135802102669463)) (node (lf 778319) (lf 1062972119954849848) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 7305712375291212873748) (lf 2105535) (lf 2105535))) (node (node (lf 14698111115) (lf 1008926174237950042) (lf 14698111115) (lf 14698111115)) (node (lf 581699) (lf 1080981565829988416) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 15570108511) (lf 6912794663) (lf 6912794663)) (node (lf 3326245) (lf 8707664933691781955620) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 7453367404769078444074) (lf 11074084997)) (node (lf 10847144912192639614982) (lf 927825091357048856) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12249124504285601153036) (lf 1004410478438940684) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175177961) (lf 6272559594774731063308) (lf 16175177961) (lf 16175177961))) (node (node (lf 5167521805) (lf 878297595049787416) (lf 129754720993336) (lf 5167521805)) (node (lf 1974447) (lf 9150593962542034059310) (lf 1974447) (lf 1974447)) (node (lf 12618104422856248672278) (lf 12819152934) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1121531563521933496) (lf 9002857861673805905932) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 83418980840614172431630340) (lf 109962102112320) (lf 134154512400466) (lf 83418980840614172431630340)) (node (lf 66524279136281) (lf 100061195894838) (lf 66524279136281) (lf 66524279136281)) (node (lf 876647) (lf 1098983325056270396) (lf 876647) (lf 876647)) (node (lf 8657969249) (lf 9002857866071852417044) (lf 8657969249) (lf 8657969249))) (node (node (lf 14832607381) (lf 8855121781696298680336) (lf 14832607381) (lf 14832607381)) (node (lf 109964384813188) (lf 8265105225299742343240) (lf 109964384813188) (lf 109964384813188)) (node (lf 13282196222757368004680) (lf 5460866824533992112136) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3391797) (lf 7305793448880598712356) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355786375) (lf 3342697) (lf 8707691962986127622194) (lf 13355786375)) (node (lf 1515685) (lf 927825091759816728) (lf 1515685) (lf 1515685)) (node (lf 16175079631) (lf 1004396185324437524) (lf 16175079631) (lf 16175079631)) (node (lf 16577880275) (lf 7231862344203410636812) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892722831) (lf 107214061076526) (lf 8707773033276978577468) (lf 13892722831)) (node (lf 8929061901273685835922) (lf 109955995140148) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357961242) (lf 1062954526829281322) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846332125) (lf 115458116829196) (lf 16846332125) (lf 16846332125))) (node (node (lf 12282159251) (lf 136350381572160) (lf 12282159251) (lf 12282159251)) (node (lf 103916399648939) (lf 1116994970222854202) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990891) (lf 1062957271447494724) (lf 1990891) (lf 1990891)) (node (lf 3318163) (lf 127553281785876) (lf 3318163) (lf 3318163))) (node (node (lf 778255) (lf 8043618164838932889616) (lf 778255) (lf 778255)) (node (lf 8486466157489772093634) (lf 1117015860944044108) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315742795) (lf 9002677715489687502856) (lf 7315742795) (lf 7315742795)) (node (lf 3440961) (lf 115459727441956) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3293515) (lf 7231970444888118886438) (lf 1106053)) (node (lf 6509830169) (lf 783709902341521432) (lf 6509830169) (lf 6509830169)) (node (lf 58829174317131) (lf 860280996443275272) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175177957) (lf 6936804508817045258248) (lf 16175177957) (lf 16175177957))) (node (node (lf 110511187370119) (lf 3219847) (lf 8707908135768241799218) (lf 110511187370119)) (node (lf 1053944578863022218) (lf 1008901980485484590) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 63227757748243) (lf 1062930883168428052) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986798647) (lf 7453250294686092181516) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805715085) (lf 13086752820) (lf 8117513256112264724548) (lf 10805715085)) (node (lf 64324987297813) (lf 131948912148532) (lf 64324987297813) (lf 64324987297813)) (node (lf 12839366271999406669900) (lf 1004406083345154104) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 1153055660864929980) (lf 8117306064141126238228) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 828750302635278472) (lf 136352529055820) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 516151) (lf 136347495530560) (lf 516151) (lf 516151)) (node (lf 15638241445) (lf 14093639762) (lf 15638241445) (lf 15638241445)) (node (lf 3490073) (lf 8117333094534983532580) (lf 3490073) (lf 3490073)))) (node (node (node (lf 872488965) (lf 3359063) (lf 9002812842170206535722) (lf 872488965)) (node (lf 1400995) (lf 1116976278525083672) (lf 1400995) (lf 1400995)) (node (lf 8634058124478159274122) (lf 1062954524547579912) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8855513644349823500462) (lf 108860778528776) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9597722763) (lf 89619861962768) (lf 8707746009480191049784) (lf 9597722763)) (node (lf 1433647) (lf 8265042160611307880494) (lf 1433647) (lf 1433647)) (node (lf 64327135158341) (lf 1004413778584485924) (lf 64327135158341) (lf 64327135158341)) (node (lf 13872528070710259515448) (lf 7231952416195958210572) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12013723795) (lf 1008906383028650038) (lf 134153707094086) (lf 12013723795)) (node (lf 135801968320663) (lf 837769590544482358) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827023) (lf 1004410481660166204) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 9002812830075578630164) (lf 2056383) (lf 2056383))) (node (node (lf 14832328853) (lf 1080987068958376032) (lf 14832328853) (lf 14832328853)) (node (lf 1630403) (lf 1080987063388209216) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 15839518828) (lf 15638257831) (lf 15638257831)) (node (lf 3326247) (lf 8117396144929766834212) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221601413) (lf 3473761) (lf 8560181056392919564330) (lf 13221601413)) (node (lf 12282290311) (lf 1008889885857677336) (lf 12282290311) (lf 12282290311)) (node (lf 12322920488879339945998) (lf 1004418175020449804) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 17248952553) (lf 7453151215494289850380) (lf 17248952553) (lf 17248952553))) (node (node (lf 79174300680324) (lf 89620398833688) (lf 8707908139066776682552) (lf 79174300680324)) (node (lf 1466419) (lf 100060658843700) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 860288695306485802) (lf 118211661586583) (lf 118211661586583)) (node (lf 8255332411) (lf 107761535320076) (lf 8255332411) (lf 8255332411))) (node (node (lf 10268876933) (lf 5100822592) (lf 134155183489116) (lf 10268876933)) (node (lf 66524816023577) (lf 8265069186607118663734) (lf 66524816023577) (lf 66524816023577)) (node (lf 942147) (lf 909834889686761540) (lf 942147) (lf 942147)) (node (lf 2105585) (lf 8117450179329202356244) (lf 2105585) (lf 2105585))) (node (node (lf 990895282853200020) (lf 8264925050528321617936) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1630279) (lf 113255335444556) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 7231754255613330292744) (lf 136904835915977) (lf 136904835915977)) (node (lf 3424567) (lf 8117450188125295378468) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355901063) (lf 3441009) (lf 103366038880306) (lf 13355901063)) (node (lf 15637880997) (lf 8043744270026546003992) (lf 15637880997) (lf 15637880997)) (node (lf 15101141137) (lf 860290892853379092) (lf 15101141137) (lf 15101141137)) (node (lf 16309182643) (lf 90169349013516) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892706439) (lf 900815593925050414) (lf 120958896275516) (lf 13892706439)) (node (lf 64325255864371) (lf 117653516058676) (lf 64325255864371) (lf 64325255864371)) (node (lf 138003542139083) (lf 860288695843356722) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846135485) (lf 127552744914956) (lf 16846135485) (lf 16846135485))) (node (node (lf 14429905047) (lf 109964249694280) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393259) (lf 1008908577555447866) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990819) (lf 13289119814) (lf 1990819) (lf 1990819)) (node (lf 3211529) (lf 9003001981259928535060) (lf 3211529) (lf 3211529))) (node (node (lf 1319055) (lf 927820693310537744) (lf 1319055) (lf 1319055)) (node (lf 8486466157489704943750) (lf 8043744299713359953998) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040960235) (lf 7231862342004387381256) (lf 16040960235) (lf 16040960235)) (node (lf 3547567) (lf 127554355527716) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3359055) (lf 7305793449980110340134) (lf 1597573)) (node (lf 1319065) (lf 9150368770466037219352) (lf 1319065) (lf 1319065)) (node (lf 99740291233317385855918146) (lf 1004403881100640264) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584211047) (lf 8560117987306438590472) (lf 7584211047) (lf 7584211047))) (node (node (lf 110511187370117) (lf 3408255) (lf 7748479288848530505784) (lf 110511187370117)) (node (lf 7315218469) (lf 8264961095818015064110) (lf 7315218469) (lf 7315218469)) (node (lf 102158438002440724053245970) (lf 860280998322323492) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130775) (lf 8560054939110678544396) (lf 16712130775) (lf 16712130775))) (node (node (lf 1319057) (lf 113262784528436) (lf 129755526299716) (lf 1319057)) (node (lf 1499191) (lf 119852807913524) (lf 1499191) (lf 1499191)) (node (lf 15101305051) (lf 945860937456959544) (lf 15101305051) (lf 15101305051)) (node (lf 974959) (lf 7231871355800711905300) (lf 974959) (lf 974959))) (node (node (lf 6107389979) (lf 1080977173353726030) (lf 6107389979) (lf 6107389979)) (node (lf 1564847) (lf 1008919572671742016) (lf 1564847) (lf 1564847)) (node (lf 16443547845) (lf 1062964968028889170) (lf 16443547845) (lf 16443547845)) (node (lf 3440927) (lf 6789203550022498926628) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 8707691958588081111082) (lf 1409392645)) (node (lf 6778429477) (lf 819738700702728216) (lf 6778429477) (lf 6778429477)) (node (lf 59929625469003) (lf 1004384090159480844) (lf 59929625469003) (lf 59929625469003)) (node (lf 1657386792662171752) (lf 115457848393736) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 11476787339) (lf 107212048072720) (lf 111063023042616) (lf 11476787339)) (node (lf 11745452199) (lf 927837186387722286) (lf 11745452199) (lf 11745452199)) (node (lf 51132995510293) (lf 11006631972) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905775456441) (lf 8560117989505461846028) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161436819) (lf 900827140340645946) (lf 127556905664586) (lf 14161436819)) (node (lf 9076653869361651826838) (lf 927841584031465526) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12987084341976450695200) (lf 1004418178241675324) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958111) (lf 101165002326036) (lf 1958111) (lf 1958111))) (node (node (lf 10805747853) (lf 6715299469142098378768) (lf 10805747853) (lf 10805747853)) (node (lf 46734412161093) (lf 963880277192048712) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 1062970465587028060) (lf 16577781927) (lf 16577781927)) (node (lf 3522861) (lf 7231970443788607258660) (lf 3522861) (lf 3522861)))) (node (node (node (lf 7231862348606289805445) (lf 3162467) (lf 120957688315946) (lf 7231862348606289805445)) (node (lf 1368229) (lf 7896107267041817853976) (lf 1368229) (lf 1368229)) (node (lf 13893197967) (lf 990868890211549196) (lf 13893197967) (lf 13893197967)) (node (lf 7852679251) (lf 8559955859918876213260) (lf 7852679251) (lf 7852679251))) (node (node (lf 3154255887) (lf 963853888912646168) (lf 8117450201319434911804) (lf 3154255887)) (node (lf 92487031301390908245950482) (lf 1008906378532012084) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 999917328870719638) (lf 909832139498405930) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056411) (lf 9002893890470824935436) (lf 2056411) (lf 2056411))) (node (node (lf 1677910023) (lf 10939433024) (lf 1677910023) (lf 1677910023)) (node (lf 16711622809) (lf 9150593966940080570422) (lf 16711622809) (lf 16711622809)) (node (lf 1925349) (lf 1004418178778546244) (lf 1925349) (lf 1925349)) (node (lf 17248952545) (lf 9002902902068126203924) (lf 17248952545) (lf 17248952545))) (node (node (lf 270363) (lf 79169937899536) (lf 270363) (lf 270363)) (node (lf 98531217785703672605851654) (lf 119852807913548) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016101) (lf 8559919828922833928200) (lf 16712016101) (lf 16712016101)) (node (lf 3391803) (lf 108862657576996) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13745036271623) (lf 3539313) (lf 107764085456946) (lf 13745036271623)) (node (lf 15637880969) (lf 8265123213309972791320) (lf 15637880969) (lf 15637880969)) (node (lf 123159128375440) (lf 1004410478975811604) (lf 123159128375440) (lf 123159128375440)) (node (lf 13724918087124272185396) (lf 9002749775282748817420) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 9346855575561) (lf 927848737299611694) (lf 8707854098070271393852) (lf 9346855575561)) (node (lf 29140480991253) (lf 136347495432244) (lf 29140480991253) (lf 29140480991253)) (node (lf 138003407855771) (lf 882810542271004722) (lf 138003407855771) (lf 138003407855771)) (node (lf 17248919773) (lf 9003001976861882023948) (lf 17248919773) (lf 17248919773))) (node (node (lf 10330428900450345598996) (lf 1080973872671359048) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 7010609527555859234970) (lf 9150593969139103825978) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852597349) (lf 1062958370959122502) (lf 7852597349) (lf 7852597349)) (node (lf 3326221) (lf 6936723459416915230756) (lf 3326221) (lf 3326221))) (node (node (lf 1269903) (lf 1116971880478670864) (lf 1269903) (lf 1269903)) (node (lf 57729259986953) (lf 981902372551442516) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943819) (lf 8707601867903835865096) (lf 16040943819) (lf 16040943819)) (node (lf 3260741) (lf 8707854084876131860516) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597575) (lf 3539279) (lf 8707773021182350671910) (lf 1597575)) (node (lf 15100813465) (lf 900803493190074392) (lf 15100813465) (lf 15100813465)) (node (lf 99740291233317385788735498) (lf 909832137216704520) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194347) (lf 103363220307976) (lf 16175194347) (lf 16175194347))) (node (node (lf 13490069641) (lf 783715955024183312) (lf 8707709980683172020280) (lf 13490069641)) (node (lf 4093943821) (lf 900815587818078254) (lf 4093943821) (lf 4093943821)) (node (lf 1089990970954113218) (lf 860288694903832612) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577781975) (lf 7231925394598193938444) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422724115) (lf 123156241842228) (lf 9003002007648207601732) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 1008923970718318644) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826911) (lf 14966784056) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 9002776801278559600660) (lf 2105595) (lf 2105595))) (node (node (lf 1794203) (lf 131954482479188) (lf 1794203) (lf 1794203)) (node (lf 11806492703664705601568) (lf 123151745450048) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892455) (lf 14765514844) (lf 1892455) (lf 1892455)) (node (lf 3178789) (lf 7453286336677250744356) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630683653) (lf 3178845) (lf 8560136020396645777450) (lf 4630683653)) (node (lf 1368103) (lf 837753097870065688) (lf 1368103) (lf 1368103)) (node (lf 51132458639373) (lf 1004396184787566604) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194349) (lf 134149546344456) (lf 16175194349) (lf 16175194349))) (node (node (lf 13624500363) (lf 1008895936393117712) (lf 8117513249515194957880) (lf 13624500363)) (node (lf 16040452263) (lf 9150512897748741242926) (lf 16040452263) (lf 16040452263)) (node (lf 12544200348022960848916) (lf 1044940127917113380) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 141303956185273) (lf 103363488743436) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 46732801122323) (lf 107214866645050) (lf 9003074068540780544074) (lf 46732801122323)) (node (lf 31339772813337) (lf 1008906378532094006) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101304993) (lf 990895278490615868) (lf 15101304993) (lf 15101304993)) (node (lf 2105473) (lf 7231970434992514236436) (lf 2105473) (lf 2105473))) (node (node (lf 14832377997) (lf 684626313834856464) (lf 14832377997) (lf 14832377997)) (node (lf 97926681115941660810297348) (lf 1117002666804346952) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642343) (lf 1062977062656868447) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522863) (lf 8117414159328276348964) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4765048839) (lf 3342691) (lf 8707908131370195288106) (lf 4765048839)) (node (lf 1908903) (lf 83568521478168) (lf 1908903) (lf 1908903)) (node (lf 8781650092016033906830) (lf 1098983321835044876) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 6272631652368769122316) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301985295) (lf 1008913529116033048) (lf 108864268189756) (lf 5301985295)) (node (lf 837769598262853778) (lf 900822184887795764) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1794139) (lf 11409285162) (lf 1794139) (lf 1794139)) (node (lf 16846250203) (lf 111060070252556) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268893331) (lf 119859854393408) (lf 10268893331) (lf 10268893331)) (node (lf 67623924949035) (lf 102260219052090) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925351) (lf 990899676537126980) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 115458653700116) (lf 3219847) (lf 3219847))) (node (node (lf 221207) (lf 1116971880478572560) (lf 221207) (lf 221207)) (node (lf 113812943986823) (lf 981902372551442508) (lf 113812943986823) (lf 113812943986823)) (node (lf 16175145161) (lf 6789068426640514777096) (lf 16175145161) (lf 16175145161)) (node (lf 3522875) (lf 111061680865316) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9739988966106397196292) (lf 3309941) (lf 9002902918560800620594) (lf 9739988966106397196292)) (node (lf 58827831894059) (lf 9150666008041444212760) (lf 58827831894059) (lf 58827831894059)) (node (lf 131956429357200) (lf 12819005460) (lf 131956429357200) (lf 131956429357200)) (node (lf 16712114419) (lf 7453232280287582666764) (lf 16712114419) (lf 16712114419))) (node (node (lf 1224996691971784716) (lf 1008913530592428078) (lf 108864805060676) (lf 1224996691971784716)) (node (lf 33538930286613) (lf 981894675969933364) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956933029609626) (lf 1004418177570586674) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16443613373) (lf 6567779561946705330196) (lf 16443613373) (lf 16443613373))) (node (node (lf 101715094462601) (lf 117660831105100) (lf 101715094462601) (lf 101715094462601)) (node (lf 9224227823600260169882) (lf 1080973869248479296) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315693637) (lf 14966931530) (lf 7315693637) (lf 7315693637)) (node (lf 3490065) (lf 6567806592340562624548) (lf 3490065) (lf 3490065))) (node (node (lf 1564823) (lf 981863889644388368) (lf 1564823) (lf 1564823)) (node (lf 13490512009) (lf 1117024657037197396) (lf 13490512009) (lf 13490512009)) (node (lf 15772246187) (lf 7231889363602151653384) (lf 15772246187) (lf 15772246187)) (node (lf 3211591) (lf 9003074047650059616292) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p30613 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x478e219844123b742dc05a8eb2a33b1e943b387f90b323eb42cb90a900820e942b991db1e6e47741de843d088246728f0c42b23bf112c22990b30b4201741eb51dd8b2e42a42c590c50aba156c2aa8d1b1a3e0fc41f983f92166385403383eb008a116c015807b0302044c05151db8f4a1d9c3fc879f0eb6201c2cc8fad0b2e42a402083a50b1643142b9855b0ab2155468d8d1f23b642dc21983c1077a12c41f883f307f242f48598e1500ce0fac1f684cf0896116c20d84170152137c75984a50086043409a80a3042e081a8edc5972152156c2ab91dd23b610b28eec5991f5a165c8548041074a162c86285730ab615541df83f107e60fe48598e1508a6019c1f551db896212dc8ec51d7a3ae12e425991d9a18613ac85e51d790fa19ea8eac2a31f59474e2d191d184ae402a8e7c6a302de0cd28e6c55d0ab247261b382e48a9b153485b9169817e02d481a8eb3053a0a5486385951f5915368e491cd22d21fe43b387a50fe21d6c40383a50ae6155405280250032004468d8d1f07e60fe48598e1507d60fb422580eb083615342f685e7206a431c05d85950b223eb486481150146059411c8207061e060479b51cd9a36347c01d803f006a3acc79b8e15235702c48d55169a2d243248e5c5910b32471a8b4c3a50ae60f0480d84b5095e3cdc86190bd22d2472c8595169804a156401084a5034e128c2aa80191a36347c1f584cf01d645a28e5c3f3239343142c78589238f3eb48e090c6a38b42f427584a4a387201c44687f0a3830a5c151903501663aca1e3c02500220f1a8dcc02500220f2a8d7c2691f5946ae00c8011015e04348bb80a2a34b0e9480d8f3707720ef425a803b233b430c8cac1c51d6545de0c0817b040d406e2c1803f09760f02801c4b3024205227c4c6a302de13627a8c4df09d642f41d586570242126278bc7a31e1321ac3c346b98d661ae439e4e7d809e0f223c7c78f10a62222404c6d709f91ffe1d885ff017e10aa003c007000a3c5a094c0b3024f0adc146407b8252049c103400980f6035c00488090ffe0eb401683cd0066164c7f848098ffe00d40198fcc8fff46ac8ca8035045600b411e82670ae616642ca9125215e1aa480d85a32372171c3d5d19d0f51002606b807b01b203d473e87ab20063d447c48575006600c401680cf016a3c248d28f070b4246bc3fe87ff0eb61d7c43088090b8a18240044f898f56400c7a88033005a033c0e281c3016602d401691a307f645dc7c4519f8a5e18b422f4f899fbe3e24004517790121d7c3ff91af1fad3e267c484371f7e413614d8f8e9f133e2414d8fbaa08f3dd414d8f76a0071eac0198031005a400c82391931e21411e80187ab006600b41d680cf038602cc387858d07991c3e7e0829b1f211c36386871f0e1d40ce1189176a0071eac7a8c035006600c4782802d019e070c05987af9f6e0a6c7c247ab8f5e46ac3d540098012000c8cf47ab9ea21eaa78bc65905ad1eae01a8031005a033c05980b51e92411c78b85750012000c2d191b90f521eac3ad875f10c220242e2860908353d46016918d0b3200d47a8802d019e070c05990dd053641327a8c035005a099c06781c301663d448018257201d3d462ba85a323721ea43ad88610b8e1aa4849829b20651ebe8d58f508ed71dac3d751bf8f5a200e42388029ea300c401a91bf04d63d428dfc035005a033c0e180b304d643648d9c29b209139f68d980d7235639f28dec89510d9462e44688069cfb01ec01a802f1cfa462a8ddc75b0ff946e600380010b4609128dbc7fd233b22344304e7da33a39f28dac593079946ce01780331cdd46c60b282069e2f095c78b501b84ae406a801c29b04ae400a823c5e90bce411a413c763104d46be0048001235b16841eb51ab805a46828d4c75f10c539f612b8e7c8ceb171c2a48674a34f1d7c3ff51a587f6468e1d683c6a343166c8c6519f8bce106a8cec001000e168c12287a90eb6218401a802f005a099c757918d0ae616642e386a91dad466e1d683caa31700bc01a802d231546661d683cca32f223c3d551938b1a464a8cac035232a00b48c651958b1e166c2ca9120a3270eb420083c8a3230eb42cb83cc901f1d9c407518f911a1ea28c6c22b0479462e115823d0b1e166c76951898206461e427877d90e61df28c2c16902da00aa8c1c16b02ce00aa8c0c16102be00aa8bfc6d7033e13f28bec0d702010e7e1c5839e968704ac17140938116024c0154a3d947a2d0c1a6834114612d0e51e8b43067e294a51ec34b067a0d2451e4b61870e45ec1c28b630a0a2d828bdc38516bd45e685484a9217945de095866505c545d60f681f503a145ce8b990ab086a42e28b9c439087e42928b8c21702c6063a8b7c19b033e10b28b6d16d21761104852516d887610d4857516b8e4e1c940d791698376081a2b1c22d003e158c12a516783de07dc0e85163896a12a4860516187e60fe47175069a0d2458c8b04e9d9d3a399417c8ec6a2c7458c7e282eb20e941a6834830105d20bf47d45165890625fa8b1c2ef060a3e628b0d16120d341a417a830b1f2d41a67da82f120d145867d5906105f242828afc06900da081a8aec35102c606328adc04f079945668ac915b005e00cc721515ba2b2376c01c8dc6a2b300c401b803d1b91455e8ab8ef1087e45328abc441087a3bb28aac2150739) (ReplayFast.packedGroup 6 0x15347d682230a96467486485730aba15641dc8239061e0c2c17c8f372132418c09582e506ce40d414a86cb83863aca1dcc0a51c2a42a41fc919d0a960ee485b83a9219215cc3d287670ff20ef41df8435086212ec75990c3038a3cda2a6c0a51c2a166c85483f90a960ee485b83a90ae616548638433077a1fd43b088690bce153430546c78db21cf22a7c6cb0e421b1a2a6c54f0b2a431c0528e150b3642a41fc854b077242dc1d4857308660ef43f8875b10ae1ea48ce90c90aba156412b854d201616fc02d824724020c5c32c91ff05c6418a2a7c22523a115362b980a51c2a152c1dc90b70752166c85483f90b2a431c21983bd0fe61d7c43191d30b8d152e01a803323de42a21dcd1690ab6155c1dc83a72166114c21543c78e9e1c121dcd169014a38548ce90c90ae6156c2ab83b92152166c2c98fad218e10ac1518eb3078e088c11c82a1061e479c84c43c78f3e1d6c3fe91df08a60fdc85943b9a33a43248b480a51c2a0fe41dc87f10eb61ff42ad855723c10ee62b9855b0aae0efc25a84af23b210b2052c763014a0f1c85440a5a33a43243c38657217a153c2a58763014a00842b9855b0ab2469486184b523b615341dc87f10eb6201c7a88eb3016a475c85b4f51a34a430c3b191db076a3d448e651a5a33a43243c38657217a1d8c010855b0ab2469485b80b5238a13ac75984a7007613148ce90c90cae42f4275854f0a9215cc2ad8557084e112c22990b307e60efc1e991afa3761fc28d2c763235e3acc0599035234a10cc86385951f5a0a4c0e49098a34b1d8c8ce90c90f0e195c85e854f0a96029401085730ab615642a691a50fe21d6c40391d7883a137c25251cda33a16f4134859ca35f467486487870cb2418c3b18021086a3d4486391af053a40d28d7d1cd054a42623c3c7630f0e431c2c990a9235e475c81a80b3017e47f28edc43f0862476a8ebd1af0f0e431c2ca8fad0b2642a43b191d7052642628e2c55b0ab212bc8e251d7a3ae3acc21f87032185475e05a90b7086247260e490c2a35f1e1c863859321520e942ca8fad04461d8c8ce90c90ae615348d287f10eb6215c7a88eb3016a02cc85b90350bda47e27a8c573233a43243b18593215215348d287f90ece1e942ca8fad044647dc010855d0ab23d4481a8239053e0be484c91c920c53d462ca82951f591e1e3b1919d219215cc3c38fad0b3642a48f1854d234a1fc43ad8f51216e02fc05a9035053a3aca7a8c5e70ec61e1c7d6859b2152478c1d280a5004200642b9880710ae106c22591af216616842a982271ea240d484c80b3054a3aca8d7c55b0aaa0ffc1f54f51844e08a481a91cd20c51e1e3018763233a16f4119859d078f100c1e34763a33a43242b9855d0ab6155c8d782691f5a088c7a887872152164c02490c7005647cc79b803d23fe097480585a323d21e7c3d1875b0ec6215c8eb92018752179c2a951d7a3ae42da8ffc6570cb242f409b9062a3f712e433d51d7a3ae10b28f9c2691f5a467486491af1ea21e1c854859323e6431a8fcc5530b46097480551f385463acc15081c321313d462ae855b061e0be479b9063008a04ac0154787a3f24674864855b0aae47ec3cf875b10421e1c02180451d663cdc21a843f097642dc8618f5108591e1e8fd87a50ece1fe43d187630f0e47e41348fad00820e948d7919d219215cc2ae855b0aaa00ac08c91f31e6e12ec1df814707e20fcc0b990b301460fac086845323fb3acc21a90b6a3e704643d287670ff21e7c3ad8821074a46748648573025604b483190bd0cb212bc24b83bf098a47ca8fdc2691f5a01041118573047147ae02191eaa3f309a47d68041074a088c8ce90c90ae647e40228f37061e406c3fc87670f4a08e28fcc2691f5a010411191af233a43242b9855d0ab600ac8fc87f90ece1e9411c830f05f23cdc0959062a3f30e9480d83c11e6e12bc09690bca3e7156c2aa83f107e60fb485951f1842e062a8d7d1af23e242648f9859b215200ec01f91e71d6547ce8d78fad00723acc8f891f3213147de2ca85931f5a010485451f1a35e47c47d680412152164c8fac2a1218d47c68d7806300c2346c68f859b215200ec01f8eb31e6e06ac0db8206a3bb220c43451afa3ba47c48d751f380c6018468d8d1f037a06c410351f180ca402c112806300c2006c8ce90c90ae615742ac8d1b1a3e08e4187830b05f23cdc84c906305ca0da40dc8206a3d308948ce90c90ae615742ab859b0b263eb48638239052e479615082f923ca40d28eec0672166016400d91e9215247748f7c59b1f59477600d805900ce42cc8f490a90b26431c8ee91ed852e40d28f5c10b019d47a63d287670ff21e7c3ad87fd0b420e9c8ce90c90ae6156c2ac83f307b20efc26284af094642f28eec5570aba019c85985a100ca402c3cf875b0f5201641128245055e0a328e5c30b0cf546762b985910b32165c8638fad21520e9402091cb23ba47a43d087a5233a1d7c3b3854710c61fe41de86050b8947a68e585991f5a165c85480410446164486385730aba155c151829705423acc81a9099051e0d9c831823905ee479e0e18f36a3bb472c2cc8fad0b2e42a402082230b22431c2b9855d0ab6155c2aa83f107e60fe48ee90b31c2a3cdc03383eb08a642dc2f3919d052e40d411c82a105ee4796147909906ce418a2a6c3f10a99)) (q (ReplayFast.packedGroup 6 0x216644a88588ed322543b44837912a20da417c895105d205e44a88168fab22543ea47cb912a1f2a42ec86b10f9210e43588429083220c420480b9106202a3cec88d0f391d66446875890432234410471d912e1c7242dc8990e392166449871c8cbb21e432e455390b6154a42bc8590aa51e7642b85528f37217c2a9479990ba154a0f4c79b03d11e5e3cc81e88f271e740f447838f2e07a23b4c79303d104963c18124801b1da400647658eca00323aec75d00191d663ac800ca4b7014c8cc4363871a0d8a1b2c38d06c9139e29184e6898f149426344cb8a4a132a264c52509911136293844c88a3149c22844198752106220ec3a90839105e1d4841689330eac24c45378a4214da299c5210a6514d62908534a49308bc92451b5875a46d2921c52b248548ee10a923a86f30e4c1bc43cb875a0f2a404c52b1011456e1d6915a879b0eb41e651f38a5a47ca907c393241d48661d99218a4b3084c29c48078e96201a8e2c3b1238947261d891c8a3af19bc8eb488f8762223a80dc3a520351ea61c687a8a2d30ec48b44761874e1d821e4c3ad079139f61d68e7ca2ff146c8bf42c3872e0b0a22fc52f08bd0a261178288851b08bc146428b845e0a2a92bc3b122b513e629584f8878b0eb41e2442f876210ba214c3b10851109e1d88426968708c45a14333872a0cca19bc395066d0ce61ca8338893f0ecc24f437f87260dfa1bbc39306ed09561168254851f08bc14742df84620b7a171c23105c5129e1d984a689430ecc25043ed875e0fb226ec52d09b9136e29684da89b314b426c4331872a0cc219ac39506690b9e11882e685c308c417042e584620b92148c22f05210fbe1d783ee87d70ebc1f543e7875e0f9a1f4c3af07d110ae1d8842a885b0ec421644a58766129226ac52d09a9135e29684d68a8314a42a045018a56140227ec52b09f913ee29584fa89ff14ac27f516f876245ba91fc3af247d48f61aa923ca42b0ecc90a51ff845e47fa7c4c52d1f11075611881d4a39f0e548e75193809e464a92ac0532321494e0bb9251909a1e36443878c8f2b1e540f4524f807e0efa41ac85310691f3e44387cea49b06740e5524b877e1fe443f5249857202dc14652478c9e21fa922c60d0c1e15c2921c1a7101149060328071081148fe03885b907dd03b607680e900550efe1d283bea47b0e5434c8163066948ee290874b0a6d48e691c84b3095e3d3291ccf5f0976443291bc6d70a361c22251c3b30945443e259910ea46b1d0c2929231090620dc41c889511222124418853703b2131a919c215244148c60cb86d10906139a1bcc6d906f114ee290853a879701241e5522f8c42187c2b8522d872a058c1985149909a221644388849dcb10cc2208ee4a23f3dbc88f84b1229148ae39087290e0948a61d2803f028e47841df44a38cde128a913cc951b3a12c46b652259e8e43b425890dc894704dc25152238e9e1dbc2d985709d7b102422983ee9d773af472584b11d754886290874b0a6e218c1cf521f8a52087c3a8854086f70e4c1bd521d83d607d40c347b18fc21ec21e6c0550799486e909821703ea073a90cc12d0949485e7f384a91f994856295852d093d16ce2db85b30e790b5e11482d6a427085c0c35211876604b4251520f8db20dea3b7c74f0edd48361d984a2a417168402e85c724130214903c8650ee7211c3b952058aa6091c3b5885e86fb0e4c1be520387261b641be5201833a07428ffc5ff017e0a3a8fec51d08fd08f61158599047947e62bc85c69deb18ac313857087770e941dd4ee3881211641f74ed19da244541fb90fe9da30fe41fa912a9d973b2c7718ed108663bd2771cecb1dc610c476a51f787f215e41df4ee3886e3b2a770c455085d3b2e7718ee1087a3b2a56dca3d23ee47e4565834f15b547e61a1834715ed47de51e8a2f14320d1450e51f58e521c7c36451f382ca136288ec439086a44728f7c03b23cd47a60f581f50311479611591e4a3cf15fc1e047f9908e1fe23c4c1eb03ea063a327c8470f11190e32786430e794796026823ca3c70e9421f901b0ece47863fd878b8fc21e2a8efc61b0722035c15945398a421d1c29c51dba34a1d3439e51d98d6e1afc39e47c1911a1f020c8c1910b0a160489241919fa615f47ea418d831a07b40c851d7826e129a18ec38f0639475609387f2900f0e2c40351d3806a0ef28e6c3af00d603c41f751c9816a10a28e2c19f033610a23dcc8950f7147060b2818ea37b46f440b51a58daa1b4c2b8519d8bee18ba8b4c0b508553d4636b851b0e15223e05a842c90d316242f9861090c71fac428c85310a1201e10a83a08ffb012c03d802a8f531b440cb83628f0f0e4c370876f8c3e1cf21e4c05307910756337813705c5074e0e981eb03a91d9e17d84bb023e05223b1c57b04711d862d3805f07b11d7e10e818e8a9b020c1dcc7a1024f223c3b740a5824e1e943b387f9014a0ee484c40a5814a43142c78fad0b1247d21dcc0a5218a1634854858f0b12431c8ea8eb3077210f48e443b9814a43142c690a90b1e162c2c490c723aa3acc1d290c92036479a093c0a5218a1634854858f1f5a0104111858b2192162486385730aba155c11c829723824792052c5bd014a153413c854d1f5a0ee42c98127218d1d6e08882cc8a97044406741278aba155c14b91c1024e40d21dcc0a51c2a) (ReplayFast.packedGroup 6 0x28ba3cbc79701fd4bbe10992eda5460402975c05b048d05e603e8178a5d317f414752e7808a028a972c16706614b8e227881b9036213a970c2d10f514b7e09582dea5bb05bc26d52db82ca136a55fc0d901ae2afa27dc3b3076213ea96cc69106394b5e3c6878286c70e343ea876906c6054c167833490af46a442b4195832a0d8a967c5c7259346a43f952b5809e46d2956c04523ce00aa954d0f51e8212ec86a52238092468a8f7c5b507d92cb60b1818a9657155c2b38682964f16548c64b219066213258ad223089d2c462c58682960b461c95c4af79072212a572c0d901fd2a4695283be945f186406c91ca93bf20bc424853a90db277c436847316560b2457b82152552277c436847316562c44582838315ca0674901827b0e9e1d2c2358b151522187406f8a2f01960a34159860d0f7a4b3c88e4b0593be21b42399271165528be4ef821910da11cc595874b162247bc29b8849102e277c10c886d08d62c5458880df258a4ad428d8b2690db277c59692ad08d22c54588861915ee1d245828a2f102e21b43048638960b277c0888b2d15ee1d249568469162a186458882212552182431c88770fda49d41c192c8945f2bdc1068a2f03b62cb44ef92ad08d22c5430c8b11160a11442278b21079e102c2068165164e136c0cf85190e5213fa956cb2b255a085457b52ad96222cb4595874713be086408891ef0a6e213c42f8609255a18e2969c199033600aa8f7d2a90a06141c8f749df93be086c96987510a814b563319210a5a714744ef4329840e0ca416147978efa1e5a95ad2a9240207445728193033e2c9c962929d103320e440c4b1d90da18e24efc9df16562c74329864d1622031c96792b504264aa406b80ff0ef21df43dc884f0a6e1c44159827b04fa2b94968c19d24054b3e95485071ea22c9a8efc2130a752c76595847b08fe477c078862d16222cb458e860913be031c3a3821324b22134425884f1066204c3be885f088e03fc31c840b03c61c5c22f83cf07ba132459052cd8b2e1a0a8efcb2d0e8e277c1098a91103f4afc29d47bf8c36035c40f88170f021efc43691dea57f186c06b8849109e1ee43be885f23bf477c95f80fea5971c84394870aa5932b9428e9200a58f1a6c39e52c5881a4b0e30e844e8cd319a439e52c18c3a0aca95fc29d0c714af6028918ca577171c8d487a0a3df47bc0e85223a44603fa95cc0d701fd4ac62fa828aa5534aa416592b0a36314b48d852b193be4ae495847e18fc2139a95ccaf704224aa42338b11162a036428e92b90e22031c07f8779102e113c205840d164e1b5c93d52b987022bdc9548b1108ce2c5406c928d8422031c94652b1a5622caa95bc14f029a00aa95ac2c715214ace13e8364a5630e049388af6a5534aa4957c21b0ea214742a04b0588de11a4582926116294ab630d82c515214aae03e8100a5532cb4595874715ee08541c0926d24e9497692e8638a4a314ec9288178a54f013c8d152a58f4e1fea951d1870a754a863dc8778a53f07f40c3529d8da21034274529ba3060cda94cc0df08a14a5e3718500a52b1a44949c15d09914a462ac82e2a51f035c946c39f244203fa945d25f0c714a260cb86d106c94a1e74982a320b14a160cb84e8a5070b6c198528183de07f40c4527f82c60cda93ec593078949ee0cf84fea4f3186422752778b720fb231ec1a90dc613fa31bc63d0e2218da93ac749073d49ce13e82b2a4431dfc3f542a9842a1d2c1cf87e50f660a9c154844324412c762858b1ca4e30854937c74b073e49b63f5926b90a214ea934c74b073d499e42887bca4cb1df408052638dae13fa930c61907a2114292fc7ed10ed4976918853aa46b14dc918c85110e9488e40b8778856b187415a520b904e1fda8fdc1fd031d47de8c38100a3df067c59351898426031c8c48536a3cf01840318206a3c71d943cc51d3a312496242dc1e910b5472e07f86390f0221da8d6c3dd09b5455606c8100a23b214429b4ee1826e19bc1724ebd845a488a44cc3b11d79225e1d88ee08ceb15dc33a48958d0e48d2449c3f72415224604e875e911b15f48fd48878b0a472a441c523246121f621d911c90f311048f74873806a47da3b7c6d50edd21c61d291e690d70e948e94853807e478a423c3a723591d8e11187628ecf00fc3b34129845e04a21d0c38b07410ace1c882b28503089c140441f8752107a41dc21122f90f4e1d383d287b30e9c1ec431f871e0c7a123c225048d09161128244856b0e4415a42b187220ac220dc3a908350c6e1c7831a86c30e341b04239844608e216cc22905b11fbe1c59154873b0e2c1ce439b87160e6a1ccc38b07310ef61d283bc87830e941e044978756125a1eac3a707a90f5e1d383d687b70e9c1ed44938756124a24dc3ab093512561d5849489d3148c274444f8a4e113a3c9c7ef0f2504963f781248fdb1fbc3f647df8fde1f7a3e9c7ef0fa51efe3f787be8f6f1fbc3db47918fde1e423c0c7ef0f0107a642981e8905b214c416481590a6205240ec85310391f86429883a8eff214c3bf400d8fc200323d3c7e10f4d1dde3f087768eeb1f843ba4765908e1d92422c8471089217e4398870903721cc40d47b590e61ed232ec8870cb920ae443882a8f93221c3e44833910e20ca41cc8911071204e44888128faf22443eb47c791221f1a3d9c8910f65))) (q (q (ReplayFast.packedGroup 6 0x98460f86a7152301045488238983f0fcc020839506b205cc11c87a50ee6308c60ec05d0109306639387350d864e5c4364b158e4e1cd46b08d6b19de30641308d110d86167e354886c881f00f40ba934480cb08a466b8c1d00ca103c6d283f500ba01041d28591072a08e458a86fd0f4a1e844398773235202149af81730d4e0d643418adb0cc634842548d16881f01d43388cd119ae4e6c6ba83f90f8a33549cd840f0dfe34c2207c39306ba102456f4065a736103c0328c58881f09746154065983a0fcc2cf8041074a1644111872f03f20e541cb82390f3e1e943d091bb0ff246a41de935f0d4e1a0c37e85610caa159c33182550f3a13f402c801900ca0f5c216840f183d30769cd8d4b1ac23074677c5a1072a00cc1fb805d04721e943d08773235202142e381730d4e2b6c1ac8d1099cb05cc9b34cd7996a335c66882f119ca36c2673c00f00360542672c6ff1a7133466688d0b0f8a333414986ff19e5335e66882f9060a096c6774a918f4246a49af43cd952208e2114c2290799326e02e817501090f361c9839719a2326c6848cd70abe0a5c1e64cd787260e541cb825500320a5c67e4cd187260e541cb82e105be1584617c01b04a930361c983951ad64dbc67b42298452358465f8dbd04ba30ac9cd8d7507ea01046068d83086621ac3fd87a704b608e41758d24981f02cc1484c0d99ae0a5c67242298452303c6064c1d84ba3062607cc0f04ba30ba607cc0f183a097460f4c1d99ae09749d14c0f8816303a2cfd39b072a0e5c2cf85a104aa019460e4c0f8e5e0e4c39c8395072e303c2af860104aa00641444c5984ba3072607c393072e0a5c145825d181d3036114825d181908a61148c3da73635ba114ccb51ab22c541fb822910d52c5601985a107ee01741cb87fb0fe61dd48d480830b8a03d431882cc845300cc1148dab088210cc58a876305ee0bc414b8c6519a2070c61e4b158b420fdc02e879f0f4a1e848dd87732352211c04280830b8a082c06c8633162908a61148cd71b0a10d49b88c5899af0e4c1cb8c498bfe02fc1484229888210cc11480b3017e3122114c393072e0a22053ccc727360e4c1ca8397014e15542b985570ab2166c2c685970b26095402c80190036019414893ad276208a46618dc3052e33b2114c393072a0b9c1cb82910452326c66682971a1108a66b78da5074e196411483f107260e5c14885a1276a46ec3ce93af108e339c22585e70856335a9dac79f196a4ece01982f90ec54ebe2d083a7275d4ec666380a7072e0e542aa8255001e468a9d7d1bb0f3a211c2f685e9089610ac6c253ad985e30349d1c297181d215e42b85c6814f029c9d18cc6a757193c0a453a384ba308a053c0a7198e1c9c1ca873500ea0f1420093a324b631fc12d86c91a3605d45228a35068a29929d4ca65274b4e945a653a78abe10aa935d26b0fa14e961a18347171d4e8e0ff81f124b60622053c0a7198d4aee2bd92bb0ec54e8629380df03d14e7e8d3875ca73b26dc1a289ba99fb0a2466643cd85163332053d39b07260e541cb83cd23320f140078011002600b40298049009e09542af85610b3e0a446288d6f014e318414a8c64814f33741d380a718460fc465a805d07260e541738223273a46ec3ac83d90242047c262920d19f94e763b680c701054e6e1ca8397273316e40388254a72f346c6d886a91b494e562ed86c0a727157c00c8254a72317cc447538f872e19343ad538d8ca211d29c5c58d24b54e2622987fe87a716841e9538789d6223a9c2c06707d94e0e05685ed08394e062cb937f88060f2a9bec59722b54dee20083c4a6f316341e2537787260e549bac1370cde0b9a9b9c65105994dc61c9839726d11f161c98397256119e632c811f26e20b5c3e287c10c9e21ec0a3834f0cf14dc61a28343028e491c33c536f8cca0b829b6c59523c94dae028823ca6d302cc14453678d4e0d629b2c3f70b4201741ec53638b2e0f2a9b0c03d028e3c5c11c535f87e616848fc535d872e0b329adc5ad07d94d6632d8123092d4d5e0968150a6ab1c9c39a86c8a6a72b3450f834315cd1016202858d07954d463319218a69f461c8ef47cb8f961f8a334c66d0cd14d3610f81650a821c8426d52c381be4b0a9a5c16503114b8e10980d925c614ea9a4c71123bd4d1e0198585060a4d1604283b9877208e29a1d1d507754d06107933f82ee1e34426853aa67b1d54362533b81c2038c01553398eaa4cca99bd22107414cd63508338a667086c2a053318e96477a997c21315c90c7e348815d063d4cb60ad8687098d4cae3e787d88e3b1f5c38e47fd816608bc3fe5329868e0564344831ea64f1a1c991888910a220d429d81d9098d4c960b784dca6471a1c357513d8332072a883cecb10fa441c220913ca64304d40988206a63f44e47788435222d4c760e892012637066c1475157a2ae444a98cc40324454c5e3a19251841e494298ac393033a081a989c19d06f94c4612482c2a5b3057496c530f87064c3613e9288a61706e403d5309a5be41a2983c05302a14c161b29303073d49a610a827d07061b440cb926906ca4c0e3eb87e4a60302cc97f52cfa59e0ef297fc5f505194b461c492d0a5fb085493452fb833a483a97cc33d13c54bde3328682a5eb147410d9200a5e707dc924837c963b216458e52f1a30e03fa517c7470426) (ReplayFast.packedGroup 6 0x45243574cd38ea61b22363c74f0d8d33361a8833699874b242e24cbb80be0912658c2951c0d329e65382f905f6376a653cddd061e37aa649c567051d31ce240850318e5323636b84f898e713e4270843917ad317e2708bd6905317d430846058c9a18421e1c5f30855051e2ff842c8093013c024805500a6165c2c983c30b1a051c20d860509663bca302c41b09663fcc20d82a30966454a20dc6051ca5051e2ab8013002231ac0a3841b0c0a39647218e5b10521e7c8c782971c8e0a3415782b71c8a25b62d1805b048920a62ac82a12766392c72482970ed6391a302c6051ed11dae1b382e48c0b0a8c786455387120b9224bc0a90bce31ca20dcde51bb60a8c6e341478aae15cc2aa802d002600440078c7b028e37cc32b81210756088c187841b1bb2181424b8499098a137c1f6842d1ba2374c2d085e70aa63c248014605861e335c414441b854638f20a3c5590ae615540a386051a62195c09085570aaa3fc420d82fb1925106e2ab85550ed6208c41291a71016106c21d8f9f0856114c2258f9d0f3716841fb805d07ad106e2aa8bb507ee3e741f58c5f08963e7c05485e708351dae24b8499098a137c1f6842d1f3a32347cf46058aaa15cc6988657024215642ab83ab194e0c3418382e305ca1dac402882910ce125c24c84c509be0fb42168cb10b420fdc02e83d70b8a25b45da840d0f3618147f24cb19f723f6c1b38cad853a3e1a3b5c3170ed6325c65683211f663eac14e83671f0132b67be829d1eee0d9c7ba4ca78aaa15cc69885571927324c414878b2005324e32b8121092e126426284df07da10b47f88fdf1fae323621d83f71769051e32b83ab191a324c69083ab0cae324c0a38657024220a424b84c507da39a41fb8afc828f0eac32b8c9302421e2c3b5814702ea398c17183170642397464bc5a325d5324e187830d060e0b8c1728e751cca398c18b832106ce397472f82250b46016c2f49204991b323417d830f1cc132366908e6e98f731ec7794c898b420fdc2e34c7b98f6454a642d1970eb931ee1518ff298e710ec20d4c6f86420b8a635d15118d33fbc1518eee98cb11041de4c618d464c9262fc5570aaa114c1f58019085531361c492f4988700e40198dce9873482c1e04c358cc613ac90c4277831209dc0c54c218b0e3036020823896e31d141ce88870d5d09061208d5885a71f043cf424185a632d40a58c51048231fc25b81c91b3d09069b88587008209046668c6505ee3032120cd010482161c0208b7118fe303608f8c6a96e30be417b8c9284830a5c37f8c8d1a12161c02082f704720e941204ac182462b02120c2410f3d2b0632d849885a72b0469c424180ca08941c98395072e2b445708a8b05a60902560cc51196a052c560829326e2334a560c39316e2303463482f115c20d745604c0d87260c24570838315d92dc61498ac1097612dc5b882a11b552dc66778ced0dfa338a560d37118c9221e3f6888a8f471d14357864f91161fb41d0414b8296193c3d18c3926ee0e4c1ca839705be4b7c17080210ace19941488c97110e32c46538c6109621cbc1c9873b0e4e0e5c0e4917f19761c149c88cad09c22dc413e8ac0910f330c6588ca718c212c401f865519460c3433d8d1110fd1e8e1c9839505be0b8400985592319193e0a5864f0aee160c6b0826b194d193e0a58393072a342c2bc936f198609ac6e0414b859e052c2c385851819052e621827f18e6352c0a58c5f18e609fc6218d4b029630d49bb88871899052e9bb87a3029636543278887808234c2327ccfd1b81052e9bb814b096212ec67e8d9a829701049bb8273110e0c3c11c87a50c9e1fe41df83f12006052c68b817302ea308402180a3187b00640674887808230f44438c6b84724eac3d2488787260e5418182e10cca34a23d1cc890f4609cc63547a3a6ee31ec0208c8518de0bf411c87a310ba33dc64984af0cae221a67bc393072a19941738cc78042004c0674c85a6ee0e4c1ca936f067631ec0208c93198e12bc11c87a50ff20f0467b8c8d087a07246424c3d823230f26a5cc73008209fc9bb8111189a30d46988c5f99fa317a698c30f1a4133f61c9839526dd31ce13f9377059e3554639803d19fa342c690c2390f4a344632790029a170b3c6064cfd861e303267bc3970c920b3213fc393072a4b7a120c24104fe1e72621c393072a4b7c63f8c4300824ddc67b87630f4a193c67e90031b1933f6020876326ee0e4c1ca8cfd26de366a67ec7a50c9e0484258814899ef0e4c1ca8397061e0b7c17080210ace19941488c5f19da0a5c9c78dc298870b3c1c9839518864b7c606830f18e5310e9bb8d550756310c03285a3059e08941c98395072e0b7c96f82e1181a04640108c730caa159c01e84b305221d8c669879f10421e7424c85e90bda137c6b293911a9d33be1c983970bea303a66bc7a70ec533562d085c499a3198c9064cc7860a0c3c6354cbf84724a941de4065998e097c0324c5996660d1c5c04c3d82420e4c1ca937705ce19946cd4c2b806a0efc8ea808280cb331c12b8064983f00d43fd87f30eea46a4042834723f1029e1459393051101960538065183e15ec2bc8ca6983f35842c38cbe80cb029c0328cc6983315542af8610962b056c991878f8f1e05da130c6310b8908a62f9916880cb32d41148cd700ca30f458a8da51832)) (q (ReplayFast.packedGroup 6 0x21aa9f2c7ad10061d823e5cdf31f9a0fd47eb439da6521f2c1ce53e3806237ba9f0c36d051d4f7e0a18176a47708549ef510387ee0fe488147efa476218c3f753df8e9649b43f753dd8d52454a722ce450a754f6e1248336a7b3092466653d78d121ac29ead3d51f9e10dc7e453d5886610f47f053d3806a020c9e8d1d510d54f3e8a4853aa79b06741bd53cb8ff2349a9e4d3c91f9210ec73353c9888210cc735513f8166033a892d125227e10d477d53c7825e0b8a9cdc03507f2016c4b6939b01054f1602180cea78708640e5406780ce0faa661ccc3077919e61838678912f17dc44b45138952144a4efc50513bd2a462bc8a90881f0c0c207528f84224a3a09fc03d027d370e01d8dc2890b15e424246c787261b1a9d0c39127414b1606f92c4a53b065c94e53c184224ae29dfc587277d4d860b59360999b058c6664c438082310a43cc3a510f121ce1d288728fdf1d2c3f751d38272474a8bfc52b22fd4efe02083bc9a4f15e469353bd89d610b296ec6a325b916ae2d485ab0e794eee344831ca77301bc1f453b783ea07b40e653b58b620faa9d9c7390e6214b40b684db276301ac1035361849e0cda226c0d9089942468488f2905e23c32848c30905e63e8283fc15103993d5e2d182449e4f3c9c17c82f71ead3c9e793830f20fd3dce7b99091061e3caa7b9c2f905ee3dca9a2c66905c9439629780e7040d435e10681768a2710c427092050a26210441250d3a1a610f421990e4a1a7435c21b90d2a42b37cc70582f11c3d3e1e2ff80bf0a3610b26eec6250ae136ee06c861908a136e6059828e9b3b1c8c39587049b271d343604d8b8a0e49624efc88315ee14d2444c7432645219e32c82d6905b1d0c10789df265912f618782fb193912161f9924e882b07cc0fd85bd082a121462a80f90272216c0e64485a6fa10566a083cf0b7a105407c8ccb090a097420444859f0e315220ac41504ba332a20acd5d1a820f3c2de8409027a36e46a043d982424d8209fc303047104f609e813f1aba12ec6da413fa68a04f42588d5c827b350409f859b0ab248542cb8d930b26377498c813c827f4dfc6a091a12762456c09ecc27027245646c283b5197201741fb8503074e4bbc111857b027a3074449876d0eea049c8dd88670f421e6c1ec85c504721a1c3a0830f06120c0c09f86af0eb2222441684bd090a1e7420a8d8b0e0234ca09ec57b0446050c09e82390f3e1d646bf80a918a9364e6ce8dbb0966364a6cec4b9095a36723d2c79b10061e929d8d3b11a22368c25c8db4a763368c2568d90993700c464d51a180aa46829d7c3890e114eb63fa91dd0c154eae04d8476a74705cc0a8539ba31e1db29cbc12b2727012c0a843cd80820f329c7c0b3051904a62fa81289acb359462a4cf199e20bac17e8cf499e3343c1788cf0900b1dd44025367895210c462f53258b221a0a6b2c5290a5e19349484c379aca35d461b5291822211ea61bcd65186e4db46ee51d3986e07146b24f878a5214bc7c34d6581f2315261fcc3f1b7a312a633c21323a530de396872518ce359461b4dc582564a4495e4d459b1213846cc4c3798ce30dc670c72d0e4a1c1261bc0f91aea30da633c0f919fa4db461b40f981f233dc6e28ce101f236f414e8c6699c3351465c8da91b8a03e46c28d1719c2364432b936b1b6933866ae8dbd19c20e9468b8575044e17a46c8936b1b6a12bc43c87f10f3a4bbe2d185a11a814b2696491f89b8b03e46488d45198214ac29784270aae4af26a2c0f91a8a36f46754dc1859a096c1614ceb85460a546754d4599ee03e2693c3f910d5167e0c2815081f34bbc07c8c831b521c943998dc1038e351414f8cc100a208f41338dc51a4e1b0c180859e983f0fe460f4dc1990603e49778dc090b31a2442c4dc1854a0a8c6e092f5838e3292977cc8301f233f465c829f038e34f27cfc5f5051d32f608a847698e708543a583a110c648ea42dc7011f3d12463ac84910f3903e66418da3197a35fc68b8db50e5a36442558c72819310fc01d80f90191139606c92ee89c71394271885a9b73309c02e83f30af214a4297847701ea30aa6a0c52d0a5e332c91f8d72997b320c92a92f526d632f4151829f1b721bfc6a052f59afe1cb497a9325268b34446c85325895231ca97ac0c303e607ec0e886ff1ad24dac1518caaa5831d1c92e5277a46218e2923c2b704a948162708ac0a3af04ac17240478b32011c8c64fb98a5614bc8e44f9fa6fa07cc0fd925503950f5e02f85a707ad3e1e08884769c9711dc724c2cb08e939168a486b09bd71e2c3b34de58866179c412882710161fdc20e800310e13776396872503921c1a6e3c59324b5370e21a83c09b83071c396872526d61c1a6dec52b0a5e02fc2ff842e9b3704ac6cac66505c93616295852f0852109c00885572331037622887110a6d036e06d80dd0eb1360e0f981fb19fa4db40e64d758b3247926b5c52d0a5634226b2d36b0e09358609581509aab491c33d4d4f81be4b026a5c72d0e4a496c0e392550b261c1a698c1210cae478a694d2310c751c76368871d25c134861fc83f71aba35cc1f483e7001e15548cd4d178a5a14ac6854d118cc64852685c12d094134261d991d699fb165495e4cf78a5614bc677c5f3084d33b637181a906f9001e2c1887b10fe1f043fc8007077d338e038927699af) (q (ReplayFast.packedGroup 6 0x4a1ca7652358e8e49dc93546398e8e48d431c54e7a9ce52aaa78c57b07ee01742a654ef9f663ae414a90369f070a741528f82a9a353bca685287a50e3e3414e8e6ea9df0a741518de8a9db416477882951fe153ae2d884590c5d494e1079252a9d3539c93a4dd7a8d2512a6e8cdd107e6375aa73d25f293d53967c282991ccd538e14f82931cf1538675f8fbd052a40ea6e5c2931b953e2e7ca8f85095e3e2a7ddcfb7086a3eeaa6fd2430785537614c8de89ffb164ca254fe980be478a787cfe91e1e12cc7fc4f358b063ff2799cf331e7a12bc79a5229824212c491454db8afe15e47fd54d98af616042c39120a183536425d84b12181536685884b3214d535e2588feaa9ab379456054d38cae19ea7e5cfcb1e0a12cc7ea54d19b960a5c6e4505f852a417a658cdd9196237daa67c05b0a994a1e14b9286a99b16042ba8feea9973c340ba8fac8a9b00cc2a68238a9933f4c825829321b5531e8c0818e810f21ac01a8086a98b0a4c87954c3a22e53068a984af2289524633794909bc300f46f054bf8b0208e2a5ec57f032152ee1a78a62a9731d1c69454b784fa3a2aa5ac7d5261d1e3e1a3878ea4bb1d1c92e50419d860a8c7e04ec59d8a410414a8fc289434c84250525d8c124972a59c383246552c613e8d4ea95f50342e18d28a95b170c31d48db842a083446d4f619ec212bc7a754ab8e920e82a54c345069e28d2a53d26b246348c431b4edb87ea3b6aa52c22d045609e2a51c20f258149b69368806834b0de40d2920ea9430a547f6549f8e9218e2a4ecb6f04fa2ad2a4dc3af075a1022a17c4471026212aa03c5b1280d4f3e0c9942ea2131d0c9e78888a20f07d40fe80c123013b2e2fb8455084d21f6765910710fa110c21f9108a933017c123549783da1502a4ac0d901ae2af2443c88726454186798906105ee3eaaa49c2150a7539163a186871c895236a468a42a92304dc25252f98a2e1c1254cca9925f227dc1a689baa5f30d241a589c8953321b44e9834f13692a061a583451501278619e8a9893a327444f089f693a34be41a5834513a14be697c886ca80b017ca02548f8086028a1efc3df00e552361a68ae6a9171d04a2340399e1a00e47295489a16643141f990a8a90f15942b5862ea90b16c41f75483886a3d4a7d3cf1305f63e9aa40caef15ba2bc44418aeca8ff1994171547d8e861d145d74f2d85f23cb2894d1131c720fd4894547ba2320be483b547995b60292a3bd0f121aa0fe470f54758bf20a427eecfdd15e951ce2d883e6a8e308842a054698aaa51a29f6d3ed1fbd2c563a2820d162951be3e387e494b329641a78bcaa8735104a1c546d869e0d2c50f52d9a5b20b445b1546b86962d12771cee30b621022a34c5570c5d519e2bf93d2a8cb02c4057820688a31a1c1e884510991518e2fc828ca8c302ec103545f896221caa2ec00f2319516e1fc8dd4a8b300641f554578bf20a2aa23c15b0d0e0d34a23481b87a214ec40d9298a8ab00741f554538136058c1a8875ea8a315842b3862e8f1f0564344878e9d7b0d244364bbf8e721cac39b8731245e3af4117823128a106960d2828c8f072efc3c15451867207d41bf544f87ba1352a26c22d04620ccaa25c5ef0c2137763148ddca893431c85484411d65511e0a186730f1d51162e193d6a88709241a99400a8830ecc1d784d4a7af0d149eb543f861a3fcaa1ec2fb1f414cfe0ad882d264612cc99f543b8da2065c2734fd99fb20fd47e85439a30a136aa1bc35719a550d60cf84a4a867067c0e6543181e6081a66bc7430ce6142c66b542f89021402a16c3890e0d50ae2218ecea827136ca0984d4a85302dc1464819a53a20649625427841e056492947958fae1e5266bccd70a6550961db8448a847146c93d478f8f1e1abaa10c36705151c76291871ca83f1d0c29d5253a4a614d2a0ec16f0671506e6fc8f0707ee329a7b9c15d098d3c9e39187310d811c761c7871c9bf33dcc79394191ff9329e6538df8a8330bec1878fa4a82f120c263541584324392a09c169094941fe010819b20fd1d760ac9250824f049c3ae44f989fe13e40d1920ca8230e1c91d51618e864582a07c687099145861079160a81b1d1c29d53298a122ea2935c7470a653c9e7b98f109e0f3c9c783445183c611428b0d26b26513b4676891609f8f0fe41fb8fc687730fe46fe407f877201fa95dc5a12575502e02083c0a81301ec0b8540787ba18ba96bd2d702ed45b68b68eb91d5e10cc75854058b4e0f6aa01c43310e106860d481a1094950060b78336a7ff006c05153fda0be412c1f99050a7f73be476a83f31db903ee3a180faa263390489083f522614fe61c4870a81f7084c29d918701f532ee2d38cba86d304cc1b4539da2a23bbc22091149c1b38f46f3d11707ea44b2653c233194e379c17b8e0c977f1f3c9dd400180020ef252aca5516f20d3c5df49e193c20d044e949e393c64e741a3834d13a1278e4f1886d067e27227eeca51069a2eca7cec2fb1df93c1e7ee8f0705f63e727f2cfd31cea10d47f253f78e8639129eac1a906fd47569ea8fe51fa610c47fb4087a3aa021a9fac1c926654fce02d93d28f571eac2e24df9994e37e21cec745041a0e728b0ce3b22c238a21b4c36905c94fc63b68082a7df050c4f84315828619cc18a53ed88663f329f5c74327d3083c29d53e78866) (ReplayFast.packedGroup 6 0x55e633482e6aa6705bc35182490671076e26983ee82070114a9940fd81fa076c081463b8e821f9c3f4888510be18ec3584793871e05643c94af783e207fc0c444e98a6e2bdc274557783c603faabacc63097a3312918d23124b146f68de92c4a23b1d1c88e5461851202dca3050c18d321b22694c7471a52545a40fc747103d3cce8608f3291a325444a6802a919f2344467802a94cb55d475e8a64aaeb0d2c1a78a20aae7048c3af55718be610b2ab7ca45166a0cfc574556d8ba2175c2b85409a812081a74cce7505263a62ab5c5650aba178aab4c2a51cc5559e1198f2520f60bdc7aa4f358af23cd2ab2d0a9217a12c479b55638abe155c2f154f7845e53daab0c5dd0ea60d4c364555f8d320cd2aaed2d303953b56050818c990b3a248258fd3052a3b52122cc850489556e03d804502a206bc8bb51459ed2445c2589144a9ff083410889c485af168c18c85c710c2463c3e0824700160b5a02ac05529fd3fa61128fe8aab314a42979290aaaf02cc8f55397814a432485e84af096642a492d8f3690c7545c43194aa90734bec0ce9201272e073a3cbc0d70f2d20c634b84d4834f20e441841a3834e068aaaac1652aa7085c0c455518db64a5c27f554f9b2e12c46b351ad8d2e46b2aa4c59707894a5e1d885912a91068e0d1802a8dbf552c6d045018dae14020d4c1a9252d1b6e36d86df0ae1482e2c1920a8007149c2918002aa9b12d46d0554b89723202aa4c5f30ae1190601d953b23860ef22f6c6410e7902b62938523015a17b420f5535882e54d42865547a922340aaa2c7532a871a5c3604d2d854234b2aa0c0b50096033aa9fc0b5019d10661878762800720048dd880b0fe2106400183bcaa7b4ef42758021094954ee29385232a75143629185210a19482e25783bf2416148c2928657092521c62918525095e195c438920b0925105e29385230bce105a1e9c5270a4a0f4aa9dc0a908310eee01f84b1077654e690595378a4614940908494aa6b462c41f5533825a00aaa98c05d07a91d7e32d82d6811302243af552f8bce1072975c02f0105307e2d1805b0fe2307c8c792ea8f07503459084c88237047408d811f0f05377633f86811bb9457e1ca86990e79051e05f8146a09301c4a9845cd8ba617342b850458d2e1b0a7ecc0150046033a7e3d15f04a93c96a97830f05f23c926ffd04520920fdc6ff4ea59ce20be47524df19be23f1c7ec55318b720faa6f8cdf51bde0fcc6f852e986de4ba2a97cf0505f63e6aa96c66905c154ae7b68f5308623d72335c66b0cce1cf2a94c43f1a4d549e330865f0e79221e1088745110e0e8268fc21107060e7a15ac0df0569346e68f8d1b040d0d863a58360aa4b1fac42891deaa471c5c35855218b12178aa8fc6950d2615c2a8ec3a103c61f9c3c68178a66f084499b551ba17a432425790a8aa330d5493f5337a66e0402a07c69927b117560ad940e82f3082c0bc45cf8b9e17521f0c6d70da61ca46c9868128260f848d255178e8e477a327c7430696193c44444238846117a2eac5d523493e763a687048d571d048ef884d109e221442f86ab0c771c5c31d4e619c860bec7304f7f9f3a3dfaa8ac2192786544e38181ccaa2319fc6c9550fa0c6432417c8facaa1b07340618240aa17133c03783ecaa13160c3b386591aa9541e027858d233554161f394732a0716d439e45ab8b56178aa80d1e9039953fe2cd919aa9fb45fc36b92d50e0953ee3aa8540a9f3053c0a6839701da081c0cd92b6a9ef08b416154f3a3fe0b0a4f3c25b13cd536e1a89170a95f08441cf43638fc60d441b154ad8e8252b2437c27d29d9114630c87410b8618ec437887510661142a2ad33701fd3c5e0b18186847300f411c8f1702894c162c585e30ac22c42228c81d08a145ee331849e95c345ec1c3838315c145ee8bd8aeca4eb1594a2a526d8c324a2a505c0532345280e2fd842683af1b5c0eb89f293ff1d04a5749e784ba061a4ecc25b067127363a28361842a49b2153c5d30b9a46920ebc6d7139a1b6436a828b29b61b5c36686d913ce075c1538a0a83af0e0c13e87490c36075c15981db03c24c120ebc7bb0f721f5c3f1836503ae49d2153c6ef0dae1b644f3838304fa1b344ff94f31406353ca7687bb0f721ecc3eb87e329ea0d841b2905b03ae10ec1cc82a705d62762a7ac43708720ab2a79c6d708ce49c450454ed9a9e4b0ca72c81d0f79536e36a86d905161b5c4e689e7070609f481d54bd882a36a2945c74925160e6a1ecc58709620f6244ac50511293ff631f8ffca973161ca6d547d8c0652f2a21c74128f9508e34c9442a533187494c476380661d8aa00c6d728454ed63519400a5f70e2497d44e38a46138a248c3ab09210ca61cb83289dc7526c7715287a972503282fc45927693e161518f809d8b444c776843522693a2e7328ec49d133a24151829d1f093a2674582971ccd26ae4d289ab0906267a732ce891cc93e0e7fd905f1df13a26152829b0542397a732cf831cca0a5c7444f8385463e0a2d4c5a90c5d3e2e1ee92dc9d873f047618295207d3a462c983ca908321043fa4e6da50e3a447c582991cda12bc73b4e91853e0a4c74884af1d3532fe2c38041197d3b362598ecca9af397414c8f74a50f5394149829f1d153eee7dd8e64a4ef49dca6b8f14a4ef12bc25d8f0a800f1964003867aa4d7))))) (q (q (q (ReplayFast.packedGroup 6 0x562a455c83b22aa23da26ec61b24b912fe26e8963097e566447683b12802257c455895508d625944a8861b0a0e182491a48abab3222ac2d289349157566447683b12802257c26e89630052007c012801711a2141c40c45a5804a15a4280c28d25a1137625f846912aa1404acd895f12a256644768c4d126a137440c4501822212fa26ec50912b112feacc82cd0052007c012801711a222acab385a52b4e4a844aa958b08c607dc0f781fd1292137425f895889bb0ec41d98500897f258c28182130a6a213441583b72b22212c40983af0766257c48781cb2b5204e439484bf09ba120c4ad490f8ada00a42ad83ad002e071c2a9890f231a1d9aad4c74f0e0e180c0639424ab23140c3388701098604e40e552a1ab4e258c45582132b3223b41d883b3018e4ae4950877904fa205c49a92c52b21569e28e85a5aace19342d255a5842603faad1c5dd0d854bc610992f10a6d568630d92348c73186c31c5599858a56622d2c3ad076221f44a843a58b4a0e92acfc2130c71526e2f0949a92e70ec41d98937035225ca6e6c7430a6526ce6e689b10e8e26ca6e6c7410e8626ba6e5cdcd1b9637227d7cff91f460bbc7d74ea59d4a3bdaacec6192581566616392af2b31566e28c84faab33563c23d5597843e53eaacac77d109e545aa20c6972881564e3bf80fcab1f18b4ac755918352257aac7c3af076203c422f558d83ea07b40e7558b875e0ec4311845eab13450488984af229d561e1d783b32b0b059426b5583930624ec4a8952524d222c416488f4aaff413487b903d052e3efa826d57f209a3fdaac0c3ad0766450488984b11ec955fe14982a120b554963a5952489f7067c27d51018eae4cca715d11b1c560fdc880541daaf655fc326941caaff0eb41d8887d12f950762ad8569075a0ec4a0e897ca5434cbc9508d4eaaf70444ab3c025002e033a8cfc0f1233d5496a928d1eaa8b0b1c146551986163e82404cd951dc204cc40454d98bb65512a6ad2a7141607321aac35516594f2610b93149fcb4f247f25433842e50ca87ec5910c213d167a28fc3061e43f27d4cfa906160e927d4cfa91e2a0bd477f4fa985e60c347d454b98e7a13cc56054318dee1bac39e541f8b6a1a8c9c2541d8c2221f23b3cf250ecd17be2f785f10e794f76a329430a6f73dac78682f91e51467618282fd21e91b263a686c8947728ec8ce8343067e2bd29bbcfcd1fce12c4786535982d23632964c66309494a4e05b80b90c013f4ea6c94b91fa615d47e852858cfe1a042b8524b9fde1aa47f95207a7ba45428ceca2d067a294226cc16909b128ee56c8a3b06922d0283acee7095e3bca80dc5fd06f53e962da869707dd3cbe9b5854e9e4701142cf467ba49619ea6f5cf1105e63e926d8c03b1b5715e42d18cc29b4b05bc1f743cd8b0e0f326cfc1651b1b1a5c26c4d7b8bea36e206ec0d901b934e6109941e85af196417782d69a031a8ca0e4cdd87f24b246934767aace3f52247c4410ece41da1d5c05d075646ec3ac848f26c932d622a919c98ff114c9dc4c51a40e171a624c4532091308e05f85ff05192b0633584a490cf02e422b8428900b201460e48538ac215642f144ef89de280a3c2c45307d51d9e8d082a31f411d7e33185e989d612922d2c2f906160c3c79143a5874a0bdc1849074874b3d1c1788f2e85b31a64a8c4241a44203f2101c34329cd052e120814b1b5632d41018c5126e20b621afc0b50a9509fe2c6937a8407052c6d58241054632d20a5c14b1ab2080c3e28cdd0296356414a92b518a109060a591a11ab1080e8d08cb48297052c12080c3040636ac0f881f90396090e0f881f92a25052e1018dab19fa052a120c2031b56052c9b68c508297080c6d582410dfe052a120ccb51a72080c6d5839704823144980829319b9090614f8cb4829736c465a82031b560e5c0a5824118a24c0466e81c3052634e2120c2031b561f14121414b996a052c68082031b560ed463f824110a60a7c6cf87031a71052e1da814b07260e541cb82e105be159c010829104870a5466e420387260e541018db104864dbc680424384fe080c6d882431aea32d2121c24305b30a5c66e427f8486337414e8c508487090c69c9371054a3142121c2031b620e5c1c98c4926e2090c0f881f90e020732121cd7b040636c439781f9038e13fc6cf93511b1a138425494d48407080c25d8c7f096a367c12181c518a1090e10184bb18fe12d46cf81c7054a34e2101c57f074a0e4c1ca839705b233746248d7b0bce4dc4628803b10f202a43f887f710ba080c63f824305f60c346808d3905c2159ca1042438bce01941218d0126ee534c6c642438f82089432c811f0f3a1d6412188668407019411282a3196a09fc68086590f3a168c6d2867b03fe080c0f881f905de09bc68d42d985b2308c220843d18a207146cf42d998fe0b6443c8d6f2af6340216ccc7f0bd215fc1da83a500ca31440a58d010cb2047c17d8d6f203610cc21e87851b1a1d9c11287c110421e743af82d915824d642d385a506be4a140d392929adf37ac3fd47858cb217a42bf83a500ca0894219843d1af6367c05a84eb0852114c6b785a70f3a1d9e3c28766aafb159c2524c23852e32d4abd8d010cb215fcabe83c1006a09a4611557d8bd215fc1d28065044a1fc43ce85a304d63692abdc3b5053a052a963c52d258d) (ReplayFast.packedGroup 6 0x1414368925910b225fa495c3af07661a1c344892c90b33184424885912551696ac785a4918b2314482c11500bd231646289791362263c4d0850b042614d4427877d018e4ae4482958f265e26624d6d1b7191125e64c78de308ce26644d083ad076211b44bc83b72b3626b420691049bc7263c61cc05f181b156c0128569075a0ec430891eb06412c561d683b110fa262a3e0c0d90f81193e10a864e9347152c43e49739dfa3c6417c8f1e92df40b417c905c903f084c40f4951852a3aca40dc61d103524b64d18c61125923d688e887491db085c0e581f5031520961ab8ed48f97186430d89952b1e23fa3e1c0d901ae23d23e0c40d24f11e7e050949a8b3f10d4874448da1063aac21a907a85a707ec39e423785463ef211ad239075a0b4c11a82370b3e3eb48548587008212322cfc91900be00a400b859f075a0ecc3cf9581095a12dc8864319a0ea3b3a11bc2d3046e0c643e081c721311f0691c8fad053e465218cc2d3076608dc1d6823500be559413a83188d970a8c7594319a4723eb41d690a9075e52241e6423784e2017a11ac2d306320bc417b82f90d9608d438081c71ed508d618c82f7046e08d4169805f0052005c3cf859f091b0eb41d883b3215242f485b90c322f212323cfc3ad07620ecc7a68f591ebe3d9427084a912a11b2e02f8029002e23b2246c4311872481218cc2d3059e48e402f8029002e3eb418c8fbd0b3e424218cd23906321c047f982fb038e3c3218cd2390f963fb4246895085a748e401283ad07620ecc16982e905da0bac7de8f0d1f9a3f7c7f387cb038e3fb42468431240a20946f2880b1fe24e0c7c6959925fd0b4e365805f06321e7c12e82d28f3f0c64365923900be0ebc13a87c10f3e21846108fd726be3fba3e0c3af0766463c3e0895b2ae6449a18cc05f063209744b7827520450b4e91c83b31ef640842c3957305a63032365c05f075a1f0c18c86ca8f870eb41d9910d075e43fc02f95730f86465c4ad86ca92e31a64199496fa4720eb41d78f7b20322a4480e4959a1be0fcc878449b8a4a148c24d4955801a204420f495189f6266a49bc09b00bd24a618583091ed50c8698f8321220a10ec76744139d8a104c88284391d9d23b684c859f1e811f2e1d683b3242e4ddc0e38fec864310cc19046cb84ba4062246c3b107663f7c2708fe6882710c421f8ede8643110476f405f8ada00a41d683af00be3b44139825f06420c5c20990b3203a0c64171907c88270c8418b83ad075e017c768825f04e615b4014841307ea42a480c831905c641da209c3ad075e017c7688321062e097c139856d005238546fd831905c6382a190c3ad075e017c768826b0f96097c13984130d9623b4706848d064238a2476c3ad075e017c768855b0ca22542365c3af075a017c76886510d96255470646cb88260eb41d7805f1da209ac3e5825f04e60ecc2c0848d1c5238dc70a8dfb2542256c15187ad231e37543fc879f078204fc2548de3038a44a2246c581075a00cc1fa90a92032256c8c7879f297e0a8c09f82fd1d9e3d340e190d488270eb41d7805f1da2194413587cb12aa44b4151957b1db10e8e3bf93c086430ec471984331c7a19344aa405f92b20eb41d789112472017c87f8e291f9a00cc1908237082642a425f83490696224c1d1911488270ebc1d98c6112e20d4c1a88979097e23343a2820d288e25ba1d1c3ad04e6097c8aa90a886430eb4488856d005224a417183a320ed017e4ac9239122215b4014832100be24a41718fa107470b4497d893680bf256491c83af06423f5c02f92a112220e8c25f834922aa0d2c12f88ed1fdd0e8e1d992391fce0e8c257896e874748e47d683b31fce0e8c58a432192b248e402f92a112220c84246841305d60be417882f7162a42648648f370dfe431c15186ca91371a64ab0448d92b248e4950805f0642244424682c7059623c425f88ad070e25cc3f5889b10a21c4430e896b08ce524c4ba4973897e0b2c456821107320d248aa834b119a097c195943712f1226e06b84bf0fd61f8c3bf87b905660a549e0448dab3248e40128569051a55ec4aa926a8827104c1d7907d0052005c24643218ada00a400b83af05c60c8483e8413091b12349d18c1c891b0ec484085870ab615a43ba87fb27ce181484444138766421479483a3896225ba190c92912220b4449b856d00520b8c97d405f92b224442b6802907620ecc71b8e331be6017c49482e3242a382c17c82d11c7e25cc27087011c71017e6f993d11c2a161c95089591222017c70582f905ee2c5202fc959075e0ecc6308971076238cc71b8e2f113615b401483a306420b946fd835b00be25cc2468483077e1fc48dd875908260f5a9e8c3b31c6e2564488856d00520ebc1758e0b05c60b94630835b12e225cc241896ea54300d40208df2a473156c00b918ca2ab0d2419e834b119a24a416c8978962b0cec1d783b318c20d4c1a8897112f212fc58a88cc989b15fc9f3497b8c36186447ac8f52b1e25ea4b2c3ad07620ecc88284af2265258e9e8808492bf1ca438f86c492b7169ca4c4959aaf60ebc1d6840904d619444aa926b004a15a414682c5004a15a4abd895524d60a34147958f189a11ea4aac55b12a315a43084949875a0ecc49ad23922323dac2589146921f1b0c47bc7290e0d23b62bc889291570844455810101a2)) (q (ReplayFast.packedGroup 6 0x1f2e2b182af05991f0e74581111fb11ede118822d06a625c23dac8db12c2083c46545a587de10222b1c563058a16923cfc0c7129916962b185a5255e0b1c23d475b9092545a370c50b1169173630c94e68b4f0844a5545a581e218b4a7b41a7834e220a2b1c5630b4a1d6a2b1c5a5059a158c47e88f3120218242b5855d0c2208ac117801508d211bc08a927511de466c6f38cb08ac723ac47985630b4d1696479856311d6169447e85a7a466142c47c45a58c9a23cc165889f018e1694115855d004615ac117801508da194423388ef233649d42158c851fca4fec21982971d1d16961658fd88adb0b2c30845698c9a0b322b1c8eb070e23922add0f91f7e0be483845478dae1c22153c017054e190a27dc85926610d960cb86d106ca0ab43da87da897f17f49c744838a8e4eb2239d41f24fd0f4634a85ba875f2c046398ae6875b005c36e86e10b990a462d38fe880bf017c70d83f721b1017e1fa83f31c4100962c183be802f48e402f8025002e0a4435383ad075e09d413883d0846b3eb48f690c6804b009400b92af097e50441c387cb251618244c5402987ee428a012c025002e0a44353856d0052017c11a82e304e2418a1e8cfad215242cc54890c48767142c63943b18ea64e52012c29106a60092194ce1307e6385a10fc3f507f242d2012c01705221a9c11a90630ada00a41728025075e0ecc6308017217a0ec40d489aa804b226c148401f8d2224b200bc017004a087c23384732b360a44a20801f075e0ecc45e88b911660f448938483116d009600b879f097e007c19482910766009447089af1186367c16282150e962694481926f10360e0c4cb85a51289009600b82cb097e230410a926f070e228a00bd2af01ea007c1f88025002e033c27d85030ab601d43db847f003e01d425f80250ad20eb413482c7051a22ac3bd877d1026213c998899d018e0edc74494248ab74abc07a84bf003e0fc4194833b052200942b4847f0bba0b1c23b828d2b1607bc0fe855b11be549496888c88ab700942b4828d052215b4014855b030e4af496882e504f248f42b147b7897e08444c587c323ee4cc227dc4fb002e03d401280cf255e12fc108801f07e215a41d683b108fe11dc32682c72b162c5443e828d03ee49bcac1838124051e7e3cf92af01ea18c400f83f111f60b323cfc631043f241402f8c0d1161027630d91bd293d007e00f8017043e1e7c04e802906520094467846511a611c44708619097e11bc46f821524b91e7e10f8329126e2332206c7b710a9087e194833b081a233425f805f00ea0a443cf8975043e53ec443844b052200941d68017076211e44b480cf0bba0c8437e854e910f017c4b58467181a25a23cfc8ad04221d2c29d8915109e25ac3be958f107623c2206c2910f3e0ca420688df113a221c470881f2b32231a443c32911aa103446f82130052007c012801708c6233c469850b01b214d4427877d018e03fa206c2910052007c012801700be1e7c2368c0d119d027604e805e86530ca44858469052211bca20840d067615b401482e5110e25c411f84bf0692246c48889170492239c06f8473124a4984a7282b4921712fc206820d0692248448c890a923b1d4cad14919870649ba194c05f04d209d4206833b097e0d24194856d00520b9c14886a7075a0ebc11a90771f42421c548907c865300942b4828f04ba09d4148846b12e207d40f6820103fa24643918329114d24668608290910f221c25f491581b24bb2483d4d1196123a63958708918b0fe482748a78ea60b32443c3430692241a206c4bf06860d24206890690b3461c41d440d897e0d242d28917075e0ecc630891b076206a448e89151232103424189a088d71a6419b429188d625f414881730ada00a42ad80170d062162280c6730696221a1adc03512c50a4600f801708d600a401288cf2b0e229c4bf88e9131614041ad88c5052221346e6429188d60a4449d8389118a1a1c474898b0a020d6c3a1897d0ada156c1d9882b110a1a0c48a867321da1abc17f84c091f7563c23e48e988d60a442ad893b0db21d441c4851d13364bea453c46b12fa4594280485982a22522280c46b05220ec41d9893b0352260a235c46b11f615b42ad89650d060ec489d446b90b225ec495958f052200942b4846b0a02250a235c92b2b1e00942b48501187211acac78291118a229c47f88e8925730e4148856d0ab62654495893d0d0626424ccc689068a1aba4c8c74f0db20e244cc492b918a23ec206892b097e264448e49a3818e4cba4cac9a9081a26524d0c3b3076244ca4cfd1731d69266e97b870893230d2c66b493f8e521c2247dc8c51342267c3a08291127e2644acc88fa9323507428e899d0a0614cc424881707660ec40d4899b258a16944c849a1852224fc01285692a8a4b424ccc64d0e0d263e8928ee5221610ec76b498da1a6439c86d843121ed0a46148897b876645fa093c1270109216628e91010ab600942b483ad002e0ec430889a285234abc148899b1352260c28594b3097d0a461488859097d25e6a7194d691ff084c69c80c716092166a59835b8a0a141c4be429190b22674acc88ff004a0d6c2b48291131614241d68017103226542358463118225d41db80cf018e52da496c4831ee521664d9838d118a0ebc1d98905187225f44c5898d12f6260c45888950a42) (ReplayFast.packedGroup 6 0x50409d84bd02860b3c28a87a9107e1f7406d81e88f2b14a42958be3032e08341c5852d17c2056c2978bd30a3e4b5c164c0d9059228021c6c38d01be1e54959481b917e206c238852b11c6244c238852b069229842828a5e91c711c429588e2923729945c78a45069a2ba245fc5030e5a1c940f981fb12361c2445f81ce92370e04238852b2476238e5c485051709206e0b988a50c6211c4281852b1236244c48f892307e2177c6d4881b25de24c44a088e30af6171443287730ff24efc60d8033183a0214499c05b1a81238e281894712664db449c88e2928f140c39682010e4a07cc3828d1111c6099c8e9818692831cb4392852b0a5e33dc2138b2b0e0924e6296852b1a2e35ac8bd9574926707cc0fd81cd18aa04e407c481b8e5a080439281f31266206c382493383e607ec95a8dc7039924c635385dd06ae36a468a8c1725de3372491c5290a5e0b2c23b491f8a5214bc05093aa92370cec45284710e6614ac489891f0a0a2e141a5833d17ba246c5a3491f86761ccc2958b8906960cf45f28b491237247416c85dd047e52f2489cb0b0a0a2c1a486c52b1a6634bc9b38d3691c714ac6598cab26ce32ba452c8a51a2e11c4281872d0e4a14ac2978d91117e1c146da8cef0956317c6bf48bf9a2e3644295852f24aa4dac6ae93671afe33dc6de91c924d522ee0ad9340915f083c1a69108914b140c0fd81f32ab2073225ec4bd1a1a0bdc66248a18ace1564308481ba4aa0622238c471103635fc21c8d6488e311c440dccf7103511c623885290a5e4a4445044718a5614bc2388427114a35fa454c05b00ba3502452c64d086e36ba451cd7307f63572238c64d08e11cde0078c3c88e31cdc396881b0c02228423888a31b1210c46b448a3887a10dc6a94471809e155c73e8471227d22864508c5d08723622450c443086e312a40dc52b0a5e47246c2881b1ad2110c623481b887a10fc62e47dba3460f14007855507d51f2e4bc90011cf60a547bb46918d223dca2f6c64b0bd91ef67d3830f1e591e7e72c830f1ce91b8697b812b20660b640a8467b935a4d922e3c587008212bc33d42a9923605a426b4015802a228400a8949121a0aa43a4874b1246119c48f42a98ac6035c1bc8381251a244a0ebc27d01ae1ef43f582b30e22347a00ac7cb002a08c411681d706760aa437085c70fb60d2c471922d1261171e18b83410b8d1b8619d85dd0a9d0aa61a6833f0692206a0ebc3790712158c3e5874f03ae25241bc838108ce0aa413e88a51266228c4a042a98f961d3c0eb80151fb208c4115822f1d0a3a6c17c8e5e83af075c3e5801512920de41c085630dc2119c154821311521c141c486d70f3e0e6406387e3127252d44c048a988ce0aa41bc83810a061fbc3cf46e18c9a1f2a154c0c7130d075e3e5801512920de41c08563046208bc454874f03ae0e242338703114a22fc457827d05521b844b741d791521f2c4a481d7042a22ea0ebc8a9002a0de41c083990fc61f540eb48bb88ce22fa0ebc563055e0de41c488a5261e22ec0eb892f8a361c12468c30f1e41171e498833d12cd009e14e8ffe803b46a464b83170b8d00562b7855d0d061f2c4a483790702158c3db864d08ce118c4a9801512c224bc4c38211067a031c1cc9221257100567ec80150aba466c013801d0456008c117894d128e234464283b712ad254e1bc8381115249c445f45c78b8e33940424949a55e0de42b18949129a264c1c4894104fa53b46a7840b0f7650043eb930f134d25361bc838124e125261bc83810ac6254c1c4893304fa53b46a7840b0f7650043eb930d12b92516117926a928707e40f8950c927b01bc9d8493b920a073249bc217243a072a496c6190c1253a2495c23f0b6616bca5e49279f8a0bec7cc40ef81de00aa492c21703ea072c490c0cb019a233a48dc4d525ba1a6c171456d816a013c06785930be615b224cc12109312466039802a8b971cc439186c28b934f944ad45438b96150c2e445b18b62540a48bd1bf1975245612f82c2834f069c00f4017802e4a12081c0170205244600b956c9217005caa846db802e1b6a0d1c0170345242600b955c920b005c96945cf802e173a1f0c01707c1240e00b951e9203005ca7c48fd802e4a6a47dc0171bb923e600b94c691e7005c88348f1802e2efa477c017267523ae00b92b68ffb005c3fe48e7802e3bd2472c0172559238600b924491bf005c91748db802e476a46ac0172349234e00b9182919f005c8c048cd802e4612049c017012500ae00b802a8ae3005c2b848cb9cc239da464c027002a05423edc231045a1f6c49348c7852e0a8c73c48c39cba0a747ba48c1a00e0a5474148bd8bb61a5c66942d383f20b4a45cc3811f51090e9b682428c8310d43204863842a218a455c20f1155076e2da81da916f161c79a408982c2022245ac21529fd22ce349951081db005c157856301d922c6107933e915b1d14a2248ab8a1614d218ac34d06291f0e3a1932687bf03bc1ef439d86860e722b5c74527ad0de611783790ad608ac32687c28ad70de4117822b0f9615742b5861102223a2a451c74b251d123e83c848f1d3d227e0e981d122de21f492a870c910f15742b5860486f30de41c18379070a24321bcc231045e0de44438932913b031c30491ca910f0e1c4844859869e0d8240dc9670f6e249a3edd22d1195))) (q (q (ReplayFast.packedGroup 6 0x3e4a30472d81f255e2392c0f92ab5128607c84a08da303e49a245ab81f216aa363c0f912011ae607c94648cd703e4335466981f2549a321c0f92a09171e07c8fc68b6703e48af454d81f245da297c0f90c8514b607c86c68a5703e4334452981f24c2a28fc0f92629145607c87fc897b03e4990447d81f2239220ac0f923cd0e2e07c876e86c703e42d9426d81f24762130c0f911b5096607c86b8840f03e43c3420581f246aa03dc0f900f5080607c873c83f703e410341f3842e4edc0c541e98a3a487a0c3c0f9127a0faa0a2c7552a8505062bc85c481f303e41f88186827b19943b540f983d2051409e8205040207cc0fd818707fe101c6b98da925de15e41b18d9101f248a425884850fe21fcc8c791a9028252f412c8cb904da346c8fc834712b505061308db481f3050407c8da284c307a425784850ff61e2c1304363830e05142038da907fe35cc0f48d111a2e35ac6da8c831a0a12ec6b7848484c307a401f813d2005096612c81e99aba0514294852f080632f20c3c1450a5214bc65e4145984e061c19d8261028a04f46da83630b0a0e2c0f48c83268e08e60058238871704f40a08da31a2e352c6c88d5d04c7195c2e34261828a05046d182610dfa071428f42618282368c1b1885b0282368c6888187028a04f40f981fb1aba161c65f86fd0e02072c7dc851502ea0e2c11c4145828a32e212cc13d0799061e12c818706c6309c0a28cb90a5214bc131841504c236a4328847a84c3161c09e85290a5e4bbc3b187a12352098423d4415827a14a42978d5d114610046d4847b0ec615ec31887a123523352131c187184e051465c813d01ea098c6ae88a3080253c46d44263830e03d41b18c27028a32e409e852d0a5e0ed42c394cf199648fc1318408830f0d8c6138145197210540c38da8882b04f4294852f25de22a43b1857b0a9a1e8407a91a90b8a18c423e4363984e14b429783f106c634846d4436387e2061e294852f271905161b181f30402099c0c38145027a36d464181e9144a12ec8d08d5c828b05141358da8828b099c2de8c37082a12f413385bd186e1054368852b1a2205148d08d56828b16f461b8175115200c404287711e1204f409081448da30fc402a8d5c8a57099c2de8c37082a468460d4415882a34446138205040207cc0fd8d1b1b22307ca2f438b823e04841c584331b31145663b8c7908663242270c5610d0504f609e826709c205046d18515038e320a28ac5151b6a0c3c65c451f98aa0a8c6d7451589c205043808da289c314540a08da309c2147c07cc0f91906071462a451f861234f2270c4e119711456139813c89c3099c09e44bda3423452238c021051d04f609e8259840a08040f981fb1a3504f6238826b08e236a48e98c37060e1454a5e8ccb027a35048d08d6d07e612143fd877504b20cec25e84e1186514562388c3705da0c1c8e98da90a5a14ac28a8d0d1a1246849138d6d04d2147c619451588e230dc17682ff0a29147e60f88728a2b08fc19d81411b4614543808cf48a2b16643998201066e19941718013231911c60a08da308e21b4428a8cc506024bd228ac4710da20c1417e8d490282071c6d1447186761ccc1008515066e11c412f94bc8a2b147c6418303197111c619d851508e205046d187010da31b44662830718c51b4618183051929145619d8733040208fc19b85150a3f0cec0a08da32066071c6788c9d05d2329228acdb5060a32e2270c031010a326c49944bd9a5632540ba8c3288e311c425e8c6d05fa31c225ec3030612343a238cca118c60bfc652438d867e2cfa0f4c205040207cc0fd81e8871714b42958cfb1a1235e2164c2fb2a1107a668d8c2702ea320a0eccc210b0e4a94a054141903614a423881411619065e1a18b4a8283140c1c581d90a5614b41648d09028214a4238881b17c6229429781e9239235140cb8297054212f42708d33071a336225ec52b0a5a342469b8cdb071b0d9c05982c705110e2e0a0850319c10b260a085030e5a1c94164870486c74af42c791d2859314ac296917b0a0607640a085290a5611c440d8be3059207a60f483631b7a33ac660829d19310d8e6a282a3032d0b2628181d9028214a4295847110362f8c29791c91a8a065c15082c909c234dc67f81c305ee31f2164cd3319f6070c17b8c7883d3317461d8c4f052e138461f41d983e607ec9b58d750399050629484711036229428181f303f614ac2978cef0282076497d8b6f070a07a433186ff039e371c48641e98a52261c16481e916950b2639d872d04021c943998339125623820f4c52916de0e1416886ff19e907660a081d91b362294163850303e607ec37f92d1260207420ecc1410a0607cc0fd86ff039d065e65784e1196505062948471103622940a08b8b067614a4399834b123a2f9a0a0c52908e2206c2958be30e5a1c942818709032e050453183810a5a2f8428f873303d2078c0ec815d16960e245c58b6f07321b441b141e98a5211c440d852b17c61cb439285030e1207a40cbc19707122dba0f4c81b0a5211c439687250a061c241c088a5171607a410882cb140107a61c585290a5e2f4c28f83990fd64e840f482c91569050639687250a061c241c085290a5611c440d8be3131226142978bd30a5a2f84452851f02b6360c1c48b8b16de0e2c10683490da2065c1c68ab50f2a) (ReplayFast.packedGroup 6 0xa6414f8f8c9b334264759829920690f0e01083c29b2301ec7914d89970a49c45ec4951a06a25447d64d858d3e16ea6c1d05729423bb24aec90312b935fe1c981fa8e1f1c3c150870f052e40fa6abcd571bed01fe019807e9af301bc0b283ee9a97352c7be47ab8b461eac64b4d73a08e0a5c15090009aaf355c7034d6fa0623eac14b909e918323047be4d6d8abe0fba6b5c29705463a5a6b4cd691bd20a6c6f64d69852e0a846fe4d659d163a6414c829f1f25255e73789571d7d3576743829b1d59355e1498e229aab531482c4d53a06e0a4c84f4d4ba00e0a4c8094d498bfa0a2a6a3cb0d18e62ba2148c3a7052135162fe820092a743cc4a98ff09a830a7c75c4d3d85420a8c7564d379ce60a747c84d33851a155c8cd499b93360a342ab919b001e004c0b84d2f9a5e0a9414c90369a5f427c14e9030998b3244462829d14c1330e574927116190db6661839506de0db46624cc3872a0a2c39985fd1985236e1ca88da9a5737cc1518dd49a4338f48a88ff129e244b246dc16f11b6473a68fd4ef1a3e0a747c24d1f9cc60a5c7434d1ba18e1b2c7d64d1785160a242ab91b89a2b140c9194d1186de31641c985b118b20db40c34d0f9be229841518c9098b30a2c144855f28b12ee63a78706968b2d1452e8a33068a290a5b4c69702e12ab65dc8aad17762de49348b68968b31641a1834f168917565228b8f0baa2e1a686cb7906c22eea1a3d3a9068e52a45224347868e4e92684c0bb27c134161b382e10ace36e267fc4cd040133ee300857099ef16243084cf586d207ea358c7410d61161e2c1858728fa3ffa2d5c58b0dd216aa679c0b508bd163e2c792bc99e3162437c86ed0b550f660ba83d899d710c489c4ce58e621c8c3624cdb8e52336a5b7cb6f0e6533862f988f286df17f41b74cdb8c021a8266cc12f0a55332e37193d4986706f4619499b8032266a662c1fb19870c9c1004cc183621ae43c3800f019d32f607c83ee86df0dbc1454cb98cd64832659c289051600442ab918c996315542e34caf81f20fb2656c6690d0615543524cab8aaa4af2501c21903991bbe37786d7140621f2652c3630b8d30be61782e292631bbc4984ca19f6a3e5c17d8f00992332446e883f91db5327607c83e8993715849064c99836a21f260fcfb3183e3cea64ac74d0b6532467648ed307ee373a154c1d5055132265ce8b850a0e2e7a641c4b7103531f640d84bb223d0e36579838d149d1b762f886dd0ae131e6963869f0ae125a64b48bb085af44648549077222a0b5c80c494da6f62534a1e8ff298ef0fdc76c4c71809a44fa637c463247d31b610789ba98c7005c2e5467b8d5219ea4d6c9ad1c79317e75c8eb1086e3ad262ec4b109763baa62ac4bd2419313e7268e5b095e3942498c6fb04010d1e49883469897520c7ae4c479c9a39642198e4e868f0d1c59a4c3f842e073261ecc3d096e12e48584c3da15612ec8664c3b897612e488943eb8b620faa350c6a10d3a15c261cc2af0ac60e5c141836d119e07ea61bce411c0a0a5c6fa4c33998e033c0b886b88bf717ec1004c27a322153a60fc2f720cd307635a86bb0401306e7f78fcd07e63f5a60bcdf31fde0fe47e64c0d8ece329c1fc8df897cb17d42b8499b804205c2294c529037206b44cd4bbf86da02ec7cf4b6f86da07ea5a6cef31ca612ec7674b498dda1be41004b1596660d045c04b05a41e3e7a269c06f09a52b4e05b80f29583085c0e54a9188a64712532cd550291298689891031c5a0fcc71848c59bfe29844628e0094c30fcc1fa8e04944f1b4c2b8499792061b0a02fc05f132e4342508ceef28b63b3a16bc6a90aee0b5a4d9c5bb11a926c61728330935f1a6436149ad82ea3da24d5ce0302ea3c6a4d4c74d0e0d269e0fb81ef039d2696394871f0d8526860df81b303f52676027913e933705c40fd4997a1c20fe470e4995842e46c24c9d0a1061e3cc24c8c45f08f5262e2c98610931306742e349858af2330a4c1c3071f89260654f8a11069e2ac24bfc6b9019d25f648281fa92f704ac015410f821e04140fd45818b0239d42ba8e728b0315ec2c08ef892f308640ce81cc92eb2354382496b919e47c24b4c341167d259e1a2886c8347068c27e496586060c1c7f9496395de289c1a18ad28f3f1e7c77d4961861e43d2295c52b05c525064a089611dba0a548284961852e0a8c74644f789ee0b4a36dc6db09fd25761c983ad0401255e1508953853e3bc24a6d37b061e252617b908a928f0bdc1819062928339a46568fda927b3e3c738829d1fed24e6362869305c5134e26991ee923f05ec0c0891f03561052499c0bd085924c61a1834f169924ae1c19270924f07bc94f4923872a058c0fd43a5874a249c781491f802a1ae4475491da446282c0c44913840203e482f490d81da0b0a480c2b7184501b6036806903f5239609b866f18dd238e1fc83cc91c301741fb81750062021246dc37103f522fe26f84a69153160c92748a580420542451c1ab03f5216e6a382f919e5206e40d885b1ec612d47a5485b895212ac7aa481b9ec23dba3fec0bb03f51e861ab818c885710ac21485fb09f91e56a658df281f303e449e45b181f216c22f6c0f90bd90a9e07c82a68f1703e4a96478781f24f722f7c0f90bdd1dc607c94b88edf03e4560476b81f24f2239ec0f928611cee07c94088e67)) (q (ReplayFast.packedGroup 6 0x2a227a1cf4324e252727a1caa104fa2d6a6efc91b1aa535be6a7926727d535760e9936b0e19120e2418e0f1d25354e70785df0c6236c2241c4631c1e1ffc190891b090519f65c594bb17cd120e2ef8e0f07e218c433e8d531ade0b1c241936b177217f436c828a8907377c7d48d5d054a120c75b4e0f8bbe09e402682cb1e86033c00c8e0f23ca15547a54fab90da2bcc1a78a2a9513084c29a884f0efa4ae49978aa314260d245444f9b869629f2707d3b515b538067078f9b087a38027d4d0cf215e40346ae8daa9e87177c13c804d07e226161658631019e02d44c24e0fa15e432c21890ba930b431470a900b2152431c85b80350b4610cc4c24d6fa13a383c8499009006a36aa241c3bd0906261269ecd3d1e8635ba7d3d0c51c2a0fe48544fa3a41217127cdd0ab086e4292757d0af2156110c75749198cd6127a060c0c111e624627caca0b03193e4e3ab93f489a3134462a4f8fa0923dba7c6c12f05c53c7e7718f8c9e373c7c78d4f8d9cee1022656ccad040135e66bc84089f0b134c22f496f852a25ba7c0c1c306f224820ffc22f1e5907c60f881ff031d3dfe0f791fa9efb16b46574f77a4b606327bac28505853dce316919f01e253ca7b7d3b507ce4ee42da83369ed34bfc6d14f639052512c1614f6192da4e6c3d680c727953b3e1518ece9e9b18b47a64f5d8d2e0fb26d8ce15218a42a41fc9449201643147598db121513afe21991349d273a4c75f9059053243ca75fc2a5053a40ea749ce931de20a6c75f4e039c7a375414e8e029e634014812829d1d0135567988d5505420a5c81d4f319e623fc27accdf307ee3f5a63bcc771ba93d3607882c298df31bc2044f4b8812118c1f74e77840216c435246a18d420cca013ce77004e3e52040c03501013d0e14d82a11f013ab6088899c9bbf15e42bf90ce9abb00d401f8dde9aa73abc84982a5215d35062fc85fd04b134be6978d5d1d7134f66a98fb28cfb19f47568d411f6519f67568d3d2ad119de33e85450ced3cf62c888a10d053cee2d18cdc9e73251c79b4f358576518a47ac8f50c6d3cc67c6829b1f793cb635982609e470e1c9194f218c364b021bec13306f93c7e8ce8fbd06023fca4c9c9931f553c6e7d690990616432278cc12f05c93ab67568fab0546427a625d4ab0742510c603495792ae2f0a4b9c97318960bdc187902e9e1343fc1eb90189df73d347af84a91ec93be614f8ef895ff410487d495798e62dea4a9caff15f22b9c5428b03013a2bea11bc953046e255a77ad2771f953b9647382c2936736744d94edfa8f63f3276dcb3f17522e940d38b629ccb3f9c78684b31fe508de15282369acb39946b248b991720c2c178907a91733f5417a8f9a874b22e41d24ec99cb63f02762c62d29093b065c28bd912562db275ecf9f058539360fa8e4c9d6307040da81fa9d57070c1bc47278e6a1c9c3604e9f837a06c40fd4dff872a04bc9724cdb8e62336a63ec2e528a21b42097c12f1bfd206e03d81508cdf31f440d84b90cdd3a6e34c86c09cf31cd439386c298973dfc7ca499fa2e6267c73c84311d61311e79c8fb105ee41921e8cc47189610ec2208f4884a7094c1e84e9996020d8457345e9a77a159c2f444f789ee37d274ad47f0cca35fe099812f1afe0b82748c74d0d853636a2886688bf717dc2fd449d893a3632747cb1918e62bb2746c34f1d793a2e3748e709d131a041304e878bfa17e460e4e85872a1a642f74e79a2e63aba033c453274e019a384c74d0e1139d628d81d29ce31ca438f86c09cd712a48a34e698c36528a731cab317b62e145a3820314bd39862c886f11cbf17bc3084e5b9cb60c241788f2a9cb741cc17b8f42806f00e401b8e6e9c9f393c72d8fcf0872399a72dc431086a39c2727ce6b1f9210fc7f04e4d83da072a720c20f27bd080e106820292130de448446c7842e1b1a66cc1ff19b126663a28998924b0de449249158c5a24521f0c5cf07c10b2625d82c89c73059c941424399fa090a71ac4031d21076e03781da9c6713ac2ab842d0042156425249558132024404f801500550d8e11f83628aa30ea44aa4245844a09121d5c5510755080e30d820290730e2441c411b871e046a458c7431161037610980dc9c63146ca7e4e2f842e5402714c2f9204d388e184830b1e793886889911909723d3267dc2cb002a33ea70ec30b05ea3e8a70bc335289a234a641c37911d62b02337c4ad190644420d0c66f03423b8247ed44d11f9384e1a68ba29c1b0d2c1a48a6c94bb0d2452e4b15962a0cf4a354e0786960d0459a438d871a38167028a2b067a28e2702c34306922b5a519d353067a0d245194197832e298a5a8c34316a1380621990b89bff04cc0fd4dfd86f223ba6fdd0911e823ef417b906e9bef2874a138aca99f7237c67d4dd9841e29126e9cdf71ba610cc6ec4df7888210d471a4c7da23e31f4887881a9beb12f43b74de98d2e1b22089c113020e07ea63ccc79040110a63a7870a817b02f42144de7819603340154de58cd22c426f1c6d917713776395870a87371d141cd436380ca0d8a6e8c3950d320a9c6c988b30dd21a0446f8c949b7b06c40874c99a38a32626dac2951bf936be73882991f1d265e14f82931d29192e25189348c1f183c306864b0c92240c4cb86e50bd936a681e8ec1052a3efa6d1d4e11b463a4c1498e6e9b47) (q (ReplayFast.packedGroup 6 0x39ae18b83589c574aa41d28afc9bb700d401f8dda9c3b3c8457a4e119aae31fa707cb0f13ae2ba44318b0c9c0f1a445654d8d9b1a1a0a36dd2111a16158436d4e0595da48ec58c4e0383ee07bc0e5445b88b610221bad23b16f50ce6452815111a604ac19c42d386460c941ba82d303f5167e7dd8e9d1afe10d42cf82f920d903be07580ee9a4b17bca75820091d31c8c474472d825e1cb2547c36116523494547493f8e4224fa6c2d4df19dd0f961f28d848787127c90683c309f1380630d928a99473f9c2578ff290b7216c6514df782fa07ea2cfc59f1d8d377e0dd81af03f536c68848aee9ab30c241858f54914b00444524cffa43213b467f8d58973b2e745528b5f10322e426caca2515da216458c4c7f882631fa6bfcfb720d60be486e466d8cda4c4a6b4caf315ae2a3c51582031651357628583611bed35166a2850b0a0a2e221bac1fb06ea3c622c2c8b70b0a15ec8914d598cd648426abcb212b112c5e58b8507160d2c866ab84b51641355e73591188a1314245858505161930ce61994aa9aa728c451f8a4d034e292a6a2d329171529c651c8a771482069c5384d258c36539a669cf4d08f531fe5ec8bdb170a218c4fe4c63a2ea1e5c19c45098a1614245914c5d83a2066c4754b5396860b8c0af81888f2f074c90091d68ab72d4c2ad439187221e5a619d25f0c6d304e24f945112312d5e8df895a96a738747fc82f121190bd65a98b5705ea54625abd08b05e23fca5a9d0f520de0be47de47358e521cc439a8c78926717cc4994b459afe0b8a590c4ab221929b62d88570944721b4511834f15d526165418aab069a283a3c3c1b712fd17760df81b30f0d11c60d6921c87732c8400f421f9e8629b41dc903e83e317f41b984710e5905060f88141043e26142ee4a89838e48aa4c2cf2f0319177613c821f8bba07c60f8821f0ca230ca10fc1f10282085c90e821f2a2624da10fcc1303e305043288b45029e087c4c28279058e4af49b5855503e2071c1e381ad06de085c16580152382063c5448b5711e631fc66241f1968a19440a0874f130a09e495e855526d60b1c10f8d5d0e0e06bc36c8d4903e22d5a10fc1c50386087c38641f187e2085c0f89477238232bc6a24b33966626bc1a5833d16a5313e1b08bd8986733f413c4c138ca24db413c4b57842e45c45448328968b06340a04b15962a313a599c9af16720d045d14b1598ba3b3476b4a89a38207c420480f91e9529b67a190389487016c2d18fa294671ff44368af3068a2b5a4f1c9fb13aa0d2c4f549af90da2bb41a28ad0830f116c0c3497191aa1c1a4b4c0f903f602dc01547fd92d20cf41a58b568c87233c9094329962a0ca230fcb8f1c0e2ba21b5c0b70ff90ca64368acd068a2b9a0a0c64d0281090e5368a49069628920a0c65102820ca412183f126aa119c321424382822a24194846d04850ca61948a890ca20504165836b08ce187a361ca611922110c2208e2a8c3f0fc43618a110c3e031c4f146c387e20d1c30fcf8f1da10dae0a08a8908da2972194c65104f228cc0a08651059609e4638832915120dac6a28f9300bd0dae23383f11f1e2b6a194ca890ca205043ab846d04f229744d88d75135d090e44d89b0843f35d413c40298052087c19441418c3e090c5a281410ea625c4235869902ce1b0c1b58d9484872d140a082430a9d22f69388e04848705045a2824304f208f40078a43047a003c45e462194c2231414b8df08c3f050431086990ea625c45a2861e8c4319343108243168a05046928681231a003c0a08b45117a290e4d88cd31da21a547ae4a339aea153a4d8d3531466290c19f8b3284872d140a089b104850dae1b586450b6526c634c89710ea6187e361846b02ce3654307c61f0a59090e0a082cb002a318c31089b10486183a4d8c621168a05043a982cb0c62304c4d88db09827318c3108b4502821d4c35382cb0c62304c6d88d75009a41146194c638c9a18846318b4502821d4c16582c7136245b46118d2e9363331c0268d75019e411473c8019016a05c44d88e0098c72d140a086a70596005431886211826183c6928d751b61304e6098d588c432d1413c461f8596005430f862118c534964d28bb8982701946098f3b1a4930ce06780191865065e0cb8b8a8c871d4c66991f51da21a5c32148bd917a334c34a8f4a9a8b231414d8a6099e735a46ab4b458bba050252ecddf28da29744364a59815e33ca48bc91707ad200e9b88d451b71050632681408bbf29645be448393f60d3c4de41418bbe09ac0a08ed11aa62a242418adb1ede114c190891a8283354c54485df09060b2c3188b45058e09ac18b8a5506424e7423b8c230896114c7018f310b46325c3d6918f100621840a08f089bbf52345c04d539bbe177c026826b09060b2c76880cf0032383c9da8d529c1f2b6c5444ddf8bbe0134544848305962d149da864508ee033c00c80b5015e117c6a9c3ed0aaa4792544c64d130b177c13586311b62177c1358fa7130900a685680291c2126c60df86b8930b177c135804d1309177e3288278890719342ef8e0f0906377c6a98a8908c61914329827915b60e541c486ef078e08f49b5866900264edc4d84a89858e354c6ef84630a060b2c54c8a891d6b3eac75a8f9b149d3ad61a6834917613abe7578eb5087e11048654eb59d7210f475a4a89818e) (ReplayFast.packedGroup 6 0x2284381845b059a1d341ab835326ba096c708847b0e621a5c7a6851b123224d44528b43035e2c124cac64d08b60d4c133851d11421c0c281833b1afe3a3a22dc64d26ba09cc707845b06a2487c04888a10df21bb44ca445b8c9a383c04886f926660cec326835901221bb41398409059a383c9ae825b114211ec22c84531e9a116c1ee8b4909f22efc193849f03f6355c0de8c7e9aff0bd45a18960917322e46bf46a598321a947304c6d842631b2295c59528b90c2e185852a8f0f012c3c34a6d8bde29b2711c9d318e6276a708c73d0c5a11ea707c70301212016402879a9c1738fc70582f91be536be7798ea305f239ba5f8c5210a4a149c5f8436386c609526d4cf3115e5365687885a32021357657487ef161935161608ad292bb17842a745d38ba62572314d3091305094e315825280cf0ffc03343e58c520f92074c0e91ee912760b4849c922b03c448a497b846225ea5f2c22f17c925de00a82cb12ed26261c9898892bb1d4c4ae4c99836232622d5c6f50b551bbe37686ee921716444854c899a8a3222669c6150c2e1e7265eccbd1d8d2fb679a81f094cf299c5f5885917d932f682182951f8930f64c18b4320d11b7636e931285e30bc46d78da88967395477b84b31dd12c8ea6e8dec962f24140e84af7849a0b0a56bd3db159307f49884a8f84b63d341664a239e6a08021bec2e306fa0b8250dceb51d9a5674511499f8256267a4d7d1632161267e5a1866d05bd265e57b89968beb467c16641a58bea069495842e7998e4b4417341f183e208024cbd1e908124d2c65e4995881211ec22c83dd1ced216e2fa92b128523e340d2413385c60b8409992028a8f092416641e98ea2145c2a3412984b63402048c8a101224db409481c5009624fca9f913f28024b444ca81e9243247cc0d581b70096033c057892310b61cfa284c509162e2c6242dd1d70096033c05781b7038a2a3c2ad817d16c2216c4514995812204a4222c04b198e0542094c091198e4db4450812903d2085c0509555088a15ac17192fb241a20568bf873f8e7e142457089af1c091cfe39f8c9d102a24ae1b08ae316462c7c0d38ad6902b21b4519834512562b2239fc9af1d1d15ae1a88f16888b0e944c1820986a20b8a094d2af01224ad4048936d02520e94166886d25f635ec66388a10c0636541048935094a146c0cf81ce841321b46ca9443018608240f781bf11d219bc16184a504b60924a008adb0816383c61e839d14362bca094c091198e4db406188a10c060b8c172839525a21b649808829227e04a415d82b90b26162404c827906760c8c192851f13420804104821b0e7e25844368e0f1b2a19bca48940108160e745798b291896539c3f58717102a1e8c22284b5088d0e76285942f0a750246048839d029a053c10b88a1002a028416680ed0c964bec2b5917511d20744363819b04963af22b5c091073a053c0a680ed072e371c67e81e9042e22841f886030a0606bc28d86f70dd6377c4ca892302fa05845478f1f10da3d0c2de856b1465192e8eb8b4302c61daa1cece03012239343b58ac103363e7c10b81e913ce334c16642f1932e36a2131c59f05e2393a048d2af059a192c450826306760d64139825b04e20e748b38f630aaa164c23d8091133d286e1b083a11456276c3f387eb018e1e343bf957721ad267e7c59211113238421cec3971b8e0e746ef80f108f50e761ac839702d60c9c0b7873d1d8a1022131c2cd0c9633f409c88a104c6459c8ba88e9127e4f6c5a18adb25f641a4707886d133e08fc50d8d951aba2bcc5158ad707060e724cfc2c31ec647fc2c9899e84c7192c67e88a107e2371c28d921904c5387612493b484c73c6c43682631b2a246c54c80c70631192e701864b0b2a095c7b182cc8c97192c1ac864b03a61474701898310da2b6c1668d951c3a02947b14e1d872e228412e824d04be0afc39e86a51c3a164c30885f31321387679984cd0811192e325833b072a074c28e85031cea380c45082cd04b63d8c2c98e1d05761cf419286a3074a127c49a8e8e9c3b074c28e8cd28c97074c28e8e4d1c06260c43682cd1b2a092419893b51ec6164c3254dcd895e534a547c217002a41a44c191d702562d0c0a7819d124603bc23d4a0d941a21b24c9ca8f1506387457949839326373471189831e05388e18082ff1e29264e4c9830d9c463ed41868f009e8712841314f3f812e3cee047802a8e6b1c8439a4f318426274a1efc3fd08bd0246048824f02d60f7a797d2711765373618182fd060a3d1a2b5cdcd109a2214a538ad90ad62bd2131cfad219242a413190bc9e13095413c4ee78e42525a6bccd79031d3b6e2018f769daf100413c4a0d930a0d3c5064ecd95ea0d3c5164eb9825e0b7a4b0c961125250fc7864e539ca63bcc2598ee69d3b501c26a4a8794422b3c5748a8704062c3a4b0cf4112c23ef2592cedb173d2a365928af115aa28a41018a8c9323264423f4e7986d2073264ecadd15e22b2c0d38aee95770fec96e4ab99eca453c259914080e731748b3807293230fec4c8495992b2435245bc01327fd16162c288b71faa15dc7e8448d9e7e0c3c86e430b87260b7a178c30b05e21232392c72503952a768728c9c952b2a5454e8abb034e2ae2035c0b700d603ca50dcac9143645845714c5d86f2317471746af8e861aba67fc66b19fd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x174479680890f12417ca2b8cb5018105860d1807302c2175c2e880e71d99068e03981610bae039c1bc80e30212053c13982cb1bbe257c67089a882c3039c04380e300e6042413582c50596214c3258ec5046d039e04380e300e60b2c0e380e7260a565c04382cb01ce01cc07193050dfe1744084821d04e6026c23891b11efa053c0fd826b058a11d4982816124d61894117801681cf0874039808704e6026c238810923623df4071814f011207ec49181c7271609ac16282cb01ce4ccc99c84690cce1c7cab5956319e2355c0d1842710fa1142073c2730596026c10e82c504d605349c58381038e042423889230112039c0a78ce502c311d4443845f184649aa073c8531cea48346ab8b332a1e3812043c0e300e6053c139826b05962244443823700e609cc04d9171043a47042f08465058a0b2c0438b110cc25144656408780e609ac13980e327160fc42f0846f043a026c8e09171038e0b2c0a78891110e1e242ec814d058a05cc07a838905be49ac117828918461b6c92180870e7d038e039809b1d8d01ce04d807281c32dec5b583830b0d02060a683e280e704440b08239141608e40b0821d010201cc08480e10112063c8e083ed09a61b2427040e1843a05f43b581fb035a0874162835704ce1ccc1b88d6480e7020411c814d029e0384039878922e20874162936b04f2171c27085b70d91038616581f701c2038c07280e71efe23bc641855d0ade521c3418e8b1839020611c8161043a514c16286292732020404491c104f232ac1f640818c5208e40a7814d02120874162945302c205f413385650ed607ec399808092430bd474c4081843a06b462e8059033e4b7c0b982cb01ea2a44040921911423592040cd5715c251dc0408afc8c53058411c810900e618a42a7821d23821e2404482c528a60b2c49082791c5a171c9088c191aae3b445998eaf176924862a7945312424af2314c2cb28a6153c10e82c5011239d48e092af0c5124860528ed1065118a60e3854f25f624843148ed11cb5248695e8cfd0ab248442a78cb31d4a2b84662951a80e705340a7821d02fa096c2b281fb035a01ca2b2c1c71bfa377a11cc7a10ac901fe11c807e8acb08740c4816325024d2c0b08921078a15645a98c55255e08740c4818d124a058c1338e2f0e021592490c21d0312249471782cb25020634133870107020cec9a581611242146423484a1277224d47688586924338bc0c4816325024d2c38083890a363ae440ac94d0e7d1c1e391872b0e0d05860b0821d08ca2054490854f24aa35e420485b50d9124861ab8160902b1e840b046a586ce3ae21f1cf811146070c6fe4161843a05848e08465058a0f8c0a786a504f248fc8b884090f1232c2352c465043a468475e43e39daa05861a8821d08de11940b0817d02220424162825b04ce377c3b581fb0e663ae40d6819f238a0f8c1fd807287c7087462e805907e205cc16580f508120f8c685873f01021a946b240819aae098c570808082c311942378351043a0b2c9a581892502057c4928161234204441628e2f0e021bec6f68edf0acb08740c48925269625341c4881482c308740c4892502c24d2c2328409132e3b8c0ed8565124224c471742fb931e0f4425d82fa9947328c7e64ec784e6063272ad42920361cca443c8871d8d199e9088667267a38b2658c21d234232c48cc4dd38dce09625e2c5b107d9161e5e28b7b1dd2161a2b0c56106d24cd25e1c17d1ca9021e0c88321010d26566e989948d634524358437586ea2f0a656c6f519592f065a38bdd068a2e122c3d26d178106462c3819097b7165c1e44bd58ace475a228cbb5179e2f6c5ea845117b93c0e37d92629e0316544144ef7920e32141fc8d369dd32ed43048bc49c1319bc7044edf98aa514465c44e18aaa1382766c37911aa1c22712ce2500bd395602b88f29c4b231414c8c9086e30b2c79e40bb81760dc46498f189c1321f46c44ded825e39525acc2930542412a040cb59117237b404082f91c4937b645c80811c112d667db80811bd92b6619e834b16b1259e4b38ad89d93171c13c4081806a4d0c0404ceb887a33aa043cedf010e382a763c58919c13b160d28da29d7b063413592bd0aaa35e2752c26b196651dc1948d2e9ceb2d0c2ac92bd1c59396e1948e989cab3e34a28830a998b33141944deb9be2231414a8c9089e3396c6f58ec8817b13c405e4d6d85120a2c00c8d6c8d4b22843524cb1996209e2727cd37120e0fdc4a04e2d8ac215642f18f089c4f338c13c479f852a0a5c3cf4e118af615dc2ba8ffe92df2bd46398b28927b3a944b7893c8c77170c31d4d6b854a39ca670c6111052338269bcf831a6e35ac7c1472f8e5e1c1a636c8b518d935fe45a8d7f041627d26e7c28b1ac90bee17d848e9aff22d46368a4e98ff0a5c81c439184160e42536c43d08663d6a4cace2d1c4e10ec6e742a9a5ba0aa227cc1bf12fd116e138845a87870f0c6c2445b8c9a0054139935d08b6164437886e509f21ad433f8a6d081113e622d864d1e79116e139845b132a31fc27c84611ce2364c4598d570d2e0f0a27ccc7f132a193422d8273081239c46c988b31aae1a5c24f84f908a611ea63fd2af132a193422d82cd0e9a09cc9ae825b067610247938e711b2616c43848697239a0b0c9c483891af631fa582c5091d1d265628e89950c9a) (ReplayFast.packedGroup 6 0x8642ca81fb00ae1cf479a8da280af156445283a525f6015a1d2c32d1685015e2ca8f9f1b45001e28d92af0e061b8410c807301ea164c2ca85910b1215742ac857303ee07e40d7819b033a066408a80570056129449a8ae11e3251dc71583a524822c145128aed0686001a370c64d0b261b8422d81448ddb084c8be46e18b2216242a7864d0b2616542ac92af08fe11ec04886ed0df21b8413c840926ba0b3412583dd04923c7a370c5910b12153c32692af08fe02441c4847b0dc209743afcf730599199e13986668dd7425484b909b26ce424a370c3ff08fd1b6e0be8e4c84073c6417280210405019611f8065045a3a2235fc64719ed1ade2d98b6889db13b46fa463b8c76169a333c25f0281198642781e324c9196632c811f14c918a61068687069e1e8a2fec20b00fa1d141a7951d266d176647382cc8b6f17cc87e45a59ed208da2cfc2df05c200846494587a5d2288a2b7ce471cb20a5c7214215842a2e2c1068a62842b08546ec45659716298c1a48b0c8ac3310464f8295199d0fa61f491568ab70d0c1a48ace8a5342a465f8fac8a3b45e486144d38e463772246d35b1c4d11d6a348d8c87d30fa4a15911688a3461c07e43e9887e10f477843e78b5a0ff43c241d9896e10f40ec43cd897a1d7a1b8c201064a1e2a131c22f119e0a3c14680ed0ed5087e12b8140840701840794145a55e11fa070d47714220a7c60b405f9b962c8c14f8db480b3099c02c82d307d20b2c22883cd02220864162860306a60cec03988a118321d3491b8b4310b64bec0848dc701c2030402f84651bae33bc0a281af0e7a339c34b873a828b22e403982cb0ab6098c7318b6108e9017e30182cb0e9a48dc60c88a11686086442d8dc701c2030497d8073028a06bc37588a519ce55c439d869712260dc402f859f1559051697d874d246e086430181d11266098c5568371043d038697d874d246e0b2c234846f028a14741f38c1301c239b457040e18596017c10180e10ab622e423ac4b519790f3616582d307d2114437c954300b20b4c03983530799030603982cb01822a1c6b48507151911462eb86b70d7e397a1f4c27305a60fa473889a8884f099c6b243e985a601640e383e39ce23e721e6cce7021214a21b8c07305960e1c1c28b63153628fc7348b6486db01cc165899300df01bc515820d15e50b4e13992af00b20b4c67e82cb18322284088833b00e60d641b882c50432096c08483cd1bbe371c37b86eb02d60c8c1938d2506da3b4449043cd927e318a1b8c07306b24abc02c82d30596044438186f90dda04241628117035a0e240fd8327169234947fe8dd708aa119493184131da22ab2169c26705a50db603983591a020222169c11100b201cc10c82c5114a0b4c088805900e60b14452926b07120a22169c10906b2359405d8291851a0a242fe93cc848f17f41464239a2ea4804399405984e60162110c71727ed07a621b910482c312347db400782c20f347cc80071f8905860b08fb6834b15542ac8c2e82c3403ca678e1a80b301641338109058a044408b821d1b450306165823912dd01be107821514390166088805900de099c16588a10e0654540cf8bbf06d2020e4a685091b0501be02c860304ce0b2c110846f08d201bc4508c190ea207a41628dd70222096c084808305a60e9468081a512a60f9c93e8e2481070b2c0f48c1911420884301807310b62d141ac83a5028a254c1f3927d1bd501be02c87030df251c202cc267022208dc04180c100b2045c08882c50212099c1fd838124d6308c5b7806f03ea1bec7818e09099e1282037c3fb08ca0b2c1b78b6f0b6201bc0ed80890402133c2fc8e9c81830164041811702220b14084826702c21d340608e4882c3020c08b8111058a042412d8267048e058422c926b16de0db40fa86fb039905869358b6f02c24ee2123c07306b1030622c926b06de2dbc269820080b3020c08b8111058a099c07a846f08d249d40608755028a34441f483e727722a7469b800f0aaa38448cd8058818311a42378083022e0b14084825b00e603041ac4059920e015c77b8c99190a241402c93d28183030468083e72772158454e421d9c9a1ccc726851e8107020c0888267046d02ee19180ba82c334040b780bb817607ea041c2670222045c162810904b6020c0b0821d129905860b0821d86462dbc935416181ea0582101c07305962b9c57c8a1f16062bec106892c81830b2c3a88323025e31f416e8cf481070e04133811122b2045c1628109067601cc16580f506b21a9c10180830d4a2dbc10e81f5039a140c06082390c12357211cc073059635a46398a1d1506083c31c40839c9e250469b8083120d080e03983590d4e456416580f508de11a43aa8ded043a08e46878ae715f22a1450f8b03159a1824101423980e60d643aa846f0d821a5c935899b16dd08767838ca71bf2506c041c5a100ba020c7088c5082c334840b08c691eb20a8c63b41a397a6353c55a4161a2b2348493594cd184605841518f7b1f423fcc7868fd71fbe196408f80a90bce0a420b0ce811baa533c73740e78d2e364a071cbf51a9e2b1a060caf50fde2ca204dc705245626ca044c4650b4902062d1824680e7052c10e8073019a02040714087835a37da039c0e3029a053c039827304be026c16282cb0212021c073837902c2162c37092fb260a)) (q (ReplayFast.packedGroup 6 0x3fba3f7c43b22b6468473944f78c8a11fa0fcc1f909ed008e01189248bf307dc4a945a98bf216a220ac14b082908be11787ee8f0f052c3c344d183da134248fc14b123d14560a58514840b052c10249218ea2263a333c7311241108e13a866681131cc404440eb81d6108a313cd7f0a6231b2034c0691a8903a631380e8933f0b2c2a048a38296228a392c72503a1266e4038c4a8673232419c4969845e25a227bc1eb09ed13460fe84d087af2d5c1eb4997870a4a224c9c0171f39263e36b92f8931b0dac14646618cc24c5a4c2c379042e2c5a4b8c3570a9d12ce25989711ed612b47754971895612e472849519e1e254478a84ad1fd5254625584b91e151506003882889b72c9c13c40578c9217842c4944b1052254402b82c5122a4c4456b81ef0e42150202bc64909b60b3412f8951276a09ac2c48649105222842008109022e04446ff8da307021bfc38180571b11254613585e10c92162441489710df21bc404882c512a125c64b886490bc209ac2c4882912a30b340398111068e25424b8c25f0c9217842c4944b10520b1448a82c303de150623d854112bf1bf4707493b80e611fa47cc2fd197d0a667398f9105323b0a467c2171275021e10b8086919b23343a1874516f923365e5874b170122e610992a30f45229e9a795a48f43010c085953e897b4e1c275856710ce12940df84bc86bf01341af45539142331c2a9477585961cda375c0b5002a010c03088cf13411b3e021953e8ba7114c114458f80ba4e7c9b244a3a24e38dc1fb914280c3523c0308063134111160fb81ef0399020e01580f9119a4ecc041416b82d60cc21bbc377135e43321bbc377217e12bc8554377a2c612ac853407b84ce4af42ab8377036e052c222924900f511161bb9393036e06ac059814b009605341d6437784d2099c02580cf016a052c3c381fd198e4dac0e281c3036e4af42ac858f2342153c22294db238231541bb8057191a2b8459986ea803b1fc43fd87f3231e1dd400e437fa596134c1304355a56a116a16cd17f255e2ea20cac6cf05aa06520a4c4b7007e05248f083c085530aa42514287842e01cc00a8097011e05fc758893a84ef085c0398015158244f479f91e8839f4c0c97040b1842e01cc00a81cf03a647a4058819900863cea0c5c21705b2062c13b82d90f42062c16c81fd11f2085c1aa819d00e605fc132895f19ca0a1c1bf82c3114e3362143c09505b223e40bf895f117233940c581fd042e01cc00a88cf18720a1c2e982cc917305fc03988ed11724c4a47cc18b05b21af423ec2750319062e10b82d906ae062c0c683550a9e47d40fe847d11f20e2447648f980e622e223ec19d12e10e4e503923313e10b661ab92d1042e0e4c0ce814d029e0eb416c80b3050e0e2498e43ad80e6005423e88f885b305340ce8073002a071c16c83ad06ee24e40e281c7029e05340ce8393042e01cc00a80ed05061c9447c493980e60b321bbc19d133e0dda16cc14f029a06741c9821700e6005416c9171124601b407680ef15a609948fa9312875b1d4c1d6837b206624e21d6c3ad23e925e615b827892e33a541bf496f8282468413c41ff8ca235040ff84590b530aec2d4495383ea07e45b7412182424e7a4a1c69723221b024a0c94105460a8473d4941a0260a7c74149338be6262a492c57111ce03a235bc7310e521c8400780130d6d248639083250615177639b85dc922317c4513490580420044141890c915312ec45443d986060f6247bd2fb1af522e6021913e916b1a64748421f84d2099c10f489184ce09a412b91a1028110560d581b70829061e0de81871d3d221e7708d00848309042d3485388a61022420ca0d130a0d2c1a48a16869f3afc8a6424384860d3c7068e12869f21b41a78aec8fdf239ca3a472f8e1a377c8b5872e8f8b0de43a685d10bae25c23d1c0ff2b4a35fa1d0c8b507411e7633f89108f2f1c8447b41619ab205822aec55d13191e2e00a80130036331c49d47858ed6331c172476f8db24fe23b5ce7903a51cf652f8bb517ba27f42fe8b848e73274c9f789ba8e4f21b45d1814314a51b862af8557165625d22d0ccc702e11586a958a6d1e9e10dc7a4455da3aa2d648268293054210c482944ff8a4a148c5ef44db88de0b3224cc24b0599113e16682bd857a09e206dc70501b6041a115c22b059a095c772441190820f021d2c9d906b10e5e1c18ade85a70a3c144855f0bf20e5c1304107934a1c1206dc6d50da62442060c7310e7223a473084d28117048401885a123762084669879d0f36126420880db089d02260fe8f848107136c26b87210e5213fc3b74057a41a355a003c057000e1b8410c85930b2a16442ac92af0112074c4a181cd12f22efc0fb819f1e32020a044d2af00ae001c370821900e616542c885890ab2180c04481f503f2067c08a81ad127e364c16982c50f2e41a419a8adb0181022602b80070dc2086403985910b12074437c83a50112022c74d82d3020e3642045c07306b2364c34b80590116041c39d40898dc201cc0038057043207441d283890ab2475c2c985950b2216242a7821900e615542ae91cf021204540fd816b04f202246718ed114ba02922aec2190aaa04541628ec8874b16542c88589072a1c9c3e28adb06b2158202bc1110dc1001e37081110dc204243708073000e5454452814b0e06) (ReplayFast.packedGroup 6 0x1a9c136880d1a262174183867686e712ec173c4352a76470c6e142c9a35e0f4a016c1110c9a00b4061860304531c6c29181dd03ce1c4c29092af2802300c8e58a08805b19341b98db30be615b411493910f425504a9f88690c2200b402688a10ae6146c95782cd1e9a092412d82e70592357c7928c7519f212e432c42c99b6628dc33c867519160b2468346799b6614846538c151816304433c8af28ceb148c29083f910e61fdc3f9885d108646a428886750d52348a51bc4b50976321a47bc3f307a50dce98082c7255e35ec4cf8ab311ee28dc1b3837316852ace4cf8144895b19342564a8b8c9a150251bc71b0a4607740f387130a422f8c504889d180524762bf8c64902b149c292805d07ea0f5220bc433082d1e2e4a68e04864f0cbc193814083d333ac0f49116869f0d3c88946db8a424abc5c5464b80e60b2c51d9287071912b608881448397192c1e28557234600448d084ad141649f421681cb255e085c0398e4b09ee24c4044891c8397085c0e5924d26363592325c4ad23421e2c0a6814f24b649549c58dc7038e06bc2ab85590f2e48648f9864b23ae1b6c0768dce8db71e5c95782170e5e248c36d8d9320d21cfa325c14f029a4bec968864b016e098a3c5c0a123d22b041c482172502554c0b18c3b095a1c04aaa91a1255e209440a44ad8f16468410b8a3714160f14aa4927d095a535251bca371516014c7174a8ba34246648c8859307f61c341c48d9d0aae4abc0398a8b08f60b1c552c28b24d52a2e3c58073002a03bc22f814724d51e2e10b8073029a1e2a51bc0a1244512b62ab8559033a129498d84ac944b269c4a84a15842251524bfc21700e6554c047809712fe242213bcac1033609da4ecc95918360a8414993fc92fb01cc00a814f02f625f24a8c073002a0254046897c92830b1c12a4783954a4abc561878324e124b6162820c867b24b451b833d144924b61a4834315a1195e5a88a68841b25044a88ac31566195c0398a15041a0b2c562892d08d22ada4a8d2710cad250632b8783870e2a2a32bc2c51549022e107815b0d0e1d04a06878324a22134424805d110a205c0ad8687041e1e0c41687412646391445d92510cae1704018808b27e116ee4a08e5c82974b2c2dd814a9293005416688e71b810afe15f82cc91ab15bc14e82a31df9234625982cc85f3328417c89491ed50be617c88d0896718ac57b40a384ba028a256c95109660a5415184ac8957276455c8f6b09563d7a256cf1d20b612b482a40a3999a028a0a5c14b11a9263e0a5898e897b052c25e41ff829607fa041c14b010531560a594149037052c40d43ad82960eb2143c14b050d1bae0a586ea810f052c043437f82960dfa030c14b00c1061e0a581868bbb052c2ee436b82960daa628c14b198113b60a584ec8227052c08942038296080a2c3c14b0b0d08e60a58238843b052c10e437182960dc25e2c14b178902ee0a580ba879b052c1e64475829611d2625c14b1b191a960a586a49883052c6e94c3b82963ae227cc14b09f12fb60a58bec83e3052c0f8485b8296216a392c14b0e4930e60a58cfe985f052c6ef472d82961cb248cc14b123126860a589a092ff052c4bf4969829625a2268c14b09a130760a58e76982f052c65c4c1382963c625fac14b1a8104be0a5812e97bf052c7584bcb82963a1a5dfc14b1d3d17ee0a585fa96f7052c6fa4b4982962d225b7c14b18f12dae0a58dbc9263052c49845ab829616aa5b4c14b195d0fae0a583ea96b3052c6524b5782963072036c14b00d9244e0a58912821f052c08740f9829603e22d8c14b0b6117b60a585ec854f052c15345ef829617ba3b8c14b0ee11cee0a5873a8e67052c39944a182961282368c14b0da11ae60a586b88cd7052c3354669829619a22e3c14b0b8d15360a5854c8a5f052c297438b82960e2a136c14b04d909860a5826084b3052c12c4201829608020fdc14b03f52d0e28d870901212c8e06c88b8962f43c470f90d51b2a337254ec4b715392c1617583031e552bf61828f6a95f7082c95549e7842e279a56fc14b042e1ae44844ad3829607dc15c8e5493ff34ac71e422193fe170c11040598296027c02c4a3594420cf451a455b8ab655ba4bec14b042e25f2484c21712112b369cc8f89247d2ab60a58de4953b12d47b54a9b9d96115428b8e4a951b001c302475f821619340a29557255e097496883ff0ebe11ea543c14b00b129b62f98a65800e18424c6c14b13190ba617e82e905fe3bfa52fd24b1f59294e3398a278d121aba015c08d012a00aa511c579259d287e56d807313a1285e50b82a105263c7250bcf1305363bf23d7c7af299128362299168940f0fe46d549d9957212e425691469367388461d84b7229d26be0cc84f52afa45ba302c5f30c0925ce3fc86091a4d1ef61508f10843b380c10e47af8f5e0a8463f479fa2da26540ba83d0804f25cc3cf802711960a743de498f98461ccc6a49457011208021d1c0c70746075a1cac3950d460e2a46ac57111aa17bc38545e99c66466400880130bd124964bc828c8b3744dc21d8eef0b36249415081c921e1249689b84372295166e89b8433086e166c88d91a11fe9166e89b84330b363f4489b843308763b4c0e490d9124a31c48d949538a365242492c43308760444769459b8b3644da3f7d3591f120b8a2cdc7ef0b36))) (q (q (ReplayFast.packedGroup 6 0xf041da8c53004a148c290851b17c611040168c8f028e33a4968870117f62dd46a1954f06ba551a1e9c5270a4614845f9851b1c96149c290852317e6067c1368c5314060f4a136c41904da500220cc5230a424abc136802d17c50ede1e08c53086a10fc6c0402d8782314c21a8441087e361c0168d8084db0edc13684118ea24cca1dbc26d076e0fcc208826d076e0fcc22984190c7e148496e8b4a8833114c22b845504da0edc1f9863f02720f041da80250a4210649a884f309ea03ac2108987097a121434b82592872011424d44bd8a42261c31f802525b6153439a858b0937214c7688bba890b14845f380250ce20774389878f14c51066229826d076e0fcc09c863f004a19c429181dd0e26148426a883109ae561439481f509fa30143c78a7687cf135477384d6876f00942f986f10b220edc331921126a21bfc279837916de237ca2543b7804a1bc41368d85076e118c2db43b7878200941368d8508aa0edc1f385f30b221bfc372837916dd0f9e292852109362f1a1dbc02508ce16da136c0250832115422983b708c212ec012853d0cd235c413683e71b4d0ede01283c118a6149429084850832114c1db8025186a04e41e08c530ce2077438985211062561437e8dad0882298c5a5878f17cd106662983c10a4e14849578bd3088212ec01243b7804a30d41db8f890a4e148c2928bef0a322fc21dbc025186a0f04291852508a6318420c849b0a2e13fc1db8bf6893714942908be1076e2fe220cc025186a114c63083c118a6149424d8419176d12ee37e8dac8937009461a845318c20f0462985250a421184242cbe108331bf42208dac8823149c2908bd287e70f046298441087e36da1f3cb1115363102136cc53078200ec1f9826c87b716bc11686472a4217cc3ce43d38ada11ea10dc519033e086c0e643c19ab6314c1e083d318a60a7c69d43d3a34232da1e0d1a1196e0a8c6d683738dfe0092173c3d306e630b2091c65b0246126a164c4b9040101861f982c9090900b637e8025804a314c01680612326013c6d99319234646841fd85271902369c6128cb705ce35c2016c11100590dce29385252a6100b603d802d1b5a32dc150826f838634ea030cd5b04de0184aa68db284df018413783c1006a00b46d983e71b4109be03085230a42357c137883f0a2109be0308d5f0a461484288802d1ace00946228373108a21fc137807b038612f2137cdb3237600b46b380611abe10446a883c10a4e148c2908c7504de35342298beb12422fa2137c5270a4a01743cd83db1ac61524446830f060e32a41378d12882310dca9a43c19ab601846d9954d0782018401684111852106464381c30e19106601680611b6e0dcc01f84190d9e3602208c02d1b66104401f83e688230f041b98411008232dc03d8c80882300b46d983e787ce36b21b9c411022200941b9441180c2009420884ba897b34b465443e78b060f9a208c0351b66553420844bb82223112208c1111b66160c012802d18b6315c1f3c43d08221432030cd5b078236cc0308c25006a071464084bb07ce482c4548d8f0fe213ac8dd91c9102a114c6b843e787e20fd41fc8d7107ce369a25ac035007e302a1f3c45307ce02f4725853f01f101861e0810d096a0fc4030891f097a12ee0168db31b5a32046be803f0976106225ec10d0dd64abc22b8e4a896b0f046d984b50976071464044b5805a36b41e08db3038a320401f920b0832363c257c4bd1af9106620b91c328050f060128c5285cf1e9420c40259b66164c012803b088221c46c784b5004a36cc2c9857d08820b9c1e084af1af90f0601d857d08820f043fb88430b123682257c52309d62f5a012c593004a12ba25ac0251b6612d4320954d0dbe282c6af46418b2600946d98641095f356c02a84ae8c8312ec64082a5038e34ea31fc5250a422f822f2c5270a4a501225acdb3004a12d4aa58a0b1ab5164e0168dac8b13110c2864025805a36b401285891ab610046d34589804a36cc2be85251ab60fec2018d71184a19ec68e8267095f0a8c65b402587e200b401d84af004a36b46b8826d85922472012c26d07e236cc2c18641005a149c2918521004a55346d68d7d09d611045e8846117c50096257803b07e200b46d980250fe246ec2c484411b7e35dc203881518611626290857708c22f622bbc527179d12be13683f11b66160c32084af005a36cc29385232a9a36b46be84eb0882114c5e844af9b66160c320803b005a149c29180250fee36b46be8843088214342298da109d62f42136c3f11b6600ec9058d8e805b00b4629826d095e17cc532856d8a4e1484165846308da2f4c0638a04895f36cc2578d5b0b0609b41f886411af912be2c9826d095e18146be44af88020fec1f88d710b264dfc2938525095e0f4c1ea805d185912be400880b015a2a2c66f4373822a3022136c37324fa00b46d9826d1ab6160caa682e718a509b66d9802d24fa0dcc1368d5b1ae2314c2c1864107ea0fcc61282751b4d09b693e8d5b1b6600b41368373095e314a25cc63f289512be2c1800705ce12bc6c78c810c9a512c37b8c3886e72a346be426d951a35f46d9802d151a49f4629826d0aee0dcc6ad44398a46148421c850e84db314c25c826d1af912e625d8d5a84db09b42c182e684db02a46b186470b12149c29186bf289617942f89563083e) (ReplayFast.packedGroup 6 0xdfc4c2808d0ba2094413c40e984ca01966cd801703561d347a883790d021ca4398869712061a5435992cb0d32496c0d781bb00ca339c39d81fd15a6219c3004065837606bc039814d029e0eb400c92930e4a09e412a82c712f2180444c842508f1005e0d583790e9a35d400b81c525961c2c36a879d0d91005e00b825d002e06ac08883790d02097c005844f059a151c15f8499049a0dfc03289a10d2e06342d0401784c606ac1bc8017022219fc340874d04f21acc15382cd0f3a239c36a85fb0c01005e131867f0d0203a41bc8017021647ac057879d00162342074c10b0abe1b548f586cf01d233ec1664263835635d49b48db9056e02cc5fa91eb04f106ae131826d03562f2c6dc41ab8d7a002c08886b506f219fc340874d059a252447381ab134d09b613383570d6a09961bc8681114a0b4c6aa426384ce0d5c35a83790d02098c0e988a505a63592131c26706f219fc34086e716ae239ca2b8d6484b3486cac68a24800300041c8422980022c7210dc0010f25046e000811a840b00043b441ff8dea1ba410041e99c9a1c049db41e7842e0dac13141dd84b22ab20d5c6e70401061e4bd8e1683071b649d740db8e9a036a0b6d3b7042e06240e681f712a104fe3398ef51ed60c24912401d80b6168c00e412d8db250b2091ca890f2d018e03192e6815b3c5c0b1804309f1020e71089b3153a3d92033c95527090186000815d071e213442488330ed24f3c348400b85961a0400a867f11be1d4c00586b50a5a200c5ab86e90c9a47946aa402d82fa060c451402583d20d3a005d1f50d0219fc3a982cb002a237c10086950b6619340058cfb24ae0b2c367873712820502005c69505962674059873723d6491c0a040038362061a000c2290002000c1fe802d001612b46d6400b8002000c2d680250b16002c13581ff196e0a5c66f400b8002000c1fe83b50b5a00942c584230bc500060008d70800700046b8806100ce077401682290016369c68e8cb71b1e0f6464081231b1e34741ec8c8107f212a4001400b83ba32dc01280670452020c6d38da107f2002a041c0611a3a08a4033802d1b4e0fe40418cbf060602b2041c02d086210f46be85d31b590186114806703ba00b46d38cb700c2363c0b68c81010612a409140839b1e05b464083f9000501860168025027e320402592d5025a07149ab806102ca060c0d580150d7254fc041413f87f2009409f84b71b42002e132800b097504fe43988e30fe20bdc8c78d0303aa239418b8c971991019e03382711849019e68e8c250452369c2bc81dd005a32dc03388110f4e308409f80ad85fa09bc6404067805a00046b88067015a35f20eec0251aea00b20b6c4b12a7221ca033c0b500cd04361fd8e7c80c304b40258eab035606dc6f388ef02da07ea005cc4d2386105a002c41525cd000e2bc8035077e1fcc8d487f710861fc4410802d01861c6c29181dd03ce1c4c292852100061254249800b0a9230ac0e181c50b8a22748e5850f054234fa001c02d009604440e1953f1a6a0a8410d4001800a363c012800300c208141e78ed10452043413685030dfa09940008dac84db018411484b5000608141e78ed105ce46ec3f8826d0af20efc1e98c8084db000c6d3410d805a012c9ab802526a2198c90883cf005a01cc96d80150e421ca434f81c3038a06ac485870a80c301840168043000a363c640810d123e4d5a030c229000600140168d8f1b4e23dc0308801096e202c13280ad815a555c66f4229840a356a001c0250452000c324858b0972306437282592a41000e0018dac8453000c6d68003005a030c012864904da1bf437282290a4e148c290846508de49ec5f9426d8b6e0092001c275040a356c6128003000215fc40a91bb0fe221ac21e80051b1e099601684af1b41000e1028d5b07ea3092000c5270a4a15fc21984170006462c1ea87f10001086e01681110186365c3268228840b00942cb915b00590016016802526fa356c0168005096212a46408123838a3682002c0050fe246ec10d40058a46149413295370246125424980050a8a0efc1f883f5005a32046128d030096081420a897a84cb208c8d3821b902a179447b8c25199209946d3402d804a314c1e0826d06e60eec6b8802d190212c4a9b80611046209c6d391a70fee20542f28879184a33246d6840707b500b60128373043600b429f83b71b1d0eee0128373043600b429f83b71b1e0094016837308a6086c277853d0a7e02f407c83eb0dfa0fc413683c118a632046d6844107750ede27588670799086e62983c10842110401683b708ce11a410d43b7876e15da10dcc5307820fcc2108441005a0edc1b9852308f21154229821b07ce4d3439e8bd70eaa1a5c24e87708437314c1e08421088200b4136821b09fd0fce1db8373005a0094293846108da16dc1f98bce884336b401680250de24cca1dbc3c1076e0f4e25b8da0876f09b464043739afa0dcc1db8c532a762034421826d0782314c6d08c81096e10e21b9c373005a09b410d4373805a314c1e085270a4635f421a8bd108ce118423491fc805b0f4c13680250ce21c6429181dd03ce1c4c2928521005a074c9db838106e60fcc5f18be1033e50cc62a8a6314021b6c1cf87eb0efe2bec5dd91ad17ce19f45b8437384da00b41b981d2805b009437e802c8833194c100402d84da)) (q (ReplayFast.packedGroup 6 0xb445241ef8ca207bc2318775046107be3ba875303de002c36042319f4a002c1d8422f8bf628320f7c7290d2e2f120f4d3630a9d001648f8004806700cc6f041af86062bf209ec32f03f504ce12586c6825f0194368802102a204ba085c1110215044e6b98d4a8217042c332932500e6042c162811306b20c8c59581171319044e13380f91ac9042e07c86650d6a1d341a982e3026600845f640f98dfe19941b481130216005c58884e103d2006c04f8409022e042423280f91b4a07ea085c1130cca165c08581af05c5042e33286830d320d4c08586c882271ba437f86f502261a040f485b3027a07bc117811124d508be34c835304d61b220f7c1130d021bd437481e90b661994118824c827b19941b3813d004208ba089c11303d30e249b741138cca0da437f81e903fe0c94196832b25ee162c2cc801b022609e20f4c6ff0036045437a81e9059616ac1628073059619941b4868308ea165c7688a5d014a0c8c62a41e983d21164a3941e98e021bd437f86e90cca08c43518f8925ba07fc09b8ee10b621b84252863d08ba07a416582c50c5d07a637f801a83772e9c5d98a51115e2bd20d7c0132321042e2f08b1080371994033838905ca331c03383890216199417280210e02202437a80170462006c370842e8037019c1c48d9b0cca1c043b581ef10120b94010810b112e47fc17081ff06560b0c16686f50dd20dc4009801b0462233c11e801708c622dc97b858b04f1042e033866507120b9417080210dea1ba4957810b064a0dc42c38645034b2a3c23d410b8cca019c1c482e5198e042a0a8c2b90511042e03383891b36199438082e50026006c11888cf047a1bd400b866505ca008400982310dc24644147887d1236347a033c6650216155c2cc806705ca00841478cc71ac9019e085855725a206740dd815100ce005c085835905b64abc313827104b60cec2cc85970b16155c2b98665059e19c490681e904a2266c3f387c9035e0e1c0d290eb062251dc70f90f121aa404401e84b1003a0efa0d7c1af10d907a696882c703d1094695783590646189c19d86d925a2094497980bb046e06dc4d082552212292c5778b9b02863bea12ac7271df62e8a128cba5149e2e7c5d78bb129162bca0a8c25102a106964cd946f0349094600b806706b20b6c33284a528024b449c482a8834b0e1c189415180ce005c7c4835880cf067436c92d1021616642cb858b0aae005c33281bb02a2069412e8251050651e42aa8e39276a25549068067014a2974121895918360a848a24251a5a207a69c78236834b25e413c82cd034a1d3c19581dd8c8a08020a8c12b02a2229402289248377085c92489231d2906be0d78a2b15e618a458f41af86c236c20d5c0d71171042e00b92f680471bc437285910592197c2c88022814f4abc08885f508f5008e34180178d02005c37286ff06f2008c30689030bd9008e3a680170dca008c0ee86ff06f21a045ab8de90cfe080434a9297280245ec2d98be506fa4b4437e92af014e4db495a810b0a122d8487590d521c6144c837410ba1de3fb41499056814f080434a8be503a633f46d14023802e1a04a254017814e005c0118267071201940d54023802e029c1c480650e62008c364826b24d5029e01180170e021ba41c086810e9a4abc0ff81dd16ae16cc34b8695021607cc05391a104d208f4007801319a206bc44c8bc51da226c428e8374835f21f405e851d1b11029e01180170e021ba45ab868103fe1d340ee810b03e616cc1c48381255e06bc053938110fa02f468d40a784f2529448180a70c0106be00b838923fe06ae011926a82171a5c3a685b307124abc95e81b9035a38c40858073029a053c1d6801512064a4c2a6827916b20a141638601084a11ea085c0e90d2e1cec433869711921cec48181fd0c020ae439940e9801e006400d83ad19cd008e00b867f0d02042c07481ff0d2a06ac12e802323d506ae00b874d0dd21a0433f810b01d207745ab82c503fe0abc2b18903038635d40c68979057a18045df86b72a7d042e00b81b1037a35d4374874d035607745ab85b300162d64166810b04f106ae33f8681022200540dd40e9855e158c47340bd917a55ba049c01120fd019615d9456802f1d3400b876f25a24bec36c80651aea02cc0df91eb1e6a07745ab82010b6609e434a8e9505822622032c74d1ea2005c97d94910cfe1fbc0c592d10db20de434092af00ca40cc6b08ce724b63254478804511f616a47718e4a80cb005c33f819d0db20de434092af278601945ab88fb11be11ea032c017033a4f0c3a692fb0cfe1dbc36c83790d020954364869928fe004c8c68236802f1d347a883790cfe1a0435392af0356005c03281d31c0607a428186e701d2024c05e82551bd21b24128917b0d32468412b821f045647fc1908b1715c206bcab242558d6614bc2ec8c4084a31b2413c86991aca029e4bc80a6817b005c1348236812706ac3a6801700ca07a40e980e91c063d441bc8219278644f40cd92c9012607a433f82191826557c0cd86e70a061a0495782c50512094439889030d66180405e8a9108ca552476889b12aca255a128c74d0d9208042f088fb1c9506be2ad85652ade3c8c51040e99c06254449b4065a6d6005c0d583790cfe1a043a6806501d201cc0a781af0dce0804126c8e70377237c16641af86f2) (q (ReplayFast.packedGroup 6 0x36e1a1801f1451032e19d810f01e2032c61e896315962bb400f8af081971654780822a817b0cec0328017019a22d451d92af071a004c03f86270e9a41141c08389281a49c44248c89106e520405e833f165e2cec59c89df167902f66a98a4880274abc19d807f0c4e019400b80cd1d221a4c2e5874d208a22d428d917f280248dc0c180cb09024dd49088c1712660e040098cc7071a28ec59380bd281a49c4426883301b606bc3b38faf087e232a06dce0712c501fe032833b002e0334748869300fe26943a69045013e52940b3851b22fe50040cf80db09a231541e1416780ca1d3400b833b019a22d4748869304320b140c3807f208a4abc2328166830f0e24968885b0259059e1c681670a1232245b0927082cf28ec1c681670c061e5c1c092330c1255ba0b3c167246a065c592865714e20d0c5a78a9716aa206459841678c36186454a820c819b01fc2f0806480ff05140b580650ba2175c03f86990f6e0644130407f828a0b140c3816702d609ac03282750b7a03d400b92af147603340e4807f1f0e49aa066c33b01b6158c3da80cc80ff0cec957838d0702019400b85030392071c919937900fe55ba0c3c16702d616f41c4838100ca1d34957860310d233dca008e850bde0e3451d86850e8e18dc43a887710a21fb49f492fd141e29345188a1d147e186c38e416b80ca005c19d854e82cf019400b833b0a9e16f403280170e9a0cec95785d10bae1f143628ecd0c061a64281838d294e28ea087caeb148e0cfc59b40cd8c36192a065c01501b5019e448926a80cb4abc032862700ce0e041c48eb512362a6406380cb058e210495c877d0fd24bf4063862725721de43dc80d7035623fc388927316cd032e19d806700ca0e2456d82cd0a8e032c8bf94011dc247fc19983310e622b22065c06707024abc19d80651d6a49c456d891b1532031c06582cd1c3a033438188a10486127c6448d57256a3bb2066c06707024abc19d80651d6a49c456d891b1532031c06580cd00ce0e2419d806515b6151c19982cd27b607f40f68c130ab23b841c092af1d6a49c448d8a99018e032c1218c89021e355c8ad8eec821f07240e38e52819b019c1c48adb255e48ac09181c9030d032e1668e1d0a8e4abc31386710046006c19983310e6207f4988827b24e206ec304940d081a0ab2033c0cb06764abc032891b1d6a2b6c121850b02ce1c3426992cb00ce2cac9b08335019a07b40874167804624fc47493610ad203369ed8ad703da07f48ba85152b19032e19d891b00ca2a6406392af1d6a189c56d8503048614d4425884f10261df43d180fd2572034403a8841058e032c3018251284a2972065ce1d0492146c06581c5037e128406693111aaa35d438340cd857644fc638804f04f224d43798aac81973a4c11b8f8723420c82032cadb255e086475a82431236142c162806500462cac0668379021e032c749828d114a0872087c0231072227c1458d752afd0336595802306760b1412192af1d6a142c56d83890e0203e4145816b049e08b412b81671b05019619d82c51082090c9578eb51236142c56d80cd07020e24087851b03921c0c0e39233030e24c4032926b23423b2c190418784863ad4351869d093e24d48d0841b12ca1c9c56e8aef112a2bc2087c38907020b2c087922b0c06267c82b923304fa56845b2410f87120b1410c944d26c2059c0498289021e061c0288d82821f4edc19b82571b05033619d8243255e3ad448d850b04320b2c56d810f0e1a24fc41c88a126c203344d3958d18260cd2066c99f114a33f40c380cd05e1043e1bc833b058a090c56d851b0196043c9b081b3114a061c02885a483670864165924d227a393419a833705ca095c4508236821f1c8439886a30f2e24644cf8da3234233f449a40cb8366033406588d3021d093e19d8adb04320cc497281f50222073498383e882d7093c0b5416796d6059c6f3425180460242126c271150d092e328896e847b38641348c1e845f0f3c8cf4191845e097c08882cb04d6189422a8cf704e608f203fc1911fca45b44ca83d10f3e06bc03f423da6f218b4312873100e6251411e8321046e49ac68d834728420cca11ec8fb19c905c62288d3880171944005817103921934328821f8ea648ac36041ef9062198ca0941718ca205c4005854e82e309c411e821f06ae226c32682c70ca207bc3a982cb0812013c4a18737198e05c42ee800b0e1908f610f822fa55e392a10fc89b0c9a0b1c0f787530596188c52c8267198e0c2c1488d54840f013c8c98c2681e71d1450a402d87f6194c079821f005903ce165873708c6283405a91c5045e157c0ed83ef099a10ac16385dc805b0b1c1fd82cb0462116c3228737005a11b4231823d01e6081c1c081c9177e076c125420787f608c4329823d0596331c22d8d5505224da49c78667040d08f6059823107f61914016846d047a16d4165845b1aaa0e040e4824b83fe020c0128d88847b08c41fd82cb08b61cdc016846307fe07bc1f7955506b202cc057816f177e3552118c46307f60ffc0a0923f046202bc05982c7159a133c5df864d043e3552118c46307f60ffc0a0923f07fa490416580cf009a19143268653058e2b3407984cd099e2efc10084bf1aa900b623183fb07fe0b2c025802d0282033c91f81b70d72133c1638acc805b012c16580cf015e) (ReplayFast.packedGroup 6 0xb2c02b40a786a6029a127c035140d090e38f8262807700ec18641f983ee07e2098c131049d0086008802082a30e24121407f816e054200dc02300350106165807e8067010401941eb83d617e2136c1bd18a105fe0bf8bc284cb0e9c2c742638e5613b2083c74d020d036e06d898284c319bc496425585de0c1c77f42519ed6422c17682f8849f133c64d950a84874bec165801b1bc508c68eb87848403004c52292af06c2298a02ec69729b21d4c1f088b30d02237c100405b806e017402d4197971e29145c18d6f15410176163805d01423b540cb824b040f496c2aa821729b6171a02ed3191f29016e48d8000806f081c13f82310a9e49548d0803708060fec1f886a700b60004121805d049e0c0c20d405d9ece44ac8a88e3b00ba5334207424fa57644b41518ed884871e547f88fd71fde37cca668892846b0a3c7274231a6f255242a74021804202cc486422da5b22bca114cfdd1d1a28b41a58a7e82f705ec114422b84562a044f0886c84572a4c5418341155508a65a08af506822eca0bdcad912cd02f6ab7855b146900be05e8c431bde00bc7334063802e257201ec17b00c500e60398219103500de01c803d006d089634c88fc843b0fe42bf8c970f5625cc3d641d98eda1fc497580c70779059e761829905260a7c74b41479e82418418182ed1f31046e57f811b1df23fea08dc2a11ad504667a087bd1ee102ae11b8a8b1b4502a60098000814f178445a40a580e60b2c03f8000813b2c4c2e68b2880770c0417f8f6a800300ec0008e15013a471c8f58d1a813b000470a875f1d6600ec04e8fac807700041348e14800300ec00090c5014a541c00090c5007609ac85480a5095a431c7d68235054242640e181c91e6e430c0ec80cb128d029600090c504fe0004862826b014a08d485480a7216e029486380a9087a051c28d90c28153029486383f10002431401d826b1f5a02a429440a78002431405290c707e200ec1358fad014e42a42198529046a02a615090990386032c79c40a7800209fc86240a58002431401d864910d20ff4053403b80763eb47598d1b013b0a5454590348077000413590c4800300ec86380012016029404e82571f5a02a40558e7d215208d4150890101660adc1449099216e070c1b384331e6e251c29440ab8002402c12b803b1a3502a6000900b04ae027401d80a507f242a473e8d1a813b00ec86385bd045201d4000900b04ae3eb404e84090d9600ec4ce8234813b3eb411490c705463acc1188235056e0b3201dc03b00024742040c02d081100ee01d805b8c9a045c93e403b8b7a3eb405290a907f22a2c302864d206a42dc01d8529052a0a4c75990990222154c0e186ff05f100ee326843508623acc0b390c2800316f403a823f04f2020400090c70c9a00ec854811700a900ee05480810002431c9b68eb30c9a016c68c8579086a00ec9e990c301ea02740a240a987e20fe402a90a8810342dc05280810c0a431a040d0b7047e16f403a80811d660d7c13c40018bce0002040d0b70186180c10e90a92892349c3f8918f12da0a741578c232069000611685bd047e01d413c822b075215d42d1805b044a4684854803507f2349ca338cdd06b6281c3f880f5041618d48c7808112da056406b87bf01523acc000807b01563cdc08d87588153462c0548497023236ea116c5bd047e01d413c822b075215d42d182250f321fe469391a1215108ae21d8eb3086608ac85441198caa01741d391bb23161d641d593652a5e046485e84c5117d08ae052915a8453044475990c5013e38541f882cb01ea015c8638575045242a4a2482a327e647447d642298596015c863821d854646847d6420d835a06e40fd41bf8082376a01fc03f007a4f8a0ddc8d50ade3c4c14a8f1c83670c3c0d790c8826b04d4a1a41a585be19b417140658c2211ec2f9919e80af027c232805707fa019436481b30a563e92032c1170222001c30885f3013a104c957809d022e027c23280070972015c1fe81a500e6267c0328d98834b0e0437f8b49036633f40418d8880af027c08b8409000e18442f98117013a015c0888412822f46842a092af022e069408b898b0be222847fe8e35000e2a1c5ab8682822f100471a8ffd12664abc0dd8e351dae22847fe92af0c0601cc232811702120b1410686ff169225740df8dc7129a01bc4368a1b06d9083695a85411b4506fe1958b448377113c4c841b384f20b140c8409d836611944cf80730a064abc30182190376001c38186fd0dee306425c8379246e1b744ae8065058a04245bd939700e63b044968b9d18e6299c5fe809d17f506ee0d9809f0dfa2a1a0d9d2af08f61bf44af80070c2212e42f9895d08b6264407882cc832f02843c44191a47e1334566418786720d620c1c8c7118105ae4be890882cf072408884ad0dfa153c04840c9864e0d8a01dc0a92a521fec3bb80c90fe2462c8c78579007610fc2d1805b140e4fcc64b8f5719ba0d6c3a080f702b21a2430d822909c617ac20e410f816a013c2a540db86ce0be2066cd0903f5032e1b38db90166159c0a881bd182502f601d803500823722009c0130ca205aa009c01300ca01fc16692af0676189c00b80cd1d221a4c34289a50e9a411445a838d14761d1c05e89a90e12180c281959d0a6e213441980cb24660cf41c3896301b6286456a815b282d))))) (q (q (q (ReplayFast.packedGroup 6 0x45e5d0816b17424abc08b416d84ce06ea0b5c3491635053e0108ed4822f0d845fe409f8c9a045c04f814f08fd059e54f8361155d053e011824c829b168c511409f800e027c0a7875128960534234815f858a312a0a7c24d013f053c04f8829151e11e20a7d27d022f045c04f414d8dca2d5a0a2c02111d904fe0138144826b1d343e2890e804f005c328864d043e005c3a6864d025a002c1638891004e07044d48d491ac9009e326864511224abc1638e4b0a06005c3a6812d001619444c78d930a9e039c738869502461e5c19d827106e206d45b48027075e3bdc8d183c50022155c11a40eb81d62552098d2af170a04c4627413387c2005c7ce4131802604c45da80a101da008410b856b178104c6957813104022e146278349160d04c609883f1127504c60988133026a4abc5ec413586ae002c5c28021031607cc5708d1482672e145ee92af17b227341a58b0682632e1416589fd040201f42fe8bdd058e1e0c41d877f03ae2db40988b4706864abc62741318ca20d4c34c860e812f0084717408f811e025c0b540bf8042555205bc0b7017e117a077c47f09ee1062070c01306c1036e30c874725c503060109552813f116c02bc057013e2a1c16586e50dfe1bf40608b571e7902d60958021260d02ce17c8251060a0952043c68f04890136059858680774abc57992af009a01d404380c300e627d401080b5059e036c1348271130600ec1c48b631dc20b643d495930fb9036e05a8073003502d6957804d01422df4043807501c22ec401092fb04d209c413a825d16c648b459f87fd05a2311c17c8f970b86008c5d7823d058e0a5c9b49028809b021c05a827b255e03845d88217004215ac59f8689018601cc5798a33009a09cc13380db25f62d8c8ff936905a20e14a0082c717522ebca21899706ca1c743ec8633110a3caca0c86ac81b72bcc05981d51a0a006c0678b9f009e04fa026d2af01c2085c010856b010e02d40598a3315e62ec459f868900e60054909864302be05940268ba501de4beca3f80da81df2bcc5b1838501dd02d60109281016903be5b18af302ba08b43e887cd106a1f5c26392e109020b6205ad2d1255e038410b80210ad628cc5798b3f1762021c5b182d101de04c405a86b92802054c5d4838527764cac3d440efa55e085c010856b167e2bcc5b182d1187603bc043804d095a422481582971f4104c603980ce81df4abc0109555174a085c2b592af00423b540708a331762021c10b807315e62e7c1aa867325a22bcc59f8b63045a30ec1c282d10f9a422481587c7052e0c42076c021104903860108825010e002c142408780424abc070838115e6021c41e87df01da062c5b180ef1752146ca1940ef8f524b84167923d167d03b695780ec810f4abc07080ef010e2ec2077d2af01c20e245b180ef173e00840f992af0a06146c5d4888328762e942408d9e820b00840f940efa55e0d5c076cbb1255e0384043c087171503869578af3255e2e2c03989f5018e0084560819f042e4abc0398b9f03962e7c0cd819f227a380c0e98b8b01c204d44d781a12592090c25085670ab21a6c17d85ed0c2103860e98b150dfa006c00b80e1165610b2070cebb07a20bcc754848f08663a82043d2af15e601cc4fa80c7255e01ec3808ef30ce62e7a03dc02102d9017ea998358809706dc010804b103607f40828786804305340a7807302e6008403d818502fa021c07781c5185e03b409881330dfa46d467e8585005e017c0b380e104b60b343e58631148504ce043807b026203bc0e28426826305340a7807b02fa03bc61780ed042e0dac123813081df021c03d817d042e01cc3c3920122ce07440cd818f02660b1c0778f9f01820b0a0c7c18f010e085c039807b02fa1e1c11c84268263021c03d817d030a0d440a6814f042e079c3998567033a2d4c1bd40ef810e01ec0be8357029a053c38684d31272096c59581e71219021e03d808700e600540d68217034e053c0a6817d12d204c407781c3255e392c1fd845b24d5069e0988073002a05340a7807b010e03bc0e1818500424abc1c4807f08ee10246e3926a831f193449c413184ce01ee010807b002e25c2074c5971db503465f39271171d02e610b818e81471934935407b829a053c957821700e6005403d80750142023401e88eb12fa1b1c1b580b901a203bc9689401014600044e88b33146608ac27d821302021df44278d390a6a14145d640a3811a09740508073014648b434e820280f745c403d8021029e085c039878901d2063c8e0800106522ccc098848d23463b42098c05511223b441f6813123fa13846ab413380e60054099407b842e47041f88021029a053c95780730f1203a40008b331466069c8d0825700f6136c95e936b1b8a15542ac82d71132483483a94c106422c8415292330c3d069e10b91c10f12008413c81a700420b1c1038c6e834f085c0c78f7f0f1203a48e08021029e01cc16689790966069c0e18d551e7a09ba0d3c073002a49ac4798933113100860a6814f255e085c03985bd0ca20a0c05085e129b609cc12f826b0f120eb47bf91c126e600044e88b33146605ec69495170c261864427890500420b0c42f80bf0c6e50041ef8603046e0e049388b9517262cdc5ae8505034d0a16957893a850701cc328814484df01cc0e1895d0121098e903800080af) (ReplayFast.packedGroup 6 0x28cc4e8822b0dda194c3be8043109e02cc69c886c807b0b2c00a864d007a06041b5898d1666040c2ab83c903cd015e002809c808f009c02382c700ae09ec0518001255e0b2c03a8a3313a208ac06b86ed0ef21df43dc884f26920aca02bc04700ad029672b82a31ee1028e12e80a924fe1c84916800b0086015e326800524d5010e10b8367025d002e134864d046e001695380a51122010c12e865101520b2c00a864d000a49fc916953f19b6167407c8005014a0974054864d0ca200040b1846b012a11cc44889d8800b4abc00282c70702000403a80c3059619340058a3313a208ac07e80d70ef21df407d87b90fd24bf44538711056605440514005814a2244165800501860004957807501ca015c0058a3313a205c443640e58596331c0d240a580860b2c89f40a384fa2d9a04ec269014501ce039813e812b02541638a9f15620d2c5424095814a4abc4668329013a058c31889770676035c072821101d201d4046809522fa1df43f4839f0702008456f896a81d30cec04e9171065103964668b7d042614ec427877d020201d405c40a58596278a04ed2af013a2e0416589eb14aa0b1c4c088ff0bbd027652a82c713020b2c24192af119a177c06381aa81274ed40b7802113cd022e010943280df00840c64059858e4e6202bc14705d23cdc18482f31f2d01560d98f3680a30d5c02a85e100a1015602880e90a9d0146028854f17b6165c1e5818c80a316341e4818d080a07a2020c15502ae1d9201cc051007204540fe4039802e19c401c92af00e60b2c028804107e2119402a8201042a266c3f587e3103a1ee41b08b0d17ce2f4c1c3862903a60b140f88ab480ab0144020867100ae0154165805100724abc0398a7b180e18a460080590001015e028804108ca00e4957805500ae18249368e01058a2af202bc05500a201042328039255e01cc1658609070e01bc04e405580a20d8401c405180e6004a020c00102164abc725820d04324bec08882c504ce0104390898f24d5010608892fb041a49ac0d0945703fd00e60888057255e0b2c02a8b8b03ae015c9578b9f0082042401c805117160834049404185964abc5d78b8b0c120444039804115e6293c0a1820d00aa3cdc1e88f531cb210fc7b68f8702d9015e039805701160802049c1c7035a3e1c0f9408b80ae01cc1658a510c122924285821f2469015e02b8aed0116142c574408b80ae01cc02092af1a8e0b2c57a92af0c120b141b64057841e083402a8073014a015c3a686990116086402080170212024c2818539109a1e340728e4102a607ec5ef870703f205ac1a98f3281cb04c430481288127083402b874d002e04b4084811100e6010410c808b041e01547ce870d0d9a1b5c1c080e5281a2134424878d0faa024c50182610cde064c9598b5e812704e40b5815302ed022e02b874d041a01cc1658041002e04240968b65070a022c28181170286494c0a9816b17be3d02045c20d00ae1d3400b812d02120444039804104320b2c0458bab014a1a6402a8f9d0e1a1b4c60980e5022e024c28283770b0e099c49e40e5802e36743a68b7a8117015c3a6820d0dae005c4974057814a0b2c02b8bb327d62134419808b17560b2c10c917f033e042424081fb265a05bc5d3408b8596015c5d993eb109220dc40b87d5109a22140398229014a022c5d388b1022d022e1658111021208640398229041a015408a816f0116147c2328b6516fe0e14944800104f6069c1338ef681174abc1658b991c960b2c5c68507258a4a74554821916ca039402c88db25a1015e116820f281a212440b87b9109a1f24052831700e603d4009820308ca015c5c7894f12962e0cace82c5032e2a8414d8297056a4a6418a808b0b91015e304805684074abc5bc84dd040508b61078073002608845c784dd058a2aaa052c073014a0d6451e8000814b04540528017150d015e1628056813b0274579421f8c360b14507420d813e0292101c2c502cd07ce02a81f283fb2a1c000415f8c1223d2094c2cb022e18e4496405980e601641ac810b0251034613d926a80af3c84ace8aa280ab09fc02a815f2342034402b805914bd015e02a805702be09fc08a80d1040607f415181111ddd07f602a815f022a034410681fd1c7d083602a83fb02be034407a820d29e244bc0fec6a903f9083602a815f00b2081e00081d5035d080e543826281a301540af827f00ae0fec8d080d103fb016400040d1a55e045416580f50676153c08881fd046e080c1c080d0840708dc30483811e5e301a0fed1531fe20c14690415f8b2e0154232801703fa1bd4165815e83fb4684088805500ae08da0f7c69703dd015602a82c50222468c1e2927d0022155c146926a83e7044419041f1a532172415a41e7a9860c641518ca2830723040c188c283af0fa4536841283ab008400941b98042358205dc12b06ce06e403f80bb05bd074e1cd87e7110a26620e8c651010106de25084aa836b0aec0f841a784e600040d38012819f013c06741ad822235920d3c273004211f20d0cd5526d208da0ceca171e8100fe01f8f04831f4b2c1c5416b841a1cba08bc11702d64abc09f8bfd17422ffc1b0834b1635045e0b5811714d6085c01092af17fa2e841b0927106760e041c180ed16e62ccc968924d02c63c5c1b593c48317008413b417d82ca46b20b5c07314d6)) (q (ReplayFast.packedGroup 6 0x54416e81b6826b2bac09a886d00f6072c50e8af327d6213444281810416017457a874115da22c4577819707ba017457a8181233e2ba420580c70c120e720e5caeb08c204d20d6cd29281a1c5c358413590da017457a818115ce04d403d8a1c826b170c3a0813510ee222ca9194ac826b1e043c88afb03c605e202ec07b255e0174575846303950176957844b1c96074c2ed807b011e005c02e80ef00263a2c0d681350389074e9578af300f6287443693eb10921ee407782c715ba52c454141cb845a2b9a03dd2af00f504160c08af115ea2ba457587c1102e21246c592af15e501ee0e98ae700f6041405880a10042020c0c6410580f6030c0108af30302140c040851b15ea2bc45768c6724b201d4426915d017e20cc1158aca80f7074c573818b00f600840c0808b0e022ba457680c703962d3203dc021020a111403d80968117146c04541d383a600540108075031908ae00f8aee83a72bcc11581d303022ba429d884f0efa03f40638180845b2bcc1158181143a477c427877d15f608ac0c08a1d23be21343c681e3002605e2115c743043e21b2066c22b002e153c073808f1b26027c915821f045a14fc23383c52346065c0f885570d6e03c4066422d804e0232115c0170a9e039c047846307f6096c0cb812387123dca073c0171ce23c9c2a7808f1b26027c915833b01ce0e043a692af025a048c28d826706e2246449a878a843f0fc409f421984ae49aa0d5c2c70119041e00b874d0e0a06ac08341358a06146c09a408f802e023c04f87970f8a364a09ace8f12563272047c01700ca04d203dc07b011d07ee4d5903483bb160c6e64133826604fa02ec5db00b902c601080b083b30194718412380ca048a096c0650259071632683c68073019401c4035806a0762056c1c501590616010897e80f70614143401587e20a14005c04300424a04957807b002a07245ef8267058e0774611836f00150776003926a802b02040108217158244f40cd8015004247a456041bf8ca6077203dc08100f5032eaca95a48123245410c4065a55e001a011c5c3294d001e011864d013e0234545800712ba024437c864d011a30640fd84b9114203d40cb806501e24c441ee8c1c815f0524057930d02cd0146680825b239d00fe0288408806706fc019803e8107027c0e48039255e0204133804b07020cec07a81f11d5a032c6dc821f01061e2a10fc017165502762cd9150807300e404e402b80722c8a00ac015005504ce00a8132827f00e409f405d802a0172032c03900c9086601c9372803700e400d40ad807202b2035c03900d5085600a8992841f00e42a3420d80720e4a101c03904d907fe01c844e83fb00e439c41fb802a24420fcc039074107ce01c8dc083e300e4547417f802a05fa0f4c0390c4d079e01c878683af00e471141d3807236a20dbc0150d4101a601c8068812300e404841b3807226420d8c0390e6d06b600a8dd0835700542e741a580722a620d0c01511a5065e01c82cc832700e44df418f8072271a0c0c03913a505c601c89d482db00e44ed416b807226d20b3c03913d1055e01c89e482a700e44dc4151802a15c20a5c0391395052601c89ce828f00e45024143807227ba097c039137904a601c89f0823f00e450041198072277208ac03913ad044e01c89c4822300e44e0410d807226da085c0391391042601c89ba820700e44fa40fb807227da07ac03908f5033e01c89ec815f00e450440a38072270a04dc03913e5005601c8014811318240984073804e01ca040c081058e0724448864d02a20682040c64d010210a436b818f111e1b64386874f09a619a416580150ca20b1c607889100360224138825b0096026c2cb810d0295026e328864d0c623f4c3d78cf3022655fc2ae824f023213c43878149023e423a044c081007a028c00040818102070c01e818d0151020604d86e90e9e09c495780af019e194404085b1036206f472589130006114c04440cf8c9a0b1c0a8936904e235d432880cf0c42009a067c27103a102be9be809b867619341c082cb078e48ac36986d70db222440e1827104b64abc0de81b10462026c06780af29aa00b4a0981b70f15026e16586510c9a0f1c0de86d30db208c49578cc70386224436b801507021d3c2ce8975013600b40138e4b181a0f94253866f1c09039633093ea812b4e7c423403182c600f405c402791220b1c957802701ca0254165803106c227e2018c027012a059c165802701ca0254018838102061fac3bf93c1018e3432074ce7f1ef20a8c80f403181ca19340188151070e0e5a018c0fb004e0254328864d0c6243c407a8d3d04e2012c12d8cf31e82044c01880e90af615d47e140f5804e03ec25f80f5271d040e1cd8399042227ea07dc64d1aca009c077828b1a9203d63268b2b177103be326815081d3290c3d581731cd5039695782c7153e0b2c4f5802716fa2de447f8b8080e74abc072807314b62dfc1a48b0280e701cc95780e901cb03945e440e9865203bc074821700422cb2077cbcd14b603bc1a68b0281df0004074d2af17920cec072c11716fe0ecc5de40a38676004c0ea921a813b4bec1c4801b0e19023601c847e80af069c13c404780420962021c271007b02a4050800480170b2c725808901dd001602b8027008e002c002800101524abc1658075011a09a416380a3007a) (q (ReplayFast.packedGroup 6 0x22a018c031014200f4424853b0e8603b407d403d858e052c06f861d0c8a194c3dc881729620acc15a92c52586055c13d823f0136102c0d48ccb049619ac09b820880630424163814b01be1874448864d00624fac42487b9102e52c415992c52586055c13d809b081618f467681c924d500c6163814b01be0fc400186310a8621848dd918f006221243dc881729620ad496292992586055c04d876112b6102c3718060806322ac094400b80160b1c448864d010249ac0778c2308c6193468b8320805b22449388381010202aa005c2c708c6119c013803d005a22440058030807b00d410080e1006a047c10f85fd17cd00c6125807b00620162016c463000900ae3268066805301a4036813d06c5001613880048007000c133802d0ca219347f78c6b0542020c87840038c6200a401e824b00061944016859b00563124037402b805619440878eee805719443269151005200f412586510006166c624863100de00ac01483c4805700a401e824b0ca2000c2cd8c49088618c403980c30aae156401580410bd2452a020c6510c9a54f4361402b800619442cd80290056468c32880030b3600a401e824b189218c4037402b805200f41258c490c6201cc328806f0092128a014c0030ca200ac231802d0b361ffc014402d8ca219348a8402b800600b402040298ca219344488d36800700f4163889100ee0fc4015805b0ca21934001875708ce41245308df10c420a8c1508c9121e206c425f820301920132001c07707e2392c3288467006a0b1c448807700b6193403c8201000629840148df106920a84661400384020fc4015864d00b201c42dc83ed0d4605bc0df808703ce000c25f819d1a7a05d461b408782360dbc69b4079858e224403b807900f7188c328805b0c9a29846f88021124e117c14b8c23118901e603b83f10056016403885b901260fb203bc891010200ac02d86510c9a0b1c329864500ee021c03c8e731da623e465f90f105d60c0c69b80a506de01ec75340878c8a194c328864d22423fec47c8cbf21e20bac1818d37014a0dbc847807b825606fc195830a80f30b1c040805b0ca201e41518fd080f300bc32686511fa618c415183bd0fea0a748ee8f9118463f8c2f3860a80ef3ec486782a31d6d01be2048ed100e5010601e86510c9a18c40208073013a043c76840418ca200f43268409021e027201fc3fb1db900de00b854e806b4abc00f402b80b6050200fc0cf016e007c2318b83171600ac427877d265e030c42487b9000e0b1c5508d4f04f6019a015c0cf171634e404c8b8e803f033c5c58b8d0e8e00ac01a8b83003e139201ac0b70056028401a8b8f006e178401f4037805602dc01a8b8f02fa2e1c0668aa11716033c5c68747042614ec4268833079e4a54a078b34806b04c45c580cf016e2e343a382130a762134442802b014201bc19d8351166a294c02e402b97162e343a380cf042614ec42788550efa00d45c7803703c200ac08040358402033c5c5821300260394015c0cf040201e403b8b8b171a1d1c06680b70426253c009802b018a03dc01a874d002e04b4053853b16b6017459a884d10aa0b440ac821b0f9e0c6c18e9341023a021a01ac0cf00560314009820100f201dc5c58b8d0e8e084c4a5894f171e4fac0d6884d0b7e17044428035170e20b444488bb1a62036c303959c806b01ec2628b8d171e033c5c580b70426004c0d685c104024fac42a8849005603dc062807900ee0334550874707e2252c4a78b8307ba02549a081df03ca05640aa8041166a1d641328249157600d480b4095819e0314100807900ee0252015c013019e080403c807717162e343a38213017a2e3c065802b035a078c06980952681036e1008b8b016e2e3c9f5884d10660fc44a5894f0baa2e1c4238121105902561008b8b016e2e3c9f5884d10662e0c00983f11296253c00083591f1601742ea813b012902f65c58b8d0e8e033c109853b019621540f08036803f01d45c680bd171e2e2c06780bf042e00845c3856b2a2e1a1c59a884d02ba20cc263848122fe2e2400f8130817b03b405bc0b7043e2de205bc08d017a002c0678b8b16f22e3c69c884f0efa084c05b8075058e2a8406b80ff0186194442487b9000e016c0a0823f056209ec4488ef6816f033c5c58b8f1a72213c3be8213016e040205ec0cf17162de45c78d39109e1df41008afb016f035c0d58aa08133033c5c58213281a14d45c68503002e071436b8c88806f03d404683f1040200dc5c3815b0d4e033c5c58213171a503442688331296253c04c83cf09921c5c345868d250e4b042ba860710ad02660668aa10c5a03c422585e1233e02f41a98253262209248ff80b70bfe08940a88099036d02f61f88037170e033c5c58213171a503442688330fa6033459a9295122e02f418f40378f2208040668aa117162e343a380cf0426036c34b81e301b22e0c3169423166a02348d683dd0bc2513c0fa81ed233e00dc000875d02ee01d409c84090bd20734041958c806f46b40b485e107ba0cec01b895d081203ac0f740db8436508c59a40418436081464b80410f5903365c680cf103e2e2a03dc44b01e9017695780cd15e2060402e8af500f62bcc06d840b2801033603d844b00ba137c082407b95d604d403d81cb0bc203320e5c21f15cd04d609a807b002506de11d897882a3) (ReplayFast.packedGroup 6 0xac7b581d5264631cc01d8a3080571a9c33987430a66213441584c3098212041da802a80773e24525402b8a620804016801b22fe00ac01480070ac20f443808d751bf500ae1008b2b000e2294216804b0641008e1a08a26801b4abc01d805f00ba003442c8046801b003401e805d001a00fc02f803b0056031c0118047811e21b2011c21700421a9c69c884f10aa1df43f680fd100e01d42b58068801b003401d80e100b90036006860900462be40318b0b008e017c01d80b1030a140c0b2816324b201bc58483b9159d011e00686090229008e0068609022a00ec02f808f10da170c0068609000e1aaca8b8671109a1e5c442805d009222b49ec8ace801b017c0068503000e1c3433892cb0076023c436802300ba012442c836102d64f6450f4023811e21b428182131a724b044268717110a1abc19d804700250036006805f011e21b402e8d4706760d1448d8071008e2b3c10b80ac801b00ec006805f011e21b4011817103ae0cec0a781a480c700a4a00400d8e8e084c92c959f2462031c8c4884d1092212c42a92bf0e2e1c5430c86170c2a4bc43ea88370f66204c0f081e301a60354004844708920ea41fc857900f201dc273841f0aa2204440780630f320b540ca800d0cb901de1d48077083e15448c5880f0fe21e6424583be80f3088c11382aa80ef12443f883bf0912121c8f1400d8af20fe41d480770f4e018c3b182ab044e0d740068079083e20348c5885d0fe20774454812480f3139c248887b03b901de4088881083e077427340638f621e9c14087630555017e1c0803b24e2017201dc0150676017c51581d5007628cc02dc063027d00ee10b8b2c802b0054000803b02da001c12d807700ba012410885a729ce1f9430c87b316263d3413d805b055a0e0c571802900724bec8cf801b12a60feca618b1880b7016c0b64077807618245864015800201dc580803b02da01743a485a7266e1f9c0f1878d002a05e451540779602000401d816d00fa28ac1ab886d0c76017202fc05f000101ce9b5805680bf05cc009405b818e2c3202cc06524d500a695780730052043c3d080270122214a014c04900e601dc01481f70332066c0cf8955112e016c161847100f100a6024806500b21cc4391872b005211542fb862b0e0a085400d807b002602044528001085e017c0ec4081a76e0e94000407b804230fa02cc077009201cc96892af00f6028407680bf0116008410b856b039a1c0401386fb10ce1cfc02c8f4d0e5a095c059407b809201cc95780791e9a009a03cc01304b6000203bc073255e0194038802700b234ba039cf87007247fa038c33b028a004a037c089000501b606280d31429000e001811680d7000c1144069800605ea033c003041d018600181fe80b7000c0f94059800607c2026c0030365012600181968087000c0c74041800629ea01fc003023100f60018a2c8077000c5944037800629ca01ac00314f100c60018a50805b000c046402b80062c3a014c00308aa3b2c28b80f4804f000c07a401983420cc2007c01707c5002e5f3811f0a022f82002c8871f11000e957802b008600140018ead03a1000e13d8003005200b4108800b058e2244328864d0c6201bc11b838124e2525400c8399073e0cec3a2824b00b608fc063800e803352543f587e30efe1ee407f80c70345003e13d821101fe1de43be87b9109e0ac4007874b0a6e142c3c1400f806e038a002c00b1c95000e00183ff0009000e04088910c9a000c93583fb00160b1c3298c590db20fac00780191a65000e040800b058e224432986510c9a00d4394800307d6009c00c8ef701de0a22001c2c7001600c401a819104960cec4488081005e0f3c01680290c9a0fc4236800304f600f46398503259603bc01d403da92a2ad401e8bd280770b1c0058d6d05160e5403581910496076c32680c117be04cc1ac40039122000c3268631190a36ac0c1403581020b1c44886450c9a0e2c2968aa480630204016800b058e224432286510c9a18c4063803100e60fec01a81bf071614b43778dce806b18c432882c7001600b4063803100e60fec23680290322076c125833b01de030406380e7006a2854079874b16ee0e8c563403581b2035c55f949510b2284a018c08107e21f6c508402d805a00a400582c701de4abc0b3814702920e0c43794b108161eeca0087d7015d00b60168029a55e00a400582c71546050c06b8035018e2e5cad287790f7203bc5ae827d05661c44978850b172100a6163803b00524abc5534029858e00ec0a58035018e00c43be884f0ef61ecc3bc8817001619342988e4b010200a406e844d0a06102c21b803f10f900a644886510c9a0b1c0a580c7042602042c083f1000618c466a886110ca463c3b98cbb008209ec61180290b7603a41c094f50a6900a6163814b0052023c69c8aaa8053096c12e82c7184602040a580c70016194c32681eb06de06fc01481ed038202e462f8107108101060c1825d04b6241c68f88e103aa06ea01dc0310ef21ee430e80df056609ec015c081005500c601a82c7000618c40188041018e036457280fd04160204024804d07ee01cc236803b149d0136448864d01a200f2024c03b141d00f630e803d253101069578102807b53941594031806a002c2988e4b134600c40f4804301da00f407d88490e8614cc283809b0102)))) (q (q (ReplayFast.packedGroup 5 0x8cc04f838104b649ac1b3807f0b3e47fc95780050646029c5ef800a800309c40068001003207540094019802a028401c804500b6000412e800d147a06e445280188073000400681af06060bac07c8f28806f00ac006403580263cdc1849098806308cc0b0401385fa004a00fc233160a311a005c87d003e04c4938800a805706bc02a4025804a3e82014c065222e3b3c7e6402580ca42241518ea28047000c0394015a55e00b2009c3031e81000e009806500060862009c2b70091000e12b800300920adc0328d548007097412d825700920adc0e18065031a000a004c1bd1d29000e001879503f60a5c4d680008007080400492af0082000c2858041002631cc0184009804a008c0638609002a00a43a08023255e004c01c88d911ba07a4527806d0482140c28d85a729ce30cc50a800914d229dc3f587150b86078406a812709121f82014c0150e82182401180c7004a4abc00988d911ba07a45278a4100da09042d394e7186628541c180090fc6170c2e080d5010a049c3ea876d032a334a00ac025004600ac1c08029255e293c3a494af002604fc1c480170fc6005403180a714821f5453b92e1147100ae012808f00534abc53e40258046031c0248531004e009401583dd0052467a012c023042600940098035027e295c1108a74806b235c3048023145e084c3a383f100c629bc2838d8b02be4624978959f1092212c0f080d301aa002438a86170c2a20dc40984e909ce11242bc8076804b008c0158025105e1d6a012c02307e200d4281802901e218b42988007009a009201ac609145e084c3a3925902be4624978959f1096078c06980d500121c5c30b86150f66204c03c8449088e15e403b840b045e132a015c5310059008e0158063004600ac02192af02261d1c00680a30026005c047874d025a0e040a98109014e07e40e7810c8047003495781130216008c0c9402ba55e07a409792af0226010c009813f0442042a011c673004600d42408013007a00ac01b803b149500f63e18110806b1d0c01e803f0426545c29b917f0a0a00d201fc0230ce604443278108807b1a9c0118673109a221401f803d02220694444403f8d4e008c339803700d6222201ec0230076292c015c687008d008e011803d007e014400983610056011e0098cd7040100fe7c482e105be1a6c26c403d8026008c01c850318e608047c48cd700571a245184023804600e44a992fa8047004c01586731dc200fc011803d03f9008e353803b2a2e213444280230d5e28c4342816f074a473a01fc013006200f61d9820080770d2c431402b8056142c100402b8e8619cc299884d1056221426080230902) (ReplayFast.packedGroup 4 0xa4693801d204a0a8c740400f87e2104401640098012003c92a8012801f020c0074011813e0042009c00d000a08cc6fd400f80124954005c09f001a0014119841b05ee0092004c00b001a027c139800904b601241578005000208cc70580291b5e31ac0128f611c51002e041804b00310026006800504660bd4004802100a6071c12d8273013e003c91581868013003400282331299001600480050026005a004c005002e002c13f80830011005e00d80050016013c0068017037200aa00bc0830017002c33280170009004e2cb8012802f005c966400b8016006e00280b50033003411989608017002c04f800504b6012400c80530256071c05d8d9d12190066005809f046631ec005809f001a08cc187841a8017003400280b5005500160d38049000a08cc005809f0032006c33293c700620d6435d86b5036a3552018c0010181006e006809f04660044025896080330014005825b062e006c006809f0032012c0084019800208cc49480311c3e3d048788f45043a0c3c80a400b80920014000823304f20924006800b20663c6a009c08f25ed00461198236801700d40064005800a06e4008800b06ce2f54147400b800a070c11980588007000c13c400581f20012004c2330002015c0308067001100160028083006d001600a8037001a)) (q (ReplayFast.packedGroup 3 0x84957821703124a040c58097004e058c133885302fe1c04352894c800b0fec957800504b60024047802702460122004c00104ce0fc41ac8317255e009c225800a800b099c00680210316025c8ac83810e0200241fd80010a0600849578173001e39941548df9000a329a007d2af0262031c106400b9ef60f5c7eb4009800239ba002c3f107f6009c783844b1009000e000885327d900060068009000600140008023040d001600281a7003d000e1198009000216f400140098012002c02580128017020c004c0110012000404f823313fd0026139825b0012002c0e3800f013e08cc7e983e918d60004621809f0466) (q (ReplayFast.packedGroup 2 0x9c412d80050096099c005800100663f4c1f892af004e3fc46f98fcd0012000c435400b8106099c006937d12c100260008fef1be600747bd4005800200141f8825b00121a9c957802710a6099c0178fe51fde3dec0a68fcc8013096c004800504ce0d6400083171fde3fc46f98f7b043a3f32004c005001a) (ReplayFast.packedGroup 0 0x4abc00380010006053c00a40038152027c000c273002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30613 : (runProg 6 (evenMask 217) (s30613,get4 s30613 0) p30613).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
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
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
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
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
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
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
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
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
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
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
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
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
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
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h78 h84 h86 h88 h90 h96 h102 h104 h106 h108 h126
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30613 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,Z7296,(R u1 Z3 1)⟩,⟨(R u79 Z753 79),(R Z4872 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 Z1856 104),Z5857,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2750,Z6784,Z2750,Z2750⟩⟩,⟨⟨Z163,Z3849,(R (R Z7607 u44 44) u108 108),Z163⟩,⟨Z1049,(R Z5418 u90 90),Z1049,Z1049⟩,⟨Z2083,(R (R Z6151 u44 44) u108 108),Z2083,Z2083⟩,⟨(R u126 Z3002 126),(R (R Z6927 u44 44) u108 108),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4358,Z7737,(R (R Z378 u24 24) u40 40)⟩,⟨Z1301,(R Z5547 u90 90),Z1301,Z1301⟩,⟨Z2347,(R (R Z6430 u44 44) u108 108),Z2347,Z2347⟩,⟨(R u126 Z3222 126),Z7041,(R u126 Z3222 126),(R u126 Z3222 126)⟩⟩,⟨⟨Z602,(R Z4602 u102 102),Z602,Z602⟩,⟨Z1500,(R Z5715 u96 96),Z1500,Z1500⟩,⟨(R u49 Z2548 49),Z6615,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3399,Z7190,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3697,(R (R Z7383 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R u79 Z793 79),(R (R Z4970 u90 90) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1911,Z6006,Z1911,Z1911⟩,⟨(R u127 Z2837 127),Z6836,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u84 Z187 84),(R Z3994 u90 90),Z7642,(R u84 Z187 84)⟩,⟨(R u22 Z1094 22),(R (R Z5455 u96 96) u102 102),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R Z2131 u106 106),Z6188,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3062 127),Z6963,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4408 u90 90),Z7766,(R u1 Z415 1)⟩,⟨Z1369,(R Z5575 u90 90),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6478,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),Z7095,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4668 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1631 u24 24),(R (R Z5735 u96 96) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2597 49),(R (R Z6675 u44 44) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3489,(R (R Z7222 u44 44) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3745,Z7442,(R u1 Z45 1)⟩,⟨Z935,Z4998,Z935,Z935⟩,⟨Z1943,Z6054,Z1943,Z1943⟩,⟨(R u88 Z2889 88),Z6881,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨Z244,Z4036,Z7677,Z244⟩,⟨Z1167,(R Z5489 u106 106),Z1167,Z1167⟩,⟨(R Z2159 u44 44),Z6228,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3118 u108 108),Z6988,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z473,Z4498,(R (R Z7833 u44 44) u108 108),Z473⟩,⟨Z1398,(R Z5605 u96 96),Z1398,Z1398⟩,⟨(R Z2503 u108 108),Z6520,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3269 63),(R (R Z7123 u44 44) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u78 Z713 78),Z4745,(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1737,(R Z5761 u106 106),Z1737,Z1737⟩,⟨Z2658,Z6706,Z2658,Z2658⟩,⟨Z3553,Z7245,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3793,Z7567,(R u65 Z115 65)⟩,⟨(R u84 Z1004 84),(R Z5024 u102 102),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z2061 104),Z6102,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u113 Z2943 113),Z6904,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4112,Z7702,(R u79 Z328 79)⟩,⟨(R Z1283 u90 90),(R (R Z5525 u90 90) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2300,(R (R Z6332 u44 44) u108 108),Z2300,Z2300⟩,⟨(R u127 Z3165 127),Z7012,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4538 u96 96),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1469,(R Z5658 u96 96),Z1469,Z1469⟩,⟨(R u113 Z2531 113),Z6558,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3322,Z7159,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z732 15),(R Z4827 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1799,(R Z5803 u102 102),Z1799,Z1799⟩,⟨(R u84 Z2693 84),Z6738,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3613,Z7268,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3663,Z7332,(R u1 Z7 1)⟩,⟨Z758,Z4894,Z758,Z758⟩,⟨(R Z1868 u108 108),Z5955,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u22 Z2769 22),Z6807,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨Z172,Z3863,(R (R Z7625 u44 44) u108 108),Z172⟩,⟨(R Z1070 u86 86),(R Z5423 u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2090,Z6158,Z2090,Z2090⟩,⟨(R u63 Z3025 63),Z6935,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4374 u90 90),Z7746,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1305,(R (R Z5553 u90 90) u102 102),Z1305,Z1305⟩,⟨Z2353,Z6442,Z2353,Z2353⟩,⟨(R u126 Z3226 126),Z7045,(R u126 Z3226 126),(R u126 Z3226 126)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4607 u102 102),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R (R Z5720 u96 96) u102 102),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u113 Z2568 113),Z6624,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3418,Z7194,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3706,Z7411,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4974 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1919 u102 102),Z6015,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2849 127),(R (R Z6843 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4006 u96 96),(R (R Z7647 u44 44) u108 108),(R u1 Z201 1)⟩,⟨(R (R u22 Z1098 22) u24 24),(R Z5461 u96 96),(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨Z2141,Z6195,Z2141,Z2141⟩,⟨Z3086,Z6969,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z437 65),Z4432,(R (R Z7787 u44 44) u108 108),(R u65 Z437 65)⟩,⟨Z1381,(R Z5581 u90 90),Z1381,Z1381⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6490,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),(R (R Z7102 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4696,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5743 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2621 113),(R (R Z6680 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3498,Z7226,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,Z7450,(R u65 Z65 65)⟩,⟨(R u84 Z948 84),(R (R Z5005 u96 96) u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1950 u40 40),Z6070,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u88 Z2898 88),Z6888,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R Z269 u14 14),Z4076,(R (R Z7681 u44 44) u108 108),(R Z269 u14 14)⟩,⟨(R u88 Z1218 88),(R Z5509 u90 90),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2214 u44 44),(R (R Z6275 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3122 u108 108),Z6992,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z484 u14 14),(R Z4516 u96 96),Z7839,(R Z484 u14 14)⟩,⟨Z1406,(R Z5620 u102 102),Z1406,Z1406⟩,⟨(R u49 Z2515 49),Z6532,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3273 63),Z7129,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u78 Z717 78),Z4749,(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R Z1761 u102 102),Z5783,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2672 u20 20),Z6714,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3566,Z7249,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,Z7577,(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R Z5038 u106 106),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u104 Z2065 104),Z6118,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u113 Z2953 113),Z6908,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4324,Z7711,(R u79 Z340 79)⟩,⟨Z1289,(R (R (R Z5533 u90 90) u96 96) u102 102),Z1289,Z1289⟩,⟨Z2319,Z6343,Z2319,Z2319⟩,⟨(R u126 Z3210 126),Z7023,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4556 u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1479,(R Z5663 u102 102),Z1479,Z1479⟩,⟨(R u113 Z2535 113),Z6564,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3327,(R (R Z7165 u44 44) u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z741 15),Z4845,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1813,(R Z5818 u106 106),Z1813,Z1813⟩,⟨(R u49 Z2707 49),Z6749,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3617,Z7279,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,(R (R Z7348 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u15 Z766 15),Z4956,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1885,Z5979,Z1885,Z1885⟩,⟨(R (R Z2802 u86 86) u102 102),Z6819,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u84 Z177 84),Z3875,Z7631,(R u84 Z177 84)⟩,⟨Z1075,(R Z5429 u90 90),Z1075,Z1075⟩,⟨Z2102,Z6164,Z2102,Z2102⟩,⟨(R u63 Z3037 63),Z6940,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4384 u90 90),Z7758,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1310,(R (R Z5557 u90 90) u102 102),Z1310,Z1310⟩,⟨(R (R Z2371 u14 14) u62 62),Z6454,(R (R Z2371 u14 14) u62 62),(R (R Z2371 u14 14) u62 62)⟩,⟨(R u63 Z3234 63),Z7050,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z617 u108 108),(R Z4624 u106 106),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5725 u96 96) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2572 113),(R (R Z6656 u44 44) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3439,Z7199,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3718,Z7423,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4980 u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1929,Z6023,Z1929,Z1929⟩,⟨Z2859,Z6854,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z225 65),(R Z4016 u102 102),Z7651,(R u65 Z225 65)⟩,⟨(R Z1150 u24 24),Z5471,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2145,Z6210,Z2145,Z2145⟩,⟨(R Z3096 u44 44),Z6974,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z447 65),Z4462,Z7794,(R u65 Z447 65)⟩,⟨Z1388,Z5594,Z1388,Z1388⟩,⟨Z2454,Z6498,Z2454,Z2454⟩,⟨(R u127 Z3257 127),Z7107,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u78 Z705 78),Z4716,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5748 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2632 113),(R (R Z6686 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3525,Z7235,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,Z7459,(R u65 Z69 65)⟩,⟨(R u84 Z953 84),(R Z5009 u96 96),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R Z2002 u40 40),(R (R Z6082 u44 44) u108 108),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6895,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z300,(R Z4088 u102 102),Z7688,Z300⟩,⟨Z1236,(R (R Z5514 u90 90) u106 106),Z1236,Z1236⟩,⟨Z2231,Z6306,Z2231,Z2231⟩,⟨(R u63 Z3140 63),Z6997,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z4520 u96 96) u102 102),(R (R Z7846 u44 44) u108 108),(R (R Z509 u90 90) u106 106)⟩,⟨(R u84 Z1428 84),(R Z5634 u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2522 49),Z6539,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7134,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u78 Z721 78),(R Z4813 u90 90),(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1770,(R Z5791 u102 102),Z1770,Z1770⟩,⟨(R u84 Z2682 84),Z6722,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3578,Z7254,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,Z7584,(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z5043,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u104 Z2075 104),Z6128,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2965,Z6913,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z346 79),Z4332,(R (R Z7724 u44 44) u108 108),(R u79 Z346 79)⟩,⟨Z1293,(R (R Z5537 u90 90) u96 96),Z1293,Z1293⟩,⟨Z2330,Z6404,Z2330,Z2330⟩,⟨(R u126 Z3214 126),(R (R Z7029 u44 44) u108 108),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨Z562,Z4568,Z562,Z562⟩,⟨Z1490,(R Z5688 u106 106),Z1490,Z1490⟩,⟨(R u113 Z2540 113),(R (R Z6583 u44 44) u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3355,Z7170,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4852 u96 96) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1818,Z5824,Z1818,Z1818⟩,⟨(R u113 Z2731 113),Z6755,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3632,(R (R Z7285 u44 44) u108 108),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3682,(R (R Z7357 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u79 (R u78 Z786 78) 79),(R Z4966 u90 90),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1893,Z5990,Z1893,Z1893⟩,⟨(R u63 Z2814 63),Z6827,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u84 Z183 84),Z3885,(R (R Z7638 u44 44) u108 108),(R u84 Z183 84)⟩,⟨(R u22 Z1084 22),Z5441,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2108,Z6176,Z2108,Z2108⟩,⟨(R u127 Z3051 127),Z6944,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z406,(R (R Z4396 u90 90) u106 106),(R (R Z7762 u44 44) u108 108),Z406⟩,⟨Z1343,(R (R Z5568 u90 90) u106 106),Z1343,Z1343⟩,⟨(R u78 Z2378 78),(R (R Z6473 u44 44) u108 108),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u63 Z3242 63),Z7069,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4644,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨(R Z1627 u24 24),(R Z5729 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2576 113),Z6668,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3464,Z7216,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,Z7434,(R u1 Z41 1)⟩,⟨(R Z888 u20 20),Z4987,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1933,Z6034,Z1933,Z1933⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6874 u44 44) u108 108),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z233 65),Z4028,Z7663,(R u65 Z233 65)⟩,⟨(R u88 Z1158 88),Z5482,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2155,(R (R Z6216 u44 44) u108 108),Z2155,Z2155⟩,⟨Z3108,Z6980,Z3108,Z3108⟩⟩,⟨⟨Z459,(R Z4478 u102 102),(R (R Z7810 u44 44) u108 108),Z459⟩,⟨Z1393,(R (R Z5601 u96 96) u106 106),Z1393,Z1393⟩,⟨(R Z2478 u40 40),(R (R Z6514 u44 44) u108 108),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3261 127),Z7115,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u78 Z709 78),Z4739,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1733,(R Z5756 u102 102),Z1733,Z1733⟩,⟨(R u113 Z2636 113),Z6696,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3536,Z7239,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z88,Z3767,(R (R Z7481 u44 44) u108 108),Z88⟩,⟨(R u84 Z999 84),Z5017,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 Z2009 104),Z6094,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u49 Z2921 49),Z6899,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z309 15),Z4105,Z7694,(R u15 Z309 15)⟩,⟨Z1260,(R Z5518 u90 90),Z1260,Z1260⟩,⟨(R Z2238 u108 108),Z6320,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 (R u126 Z3154 126) 127),(R (R Z7004 u44 44) u108 108),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4528 u96 96) u106 106),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1443 u90 90) u96 96),Z5650,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u113 Z2527 113),(R (R Z6550 u44 44) u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3317,(R (R Z7147 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z727 15),(R Z4821 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1789,(R (R Z5798 u102 102) u106 106),Z1789,Z1789⟩,⟨(R u84 Z2689 84),Z6729,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3593,Z7262,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z152,Z3837,Z7595,Z152⟩,⟨(R u84 Z1020 84),Z5048,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z6140,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z2989,Z6917,Z2989,Z2989⟩⟩,⟨⟨Z364,(R Z4342 u106 106),Z7729,Z364⟩,⟨Z1297,(R (R Z5542 u90 90) u102 102),Z1297,Z1297⟩,⟨Z2342,Z6411,Z2342,Z2342⟩,⟨(R u126 Z3218 126),Z7034,(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩,⟨⟨(R Z590 u44 44),Z4584,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1495,(R (R Z5708 u96 96) u102 102),Z1495,Z1495⟩,⟨(R u49 Z2544 49),Z6608,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3392,Z7180,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z749 79),Z4864,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1834,(R Z5839 u106 106),Z1834,Z1834⟩,⟨(R u113 Z2739 113),Z6763,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3639,Z7289,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,Z7297,(R u1 Z4 1)⟩,⟨(R u79 Z754 79),Z4878,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 Z1857 104),Z5863,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2753,(R (R Z6788 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R Z164 u20 20),Z3854,Z7611,(R Z164 u20 20)⟩,⟨Z1063,(R (R Z5420 u90 90) u96 96),Z1063,Z1063⟩,⟨Z2084,(R (R Z6152 u44 44) u108 108),Z2084,Z2084⟩,⟨(R (R Z3015 u90 90) u106 106),Z6930,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4360,Z7739,(R (R Z379 u24 24) u40 40)⟩,⟨Z1302,(R Z5548 u90 90),Z1302,Z1302⟩,⟨Z2348,(R (R Z6431 u44 44) u108 108),Z2348,Z2348⟩,⟨(R u126 Z3223 126),Z7042,(R u126 Z3223 126),(R u126 Z3223 126)⟩⟩,⟨⟨Z603,(R Z4604 u102 102),Z603,Z603⟩,⟨(R u22 Z1502 22),(R (R Z5717 u96 96) u102 102),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2549 49),Z6618,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3410,Z7191,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3699,(R (R Z7389 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4971 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1912,(R (R Z6010 u44 44) u108 108),Z1912,Z1912⟩,⟨(R u127 Z2840 127),Z6837,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z189,(R Z3996 u90 90),Z7643,Z189⟩,⟨(R u22 Z1095 22),(R Z5456 u96 96),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z2133 u106 106),Z6190,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3063 127),(R (R Z6966 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4410 u90 90),Z7767,(R u1 Z426 1)⟩,⟨Z1370,(R Z5577 u90 90),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6479,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),Z7096,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4676,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1659,(R (R Z5736 u96 96) u106 106),Z1659,Z1659⟩,⟨(R u49 Z2598 49),(R (R Z6676 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3493,Z7223,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3746,Z7443,(R u65 Z62 65)⟩,⟨Z937,(R Z5002 u96 96),Z937,Z937⟩,⟨Z1944,Z6062,Z1944,Z1944⟩,⟨(R u88 Z2892 88),Z6884,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z247,Z4040,(R (R Z7678 u44 44) u108 108),Z247⟩,⟨Z1181,(R Z5490 u106 106),Z1181,Z1181⟩,⟨(R Z2162 u44 44),Z6230,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3119,Z6989,Z3119,Z3119⟩⟩,⟨⟨Z475,Z4500,(R (R Z7834 u44 44) u108 108),Z475⟩,⟨Z1400,(R Z5606 u96 96),Z1400,Z1400⟩,⟨(R u49 Z2509 49),Z6527,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3270 63),Z7125,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u78 Z714 78),Z4746,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1754,(R Z5770 u106 106),Z1754,Z1754⟩,⟨Z2664,Z6710,Z2664,Z2664⟩,⟨Z3555,Z7246,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3794,(R (R Z7573 u44 44) u108 108),(R u65 Z116 65)⟩,⟨(R u84 Z1005 84),(R Z5025 u102 102),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u104 Z2062 104),Z6104,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u113 Z2946 113),Z6905,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4114,(R (R Z7707 u44 44) u108 108),(R u79 Z331 79)⟩,⟨(R Z1285 u90 90),(R Z5528 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2303,Z6334,Z2303,Z2303⟩,⟨(R u127 Z3166 127),Z7014,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4540 u96 96),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1470,(R Z5659 u96 96),Z1470,Z1470⟩,⟨(R u113 Z2532 113),Z6559,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3324,Z7162,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z735 15),Z4836,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1800,(R Z5807 u102 102),Z1800,Z1800⟩,⟨Z2694,(R (R Z6743 u44 44) u108 108),Z2694,Z2694⟩,⟨Z3614,Z7269,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3665,(R (R Z7338 u44 44) u108 108),(R u1 Z9 1)⟩,⟨(R u15 Z763 15),Z4895,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1871,Z5959,Z1871,Z1871⟩,⟨(R Z2774 u62 62),(R (R Z6813 u44 44) u108 108),(R Z2774 u62 62),(R Z2774 u62 62)⟩⟩,⟨⟨(R u84 Z173 84),Z3864,(R (R Z7626 u44 44) u108 108),(R u84 Z173 84)⟩,⟨(R Z1071 u86 86),(R (R Z5424 u90 90) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2093,Z6159,Z2093,Z2093⟩,⟨(R u63 Z3030 63),Z6936,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4376 u90 90),Z7747,(R u88 Z391 88)⟩,⟨Z1306,(R (R Z5554 u90 90) u102 102),Z1306,Z1306⟩,⟨Z2359,Z6446,Z2359,Z2359⟩,⟨(R u126 Z3227 126),Z7047,(R u126 Z3227 126),(R u126 Z3227 126)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4608 u102 102),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5721 u96 96) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2569 113),Z6628,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3420,Z7196,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,(R (R Z7418 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4975 u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1920 u102 102),Z6018,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2850 127),Z6844,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4008 u96 96),Z7648,(R u1 Z212 1)⟩,⟨(R (R u22 Z1099 22) u24 24),(R Z5462 u96 96),(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨Z2142,Z6196,Z2142,Z2142⟩,⟨(R Z3092 u44 44),Z6970,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4436 u102 102),(R (R Z7788 u44 44) u108 108),(R u65 Z440 65)⟩,⟨Z1382,(R Z5582 u90 90),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6492,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),Z7104,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u78 Z702 78),Z4700,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5744 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2622 113),(R (R Z6682 u44 44) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3500,Z7227,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,Z7451,(R u65 Z66 65)⟩,⟨(R u84 Z949 84),(R Z5006 u96 96),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1977,Z6072,Z1977,Z1977⟩,⟨(R u88 Z2900 88),Z6890,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u78 Z275 78),(R Z4078 u96 96),Z7683,(R u78 Z275 78)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5510 u90 90) u96 96),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2215,(R (R Z6276 u44 44) u108 108),Z2215,Z2215⟩,⟨(R Z3123 u108 108),Z6993,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z485 u14 14),(R (R Z4517 u96 96) u102 102),(R (R Z7843 u44 44) u108 108),(R Z485 u14 14)⟩,⟨Z1407,(R Z5621 u102 102),Z1407,Z1407⟩,⟨(R u49 Z2518 49),Z6534,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3274 63),Z7131,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u78 Z718 78),(R Z4802 u96 96),(R u78 Z718 78),(R u78 Z718 78)⟩,⟨(R Z1762 u106 106),Z5784,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2673 u20 20),Z6716,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3572,Z7251,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,Z7578,(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R Z5039 u106 106),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u104 Z2066 104),Z6122,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2955 113),Z6909,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4326 u96 96),(R (R Z7718 u44 44) u108 108),(R u79 Z341 79)⟩,⟨Z1290,(R (R Z5534 u90 90) u96 96),Z1290,Z1290⟩,⟨Z2326,Z6344,Z2326,Z2326⟩,⟨(R u126 Z3211 126),Z7026,(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R u79 Z555 79),Z4560,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1480,(R Z5665 u106 106),Z1480,Z1480⟩,⟨(R u113 Z2536 113),Z6566,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3328,(R (R Z7166 u44 44) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z742 79),(R Z4849 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1814,(R Z5819 u106 106),Z1814,Z1814⟩,⟨(R u49 Z2717 49),Z6751,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3618,Z7282,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,Z7351,(R u65 Z21 65)⟩,⟨(R u15 Z767 15),Z4958,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1886,Z5982,Z1886,Z1886⟩,⟨Z2806,Z6820,Z2806,Z2806⟩⟩,⟨⟨(R u84 Z179 84),Z3880,Z7633,(R u84 Z179 84)⟩,⟨(R u22 Z1081 22),(R Z5432 u96 96),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2104,Z6166,Z2104,Z2104⟩,⟨(R u127 Z3045 127),(R (R Z6941 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4386 u90 90) u102 102),(R (R Z7759 u44 44) u108 108),(R u104 Z397 104)⟩,⟨Z1311,(R Z5562 u90 90),Z1311,Z1311⟩,⟨(R (R Z2373 u14 14) u62 62),Z6455,(R (R Z2373 u14 14) u62 62),(R (R Z2373 u14 14) u62 62)⟩,⟨(R u63 Z3235 63),Z7051,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z618,Z4634,Z618,Z618⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5726 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2573 113),Z6660,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3460,Z7200,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,Z7424,(R u1 Z38 1)⟩,⟨Z864,Z4981,Z864,Z864⟩,⟨Z1930,Z6028,Z1930,Z1930⟩,⟨Z2860,(R (R Z6858 u44 44) u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z226 65),Z4020,(R (R Z7655 u44 44) u108 108),(R u65 Z226 65)⟩,⟨(R Z1153 u24 24),(R (R Z5474 u102 102) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2146,Z6212,Z2146,Z2146⟩,⟨Z3099,(R (R Z6977 u44 44) u108 108),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z449 65),(R Z4470 u96 96),(R (R Z7803 u44 44) u108 108),(R u65 Z449 65)⟩,⟨Z1389,(R Z5598 u96 96),Z1389,Z1389⟩,⟨(R (R Z2475 u40 40) u44 44),Z6504,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3258 127),Z7108,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u78 Z706 78),Z4724,(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5750 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2633 113),(R (R Z6687 u44 44) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3528,Z7236,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,Z7466,(R u65 Z70 65)⟩,⟨Z961,(R Z5010 u96 96),Z961,Z961⟩,⟨(R u104 Z2004 104),(R (R Z6083 u44 44) u108 108),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z6896 u44 44) u108 108),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u15 Z302 15),Z4092,Z7689,(R u15 Z302 15)⟩,⟨Z1248,(R Z5515 u90 90),Z1248,Z1248⟩,⟨Z2235,Z6310,Z2235,Z2235⟩,⟨(R u127 (R u126 Z3151 126) 127),Z6998,(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨Z512,(R Z4522 u96 96),(R (R Z7848 u44 44) u108 108),Z512⟩,⟨(R u84 Z1429 84),(R Z5636 u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2524 49),Z6540,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3295 127),Z7135,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u78 Z722 78),(R (R Z4815 u90 90) u96 96),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1786,(R Z5792 u102 102),Z1786,Z1786⟩,⟨Z2684,Z6723,Z2684,Z2684⟩,⟨Z3579,Z7255,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z139,Z3830,Z7585,Z139⟩,⟨(R u88 (R u84 Z1014 84) 88),Z5044,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u104 Z2076 104),Z6130,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2981,Z6914,Z2981,Z2981⟩⟩,⟨⟨Z349,(R Z4334 u102 102),(R (R Z7725 u44 44) u108 108),Z349⟩,⟨Z1294,(R (R Z5538 u90 90) u96 96),Z1294,Z1294⟩,⟨Z2338,Z6406,Z2338,Z2338⟩,⟨(R u126 Z3215 126),(R (R Z7030 u44 44) u108 108),(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨Z565,Z4572,Z565,Z565⟩,⟨Z1491,(R Z5690 u106 106),Z1491,Z1491⟩,⟨Z2541,(R (R Z6584 u44 44) u108 108),Z2541,Z2541⟩,⟨Z3357,Z7171,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z746 79),(R Z4854 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1821,Z5828,Z1821,Z1821⟩,⟨(R u113 Z2732 113),(R (R Z6759 u44 44) u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3633,(R (R Z7286 u44 44) u108 108),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,Z7360,(R u65 Z25 65)⟩,⟨(R u79 (R u78 Z788 78) 79),(R Z4967 u90 90),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1894,Z5992,Z1894,Z1894⟩,⟨(R u63 Z2815 63),Z6829,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u84 Z184 84),Z3934,Z7639,(R u84 Z184 84)⟩,⟨(R u22 Z1085 22),(R Z5443 u96 96),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2109,Z6182,Z2109,Z2109⟩,⟨(R u127 Z3056 127),Z6945,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4400 u90 90),Z7763,(R u1 Z408 1)⟩,⟨Z1362,(R (R Z5569 u90 90) u106 106),Z1362,Z1362⟩,⟨(R u126 (R u78 Z2384 78) 126),(R (R Z6474 u44 44) u108 108),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨(R u63 Z3244 63),(R (R Z7077 u44 44) u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R Z4656 u106 106),(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨(R Z1628 u24 24),(R (R Z5732 u96 96) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2577 113),Z6670,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3465,Z7217,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,(R (R Z7439 u44 44) u108 108),(R u1 Z42 1)⟩,⟨(R u84 Z906 84),Z4988,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1934,Z6036,Z1934,Z1934⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6875 u44 44) u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z237 65),Z4030,Z7665,(R u65 Z237 65)⟩,⟨(R u88 Z1159 88),Z5483,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2156,Z6218,Z2156,Z2156⟩,⟨Z3110,Z6982,Z3110,Z3110⟩⟩,⟨⟨Z462,(R Z4480 u102 102),(R (R Z7811 u44 44) u108 108),Z462⟩,⟨Z1394,(R Z5602 u96 96),Z1394,Z1394⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6515 u44 44) u108 108),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3262 127),Z7116,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u78 Z710 78),(R Z4740 u96 96),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1734,(R Z5757 u102 102),Z1734,Z1734⟩,⟨Z2645,Z6700,Z2645,Z2645⟩,⟨Z3538,Z7240,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3771,Z7484,(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z5018,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u104 Z2010 104),Z6095,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u49 Z2932 49),Z6900,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z315 15),Z4106,Z7695,(R u15 Z315 15)⟩,⟨Z1273,(R Z5519 u90 90),Z1273,Z1273⟩,⟨(R Z2240 u108 108),Z6328,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3162 127),Z7006,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4532 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1447,(R (R Z5654 u96 96) u102 102),Z1447,Z1447⟩,⟨(R u113 Z2528 113),(R (R Z6551 u44 44) u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3318,Z7148,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z728 15),(R Z4822 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1791,(R (R Z5799 u102 102) u106 106),Z1791,Z1791⟩,⟨Z2690,Z6731,Z2690,Z2690⟩,⟨Z3594,Z7263,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z154,Z3842,Z7596,Z154⟩,⟨Z1023,Z5051,Z1023,Z1023⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6146,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R Z2990 u62 62),Z6921,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4344 u106 106),Z7730,(R Z375 u40 40)⟩,⟨Z1298,(R Z5543 u90 90),Z1298,Z1298⟩,⟨Z2343,Z6420,Z2343,Z2343⟩,⟨(R u126 Z3219 126),Z7036,(R u126 Z3219 126),(R u126 Z3219 126)⟩⟩,⟨⟨Z593,(R Z4592 u102 102),Z593,Z593⟩,⟨Z1496,(R (R Z5710 u96 96) u106 106),Z1496,Z1496⟩,⟨(R u49 Z2545 49),(R (R Z6610 u44 44) u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3393,(R (R Z7183 u44 44) u108 108),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z750 79),Z4866,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 Z1845 104),(R Z5843 u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2743 113),(R (R Z6774 u44 44) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3641,Z7290,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R (R Z7302 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u79 Z755 79),Z4879,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1860,Z5864,Z1860,Z1860⟩,⟨Z2756,Z6790,Z2756,Z2756⟩⟩,⟨⟨(R Z165 u20 20),Z3860,(R (R Z7618 u44 44) u108 108),(R Z165 u20 20)⟩,⟨Z1065,(R Z5421 u90 90),Z1065,Z1065⟩,⟨Z2086,Z6154,Z2086,Z2086⟩,⟨Z3018,Z6933,Z3018,Z3018⟩⟩,⟨⟨(R u88 Z382 88),Z4364,(R (R Z7743 u44 44) u108 108),(R u88 Z382 88)⟩,⟨Z1303,(R Z5549 u90 90),Z1303,Z1303⟩,⟨Z2349,(R (R Z6432 u44 44) u108 108),Z2349,Z2349⟩,⟨(R u126 Z3224 126),Z7043,(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨Z605,(R Z4605 u102 102),Z605,Z605⟩,⟨(R u22 Z1505 22),(R (R (R Z5718 u96 96) u102 102) u106 106),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2550 49),Z6622,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3412,Z7192,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3701,(R (R Z7390 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4972 u90 90) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1913,(R (R Z6011 u44 44) u108 108),Z1913,Z1913⟩,⟨(R u127 Z2846 127),Z6838,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z194,Z4002,Z7644,Z194⟩,⟨(R u22 Z1096 22),(R (R Z5457 u96 96) u106 106),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z2134 u106 106),Z6192,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3068,Z6967,Z3068,Z3068⟩⟩,⟨⟨Z429,(R Z4412 u90 90),Z7768,Z429⟩,⟨Z1371,(R Z5578 u90 90),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6482,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),Z7097,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4684,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5739 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2609 49),(R (R Z6678 u44 44) u108 108),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3495,Z7224,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3747,Z7444,(R u65 Z63 65)⟩,⟨(R Z940 u20 20),(R (R Z5003 u96 96) u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1947 u40 40),Z6063,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6885,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u22 Z250 22),Z4044,(R (R Z7679 u44 44) u108 108),(R u22 Z250 22)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5491 u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2189,Z6232,Z2189,Z2189⟩,⟨(R Z3120 u108 108),Z6990,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z480 u14 14),Z4504,(R (R Z7835 u44 44) u108 108),(R Z480 u14 14)⟩,⟨Z1401,Z5615,Z1401,Z1401⟩,⟨(R u49 Z2511 49),Z6528,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3271 63),Z7126,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u78 Z715 78),Z4747,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5771 u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R Z2670 u20 20),Z6712,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3560,Z7247,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3799,Z7575,(R u65 Z117 65)⟩,⟨(R u84 Z1006 84),(R Z5027 u102 102),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 Z2063 104),Z6110,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u113 Z2947 113),Z6906,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4314 u90 90),Z7708,(R u79 Z334 79)⟩,⟨(R Z1286 u90 90),(R Z5530 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2304,Z6338,Z2304,Z2304⟩,⟨(R u126 Z3208 126),Z7015,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4544 u96 96),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1471,(R Z5660 u96 96),Z1471,Z1471⟩,⟨(R u113 Z2533 113),Z6562,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3325,(R (R Z7163 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z736 15),(R Z4838 u96 96),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1808,(R Z5809 u102 102),Z1808,Z1808⟩,⟨Z2700,Z6746,Z2700,Z2700⟩,⟨Z3615,Z7270,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3666,Z7341,(R u1 Z18 1)⟩,⟨(R u15 Z764 15),(R Z4952 u90 90),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1873,Z5962,Z1873,Z1873⟩,⟨(R u126 Z2781 126),Z6817,(R u126 Z2781 126),(R u126 Z2781 126)⟩⟩,⟨⟨(R u84 Z175 84),Z3866,Z7629,(R u84 Z175 84)⟩,⟨(R Z1072 u86 86),(R Z5426 u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2096,Z6162,Z2096,Z2096⟩,⟨(R u63 Z3035 63),Z6937,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4378 u90 90) u96 96),(R (R Z7754 u44 44) u108 108),(R u104 Z392 104)⟩,⟨Z1307,(R (R Z5555 u90 90) u102 102),Z1307,Z1307⟩,⟨(R Z2369 u62 62),Z6448,(R Z2369 u62 62),(R Z2369 u62 62)⟩,⟨(R u126 Z3228 126),(R (R Z7048 u44 44) u108 108),(R u126 Z3228 126),(R u126 Z3228 126)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4612 u102 102),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5722 u96 96) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2570 113),(R (R Z6654 u44 44) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3434,(R (R Z7197 u44 44) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z35,Z3713,Z7419,Z35⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4976 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1922 u102 102),Z6019,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2852 127),Z6846,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4012,Z7649,(R u1 Z213 1)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z5464 u102 102),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2143,Z6202,Z2143,Z2143⟩,⟨Z3093,Z6971,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z441 65),Z4452,(R (R Z7789 u44 44) u108 108),(R u65 Z441 65)⟩,⟨Z1383,(R Z5584 u90 90),Z1383,Z1383⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6495,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),Z7105,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u78 Z703 78),Z4704,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5745 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2623 113),(R (R Z6683 u44 44) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3505,(R (R Z7233 u44 44) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,Z7452,(R u65 Z67 65)⟩,⟨(R u84 Z950 84),(R Z5007 u96 96),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1999 u40 40),Z6078,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6891,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u78 Z284 78),Z4084,Z7684,(R u78 Z284 78)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5511 u90 90),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2229,Z6298,Z2229,Z2229⟩,⟨Z3124,Z6995,Z3124,Z3124⟩⟩,⟨⟨(R u78 Z486 78),(R (R Z4518 u96 96) u102 102),(R (R Z7844 u44 44) u108 108),(R u78 Z486 78)⟩,⟨Z1410,(R Z5623 u102 102),Z1410,Z1410⟩,⟨(R u49 Z2520 49),Z6535,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R Z7132 u44 44) u108 108),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u78 Z719 78),Z4808,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5786,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2678,Z6720,Z2678,Z2678⟩,⟨Z3574,(R (R Z7252 u44 44) u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3826,Z7580,(R u65 Z128 65)⟩,⟨(R u84 Z1010 84),(R Z5040 u106 106),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 Z2073 104),Z6124,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u113 Z2956 113),Z6911,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4328 u96 96),Z7722,(R u79 Z343 79)⟩,⟨Z1291,(R (R (R Z5535 u90 90) u96 96) u106 106),Z1291,Z1291⟩,⟨Z2327,Z6346,Z2327,Z2327⟩,⟨(R u126 Z3212 126),(R (R Z7027 u44 44) u108 108),(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4561 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1481,(R (R Z5673 u102 102) u106 106),Z1481,Z1481⟩,⟨(R u113 Z2537 113),Z6568,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3351,Z7168,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4850 u96 96) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1815,(R Z5821 u106 106),Z1815,Z1815⟩,⟨(R u49 Z2719 49),Z6753,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3619,(R (R Z7283 u44 44) u108 108),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3677,Z7352,(R u65 Z22 65)⟩,⟨(R u15 Z768 15),(R Z4959 u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1887,Z5983,Z1887,Z1887⟩,⟨(R u63 Z2808 63),(R (R Z6824 u44 44) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u84 Z181 84),Z3881,Z7635,(R u84 Z181 84)⟩,⟨(R u22 Z1082 22),Z5435,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2105,Z6168,Z2105,Z2105⟩,⟨(R u127 Z3049 127),Z6942,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4388 u90 90) u102 102),(R (R Z7760 u44 44) u108 108),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1314,(R Z5564 u90 90),Z1314,Z1314⟩,⟨(R (R Z2374 u14 14) u62 62),Z6456,(R (R Z2374 u14 14) u62 62),(R (R Z2374 u14 14) u62 62)⟩,⟨(R u63 Z3238 63),Z7052,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4636,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5727 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2574 113),Z6662,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3462,Z7201,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,(R (R Z7429 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u22 Z881 22),(R Z4982 u102 102),(R u22 Z881 22),(R u22 Z881 22)⟩,⟨Z1931,Z6030,Z1931,Z1931⟩,⟨Z2870,Z6861,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z227 65),(R Z4022 u106 106),Z7657,(R u65 Z227 65)⟩,⟨(R Z1154 u24 24),(R Z5477 u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2153,(R (R Z6214 u44 44) u108 108),Z2153,Z2153⟩,⟨Z3101,Z6978,Z3101,Z3101⟩⟩,⟨⟨(R u65 Z450 65),(R Z4472 u96 96),(R (R Z7808 u44 44) u108 108),(R u65 Z450 65)⟩,⟨Z1390,(R (R Z5599 u96 96) u102 102),Z1390,Z1390⟩,⟨(R (R Z2476 u40 40) u44 44),Z6511,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3259 127),Z7112,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u78 Z707 78),(R Z4737 u90 90),(R u78 Z707 78),(R u78 Z707 78)⟩,⟨Z1712,(R (R Z5754 u102 102) u106 106),Z1712,Z1712⟩,⟨(R u113 Z2634 113),(R (R Z6688 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3531,Z7237,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,Z7477,(R u65 Z71 65)⟩,⟨Z969,(R Z5012 u102 102),Z969,Z969⟩,⟨(R u104 Z2006 104),(R (R Z6084 u44 44) u108 108),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2912,Z6897,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z305 15),(R Z4096 u106 106),(R (R Z7692 u44 44) u108 108),(R u15 Z305 15)⟩,⟨Z1254,(R Z5516 u90 90),Z1254,Z1254⟩,⟨(R Z2236 u108 108),Z6314,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 (R u126 Z3152 126) 127),Z6999,(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4524 u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1430,Z5643,Z1430,Z1430⟩,⟨(R u113 Z2525 113),Z6546,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3296 127),Z7136,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u78 Z723 78),(R Z4816 u90 90),(R u78 Z723 78),(R u78 Z723 78)⟩,⟨Z1787,(R (R Z5796 u102 102) u106 106),Z1787,Z1787⟩,⟨Z2687,(R (R Z6726 u44 44) u108 108),Z2687,Z2687⟩,⟨Z3589,Z7256,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3831,Z7587,Z141⟩,⟨(R u88 (R u84 Z1015 84) 88),Z5045,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 (R Z2077 u102 102) 104),Z6131,(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R Z2986 u62 62),Z6915,(R Z2986 u62 62),(R Z2986 u62 62)⟩⟩,⟨⟨Z353,(R Z4336 u102 102),(R (R Z7726 u44 44) u108 108),Z353⟩,⟨Z1295,(R (R Z5539 u90 90) u96 96),Z1295,Z1295⟩,⟨Z2339,Z6408,Z2339,Z2339⟩,⟨(R u126 Z3216 126),Z7032,(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨Z579,Z4576,Z579,Z579⟩,⟨Z1492,Z5698,Z1492,Z1492⟩,⟨(R u49 Z2542 49),Z6590,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3359,Z7173,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z747 79),(R Z4855 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1822,Z5833,Z1822,Z1822⟩,⟨(R u113 Z2733 113),Z6761,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3635,Z7287,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3686,(R (R Z7365 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R u79 Z789 79),(R (R Z4968 u90 90) u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1896,Z5994,Z1896,Z1896⟩,⟨(R u63 Z2826 63),Z6830,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z185,Z3976,Z7640,Z185⟩,⟨(R u22 Z1086 22),Z5446,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2122,Z6184,Z2122,Z2122⟩,⟨(R u127 Z3057 127),Z6960,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4404 u90 90),Z7764,(R u1 Z411 1)⟩,⟨Z1364,(R (R Z5570 u90 90) u106 106),Z1364,Z1364⟩,⟨(R u126 (R u78 Z2390 78) 126),(R (R Z6475 u44 44) u108 108),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨(R u63 Z3247 63),Z7080,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R Z4660 u106 106),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1629,(R (R Z5733 u96 96) u106 106),Z1629,Z1629⟩,⟨Z2593,Z6672,Z2593,Z2593⟩,⟨Z3467,Z7218,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3741,Z7440,(R u1 Z43 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z4989,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1941,Z6042,Z1941,Z1941⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6876 u44 44) u108 108),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z238 65),Z4032,(R (R Z7673 u44 44) u108 108),(R u65 Z238 65)⟩,⟨(R u88 Z1161 88),Z5484,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2157 u44 44),Z6220,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3112,Z6986,Z3112,Z3112⟩⟩,⟨⟨Z463,Z4484,Z7813,Z463⟩,⟨Z1395,(R Z5603 u96 96),Z1395,Z1395⟩,⟨(R u104 Z2494 104),(R (R Z6516 u44 44) u108 108),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3263 127),Z7117,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u78 Z711 78),Z4741,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1735,(R Z5758 u102 102),Z1735,Z1735⟩,⟨Z2647,Z6702,Z2647,Z2647⟩,⟨Z3542,(R (R Z7243 u44 44) u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3773,Z7485,(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z5019,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2015,Z6096,Z2015,Z2015⟩,⟨Z2935,Z6901,Z2935,Z2935⟩⟩,⟨⟨(R u15 Z318 15),Z4107,Z7696,(R u15 Z318 15)⟩,⟨Z1274,(R (R Z5521 u90 90) u96 96),Z1274,Z1274⟩,⟨Z2241,(R (R Z6330 u44 44) u108 108),Z2241,Z2241⟩,⟨(R u127 Z3163 127),Z7007,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4534 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1452,(R Z5655 u96 96),Z1452,Z1452⟩,⟨(R u113 Z2529 113),(R (R Z6552 u44 44) u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3319,Z7150,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z730 15),(R Z4823 u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1796,(R (R Z5800 u102 102) u106 106),Z1796,Z1796⟩,⟨(R u84 Z2691 84),Z6735,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3595,Z7264,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z159,Z3847,(R (R Z7600 u44 44) u108 108),Z159⟩,⟨(R u22 Z1025 22),Z5052,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u104 Z2081 104),Z6148,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R Z2991 u62 62),Z6922,(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4354,Z7732,(R (R Z376 u24 24) u40 40)⟩,⟨Z1299,(R (R Z5544 u90 90) u106 106),Z1299,Z1299⟩,⟨Z2344,Z6426,Z2344,Z2344⟩,⟨(R u126 Z3220 126),Z7038,(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨Z594,(R (R Z4596 u102 102) u106 106),Z594,Z594⟩,⟨Z1497,(R Z5713 u96 96),Z1497,Z1497⟩,⟨(R u49 Z2546 49),(R (R Z6611 u44 44) u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3395,Z7186,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4869 u102 102) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 Z1850 104),(R Z5847 u106 106),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2744 113),Z6782,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3642,Z7291,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,Z7305,(R u1 Z6 1)⟩,⟨(R u79 Z757 79),(R Z4885 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z1863 104),Z5869,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u22 Z2757 22),Z6791,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R Z167 u20 20),Z3861,(R (R Z7624 u44 44) u108 108),(R Z167 u20 20)⟩,⟨Z1069,(R (R Z5422 u90 90) u102 102),Z1069,Z1069⟩,⟨Z2089,Z6155,Z2089,Z2089⟩,⟨(R u63 Z3024 63),Z6934,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4372 u90 90),Z7744,(R u104 Z386 104)⟩,⟨Z1304,(R (R (R Z5552 u90 90) u102 102) u106 106),Z1304,Z1304⟩,⟨Z2350,Z6439,Z2350,Z2350⟩,⟨(R u126 Z3225 126),Z7044,(R u126 Z3225 126),(R u126 Z3225 126)⟩⟩,⟨⟨Z612,(R Z4606 u102 102),Z612,Z612⟩,⟨(R u22 Z1511 22),(R (R Z5719 u96 96) u102 102),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2551 49),Z6623,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3417,Z7193,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3703,(R (R Z7391 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4973 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1918 u102 102),(R (R Z6012 u44 44) u108 108),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2847 127),Z6840,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4004,Z7646,(R u1 Z200 1)⟩,⟨(R (R u22 Z1097 22) u24 24),(R Z5460 u96 96),(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨Z2135,Z6194,Z2135,Z2135⟩,⟨Z3071,Z6968,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z434 65),(R Z4426 u96 96),(R (R Z7782 u44 44) u108 108),(R u65 Z434 65)⟩,⟨Z1377,(R Z5579 u90 90),Z1377,Z1377⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6488,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),Z7098,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4694,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5740 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2610 49),(R (R Z6679 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3496,Z7225,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,Z7445,(R u65 Z64 65)⟩,⟨(R Z941 u20 20),(R Z5004 u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1948 u40 40),Z6064,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u104 Z2897 104),Z6886,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u22 Z263 22),Z4064,(R (R Z7680 u44 44) u108 108),(R u22 Z263 22)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5504,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2212 u44 44),(R (R Z6274 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3121 u108 108),Z6991,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z483,(R Z4514 u96 96),(R (R Z7836 u44 44) u108 108),Z483⟩,⟨Z1404,(R (R Z5618 u102 102) u106 106),Z1404,Z1404⟩,⟨(R u49 Z2514 49),Z6530,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3272 63),Z7127,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u78 Z716 78),Z4748,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5775,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R Z2671 u20 20),Z6713,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3564,Z7248,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3800,Z7576,(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z5029 u106 106),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u104 Z2064 104),Z6112,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u113 Z2952 113),Z6907,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4316 u90 90),Z7710,(R u79 Z335 79)⟩,⟨Z1287,(R (R Z5532 u90 90) u96 96),Z1287,Z1287⟩,⟨Z2318,Z6342,Z2318,Z2318⟩,⟨(R u126 Z3209 126),(R (R Z7022 u44 44) u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4546 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1478,(R Z5661 u96 96),Z1478,Z1478⟩,⟨(R u113 Z2534 113),Z6563,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3326,(R (R Z7164 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z739 15),Z4844,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1812,(R Z5812 u102 102),Z1812,Z1812⟩,⟨(R u49 Z2706 49),Z6747,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3616,(R (R Z7278 u44 44) u108 108),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3668,Z7343,(R u65 Z19 65)⟩,⟨(R u15 Z765 15),(R Z4955 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1874,Z5970,Z1874,Z1874⟩,⟨(R u126 Z2790 126),Z6818,(R u126 Z2790 126),(R u126 Z2790 126)⟩⟩,⟨⟨Z176,Z3868,Z7630,Z176⟩,⟨(R Z1074 u86 86),(R Z5427 u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2099,Z6163,Z2099,Z2099⟩,⟨(R u63 Z3036 63),Z6938,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4380 u90 90) u96 96),Z7755,(R u88 Z393 88)⟩,⟨Z1308,(R (R Z5556 u90 90) u102 102),Z1308,Z1308⟩,⟨(R Z2370 u14 14),Z6452,(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨(R u126 Z3229 126),Z7049,(R u126 Z3229 126),(R u126 Z3229 126)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4616 u102 102),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5723 u96 96) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2571 113),(R (R Z6655 u44 44) u108 108),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3437,Z7198,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,Z7422,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4977 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1923,Z6022,Z1923,Z1923⟩,⟨Z2855,(R (R Z6851 u44 44) u108 108),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z221 65),(R Z4014 u102 102),Z7650,(R u65 Z221 65)⟩,⟨Z1129,Z5469,Z1129,Z1129⟩,⟨Z2144,Z6204,Z2144,Z2144⟩,⟨(R Z3094 u44 44),Z6972,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z446 65),Z4454,(R (R Z7790 u44 44) u108 108),(R u65 Z446 65)⟩,⟨Z1387,(R Z5587 u96 96),Z1387,Z1387⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6496,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),Z7106,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u78 Z704 78),Z4712,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5747 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2624 113),(R (R Z6684 u44 44) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3506,Z7234,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3761,Z7458,(R u65 Z68 65)⟩,⟨(R u84 Z951 84),(R Z5008 u96 96),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2001 u40 40),Z6080,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u88 Z2903 88),Z6893,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R Z4086 u102 102),Z7685,(R (R Z296 u86 86) u102 102)⟩,⟨Z1235,(R (R Z5512 u90 90) u102 102),Z1235,Z1235⟩,⟨Z2230,Z6302,Z2230,Z2230⟩,⟨(R u63 Z3137 63),(R (R Z6996 u44 44) u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4519 u96 96) u102 102),(R (R Z7845 u44 44) u108 108),(R u78 Z496 78)⟩,⟨Z1413,Z5628,Z1413,Z1413⟩,⟨(R u49 Z2521 49),Z6538,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 (R u126 Z3292 126) 127),Z7133,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u78 Z720 78),Z4809,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1765,(R (R Z5789 u102 102) u106 106),Z1765,Z1765⟩,⟨Z2681,Z6721,Z2681,Z2681⟩,⟨Z3575,Z7253,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3828,(R (R Z7583 u44 44) u108 108),(R u65 Z129 65)⟩,⟨(R u84 Z1011 84),Z5042,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u104 Z2074 104),Z6126,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u113 Z2958 113),(R (R Z6912 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4330,(R (R Z7723 u44 44) u108 108),(R u79 Z344 79)⟩,⟨Z1292,(R (R Z5536 u90 90) u96 96),Z1292,Z1292⟩,⟨Z2329,Z6402,Z2329,Z2329⟩,⟨(R u126 Z3213 126),(R (R Z7028 u44 44) u108 108),(R u126 Z3213 126),(R u126 Z3213 126)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4564 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1482,(R Z5676 u102 102),Z1482,Z1482⟩,⟨(R u113 Z2538 113),(R (R Z6582 u44 44) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3352,Z7169,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z744 79),(R Z4851 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1817,Z5823,Z1817,Z1817⟩,⟨(R u113 Z2727 113),Z6754,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3620,(R (R Z7284 u44 44) u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3680,Z7353,(R u65 Z23 65)⟩,⟨(R u79 (R u78 Z785 78) 79),Z4964,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1892,Z5984,Z1892,Z1892⟩,⟨(R u63 Z2811 63),Z6826,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z182,Z3882,Z7637,Z182⟩,⟨(R u22 Z1083 22),Z5439,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2107,Z6174,Z2107,Z2107⟩,⟨(R u127 Z3050 127),Z6943,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4392 u90 90),(R (R Z7761 u44 44) u108 108),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1341,(R (R Z5567 u90 90) u106 106),Z1341,Z1341⟩,⟨(R u126 Z2377 126),Z6470,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u63 Z3241 63),Z7058,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4640,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5728 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2575 113),Z6667,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3463,Z7215,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,Z7432,(R u1 Z40 1)⟩,⟨(R u22 Z882 22),(R Z4984 u106 106),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1932,Z6032,Z1932,Z1932⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6869 u44 44) u108 108),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4024 u106 106),(R (R Z7662 u44 44) u108 108),(R u65 Z232 65)⟩,⟨(R u88 Z1156 88),(R Z5481 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2154,(R (R Z6215 u44 44) u108 108),Z2154,Z2154⟩,⟨Z3106,Z6979,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z452 65),Z4476,(R (R Z7809 u44 44) u108 108),(R u65 Z452 65)⟩,⟨Z1392,(R Z5600 u96 96),Z1392,Z1392⟩,⟨(R Z2477 u44 44),Z6512,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3260 127),(R (R Z7113 u44 44) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u78 Z708 78),Z4738,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1723,(R Z5755 u102 102),Z1723,Z1723⟩,⟨(R u113 Z2635 113),Z6695,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3534,Z7238,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z87,Z3765,(R (R Z7479 u44 44) u108 108),Z87⟩,⟨(R u88 (R u84 Z997 84) 88),Z5015,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u104 Z2007 104),Z6087,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u49 Z2920 49),Z6898,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4097,Z7693,(R u15 Z308 15)⟩,⟨Z1259,(R Z5517 u90 90),Z1259,Z1259⟩,⟨(R Z2237 u108 108),Z6318,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 (R u126 Z3153 126) 127),Z7000,(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4526 u96 96) u106 106),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u84 Z1440 84),Z5648,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2526 113),Z6548,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3298 127),Z7144,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4817 u90 90) u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1788,(R (R Z5797 u102 102) u106 106),Z1788,Z1788⟩,⟨(R u84 Z2688 84),Z6728,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3591,(R (R Z7260 u44 44) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z146,Z3832,(R (R Z7592 u44 44) u108 108),Z146⟩,⟨(R u84 Z1016 84),Z5047,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6132,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R Z2988 u62 62),Z6916,(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨Z354,Z4340,Z7728,Z354⟩,⟨Z1296,(R (R Z5540 u90 90) u96 96),Z1296,Z1296⟩,⟨Z2340,Z6410,Z2340,Z2340⟩,⟨(R u126 Z3217 126),Z7033,(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨(R Z588 u44 44),Z4578,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1494,Z5703,Z1494,Z1494⟩,⟨(R u49 Z2543 49),Z6595,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3380,Z7177,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z748 79),(R Z4857 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1828,(R Z5838 u106 106),Z1828,Z1828⟩,⟨(R u113 Z2738 113),Z6762,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3637,Z7288,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3688,Z7375,(R u65 Z27 65)⟩,⟨(R u79 Z791 79),(R Z4969 u90 90),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1897,Z5998,Z1897,Z1897⟩,⟨(R u127 Z2834 127),(R (R Z6834 u44 44) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u84 Z186 84),Z3990,Z7641,(R u84 Z186 84)⟩,⟨(R u22 Z1093 22),(R Z5454 u96 96),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R Z2130 u106 106),Z6186,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3061 127),Z6961,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4406 u90 90),Z7765,(R u1 Z414 1)⟩,⟨Z1366,(R Z5573 u90 90),Z1366,Z1366⟩,⟨Z2401,(R (R Z6476 u44 44) u108 108),Z2401,Z2401⟩,⟨(R u127 Z3248 127),Z7081,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R Z4664 u106 106),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R Z1630 u24 24),(R (R Z5734 u96 96) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2594,(R (R Z6674 u44 44) u108 108),Z2594,Z2594⟩,⟨Z3488,Z7219,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3742,Z7441,(R u1 Z44 1)⟩,⟨Z917,(R Z4991 u96 96),Z917,Z917⟩,⟨Z1942,Z6044,Z1942,Z1942⟩,⟨(R u104 Z2888 104),(R (R Z6877 u44 44) u108 108),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z239 65),Z4034,Z7674,(R u65 Z239 65)⟩,⟨(R u88 Z1162 88),Z5486,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2158 u44 44),Z6222,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3115,(R (R Z6987 u44 44) u108 108),Z3115,Z3115⟩⟩,⟨⟨Z469,(R Z4488 u106 106),Z7817,Z469⟩,⟨Z1397,(R Z5604 u96 96),Z1397,Z1397⟩,⟨(R u104 Z2495 104),Z6519,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3264,Z7118,Z3264,Z3264⟩⟩,⟨⟨(R u78 Z712 78),(R Z4744 u106 106),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1736,(R Z5759 u102 102),Z1736,Z1736⟩,⟨Z2652,Z6703,Z2652,Z2652⟩,⟨Z3543,Z7244,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3774,Z7486,(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5022 u102 102) u106 106),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2029,Z6098,Z2029,Z2029⟩,⟨(R u113 Z2940 113),Z6902,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4108,(R (R Z7700 u44 44) u108 108),(R u15 Z320 15)⟩,⟨(R Z1282 u90 90),(R Z5522 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2295,(R (R Z6331 u44 44) u108 108),Z2295,Z2295⟩,⟨(R u127 Z3164 127),(R (R Z7011 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4536 u96 96),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1465,(R (R Z5656 u96 96) u106 106),Z1465,Z1465⟩,⟨(R u113 Z2530 113),Z6555,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3320,(R (R Z7158 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z731 15),(R Z4824 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1798,(R Z5802 u102 102),Z1798,Z1798⟩,⟨(R u84 Z2692 84),Z6736,(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3596,(R (R Z7267 u44 44) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3848,Z7604,(R Z162 u20 20)⟩,⟨Z1038,Z5054,Z1038,Z1038⟩,⟨(R u104 (R Z2082 u102 102) 104),(R (R Z6150 u44 44) u108 108),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u126 Z2992 126),Z6924,(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4356,(R (R Z7736 u44 44) u108 108),(R (R Z377 u24 24) u40 40)⟩,⟨Z1300,(R Z5546 u90 90),Z1300,Z1300⟩,⟨Z2345,Z6428,Z2345,Z2345⟩,⟨(R u126 Z3221 126),Z7040,(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨Z599,(R Z4600 u102 102),Z599,Z599⟩,⟨Z1499,(R Z5714 u96 96),Z1499,Z1499⟩,⟨(R u49 Z2547 49),(R (R Z6612 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3397,Z7189,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z752 79),(R Z4871 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 Z1851 104),(R Z5850 u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2745 113),Z6783,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3644,Z7292,Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30613 ok30613)
