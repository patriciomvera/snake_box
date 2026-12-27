import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s30291 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89620398538776) (lf 57349) (lf 57349)) (node (lf 221199) (lf 900819985864507436) (lf 221199) (lf 221199)) (node (lf 105565801365660) (lf 1099000917242314812) (lf 105565801365660) (lf 105565801365660)) (node (lf 7449960495) (lf 990893079265935416) (lf 7449960495) (lf 7449960495))) (node (node (lf 900803498022609028) (lf 9664004112) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 10920940896786378440712) (lf 7527172402059630149686) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1663051) (lf 666607517547266056) (lf 1663051) (lf 1663051)) (lf 113643749955258445950812216)) (node (node (lf 10805715081) (lf 105563317338136) (lf 10805715081) (lf 10805715081)) (node (lf 64325524299827) (lf 136353267253326) (lf 64325524299827) (lf 64325524299827)) (node (lf 50033618214931) (lf 846753701128798220) (lf 50033618214931) (lf 50033618214931)) (lf 3293443)) (node (node (lf 84628054252200188107210760) (lf 10469998620) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 66524279119897) (lf 122605479329812) (lf 66524279119897) (lf 66524279119897)) (node (lf 14832853149) (lf 1098976176620077106) (lf 14832853149) (lf 14832853149)) (lf 3260753))) (node (node (node (lf 1409359877) (lf 100066497314856) (lf 1409359877) (lf 1409359877)) (node (lf 1826967) (lf 1080973869248479276) (lf 1826967) (lf 1826967)) (node (lf 12953559225) (lf 945866978798223434) (lf 12953559225) (lf 12953559225)) (node (lf 1657395039200723024) (lf 945859281747066940) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 1155085) (lf 7600959357463881646096) (lf 1155085) (lf 1155085)) (node (lf 164930771066922) (lf 900822188377571386) (lf 164930771066922) (lf 164930771066922)) (node (lf 1053962173398221003) (lf 7453232278088559411208) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 16846315739)) (node (node (lf 7748434236364146507923) (lf 1116976278794076184) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 666607518017028104) (lf 103916265447573) (lf 103916265447573)) (node (lf 2007251) (lf 90169886310420) (lf 2007251) (lf 2007251)) (lf 3211559)) (node (node (lf 6107144219) (lf 864790088797028392) (lf 6107144219) (lf 6107144219)) (node (lf 1116998273120780468) (lf 122609103831114) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 106994141370981130044981282) (lf 1098981674178215996) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490139))) (node (node (node (lf 9597689991) (lf 837769597188259894) (lf 9597689991) (lf 9597689991)) (node (lf 864779649611399312) (lf 7527172397661583638574) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 47834057990151) (lf 134148203995216) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846315699) (lf 115454627168336) (lf 16846315699) (lf 16846315699))) (node (node (lf 918820095555379338) (lf 837753097467265048) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 16174817455) (lf 136352327729216) (lf 16174817455) (lf 16174817455)) (node (lf 1810637) (lf 909801898499457032) (lf 1810637) (lf 1810637)) (lf 974943)) (node (node (lf 12147957909) (lf 10469343260) (lf 12147957909) (lf 12147957909)) (node (lf 93696104730989123407855638) (lf 666609717040283660) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164759) (lf 81370840498196) (lf 135804116164759) (lf 135804116164759)) (lf 3424565)) (node (node (lf 33537050976269) (lf 963875879145439272) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150620029098) (lf 1004403883113906214) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16577781959) (lf 11006705744) (lf 16577781959) (lf 16577781959)) (lf 3539313))) (node (node (node (lf 40134926082057) (lf 13825761358) (lf 40134926082057) (lf 40134926082057)) (node (lf 30239321546759) (lf 864790092823658548) (lf 30239321546759) (lf 30239321546759)) (node (lf 1035945575462789254) (lf 134155384815704) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16712130803)) (node (node (lf 13892706439) (lf 10200907800) (lf 13892706439) (lf 13892706439)) (node (lf 100617462112403) (lf 13422788680) (lf 100617462112403) (lf 100617462112403)) (node (lf 1071978770998018190) (lf 909817294078165004) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 9445859000902036996286)) (node (node (lf 14429642899) (lf 7600959364060951412764) (lf 14429642899) (lf 14429642899)) (node (lf 1515577) (lf 990868890211549196) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357961242) (lf 891806195714146346) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3547567)) (node (node (lf 121508719763613) (lf 16107044904) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738221977629) (lf 990889780932476978) (lf 35738221977629) (lf 35738221977629)) (node (lf 2056427) (lf 909820589123387434) (lf 2056427) (lf 2056427)) (lf 3391869)))) (node (node (node (node (lf 1106053) (lf 864780748853870616) (lf 1106053) (lf 1106053)) (node (lf 86441664369572614215221262) (lf 864793387331960876) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 516155) (lf 122608834707526) (lf 516155) (lf 516155)) (node (lf 16175194343) (lf 990893079266000952) (lf 16175194343) (lf 16175194343))) (node (node (lf 5033271307) (lf 95667175669776) (lf 5033271307) (lf 5033271307)) (node (lf 58827026571307) (lf 9150503894947532996662) (lf 58827026571307) (lf 58827026571307)) (node (lf 99740291179273090748661770) (lf 765702105733611528) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 136905775554745)) (node (node (lf 5570207763) (lf 109961363914776) (lf 5570207763) (lf 5570207763)) (node (lf 64325255864341) (lf 131955757547606) (lf 64325255864341) (lf 64325255864341)) (node (lf 12470512453668770955282) (lf 76971720179724) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 3440913)) (node (node (lf 101715094462601) (lf 102258474057768) (lf 101715094462601) (lf 101715094462601)) (node (lf 66524279021593) (lf 1098959680724262932) (lf 66524279021593) (lf 66524279021593)) (node (lf 1826911) (lf 101166076264504) (lf 1826911) (lf 1826911)) (lf 3277139))) (node (node (node (lf 11074084997) (lf 119857706909736) (lf 11074084997) (lf 11074084997)) (node (lf 2214830105) (lf 112158508154924) (lf 2214830105) (lf 2214830105)) (node (lf 12953526433) (lf 990902975072010314) (lf 12953526433) (lf 12953526433)) (node (lf 2105585) (lf 990895279094595644) (lf 2105585) (lf 2105585))) (node (node (lf 42334217707533) (lf 112159850332176) (lf 42334217707533) (lf 42334217707533)) (node (lf 11142112669538808283150) (lf 119859250413626) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1053962173398212746) (lf 6936804508817045258248) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 16846119099)) (node (node (lf 10182836931262867980292) (lf 864776894657396764) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 103915996881045) (lf 891787499385962504) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810581) (lf 6936777493816350752788) (lf 1810581) (lf 1810581)) (lf 3309867)) (node (node (lf 10537361555) (lf 98964368425000) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550665770) (lf 122609640702034) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1990891) (lf 108862657724486) (lf 1990891) (lf 1990891)) (lf 3318163))) (node (node (node (lf 11208351879) (lf 12215148598) (lf 11208351879) (lf 11208351879)) (node (lf 417827) (lf 117659421818926) (lf 417827) (lf 417827)) (node (lf 98531217821732469624815622) (lf 990907373118521426) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 68727597867061) (lf 120953259130960) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1140973579) (lf 927825091356852248) (lf 1140973579) (lf 1140973579)) (node (lf 16107700398) (lf 8043699260418551283784) (lf 16107700398) (lf 16107700398)) (node (lf 1695823) (lf 74773770731528) (lf 1695823) (lf 1695823)) (lf 2105591)) (node (node (lf 12147925125) (lf 7379508363183486566428) (lf 12147925125) (lf 12147925125)) (node (lf 135802102669491) (lf 1004393985764278284) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568553951382) (lf 846768000417103910) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3522871)) (node (node (lf 85837127663781805736280076) (lf 918844280247222312) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1548349) (lf 122606687223846) (lf 1548349) (lf 1548349)) (node (lf 66527500755017) (lf 120957285662808) (lf 66527500755017) (lf 66527500755017)) (lf 3309941))) (node (node (node (lf 84122371432583) (lf 1335420) (lf 84122371432583) (lf 84122371432583)) (node (lf 127005875364007) (lf 112162266251316) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874311) (lf 134148204068959) (lf 57729796874311) (lf 57729796874311)) (lf 16577880279)) (node (node (lf 44531361882121) (lf 7084360455804573614104) (lf 44531361882121) (lf 44531361882121)) (node (lf 102816619585683) (lf 113263388508236) (lf 102816619585683) (lf 102816619585683)) (node (lf 62127843434569) (lf 990882087370981388) (lf 62127843434569) (lf 62127843434569)) (lf 8658034801)) (node (node (lf 7896026202252887867526) (lf 9150485866255372320796) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 66524279136309) (lf 90169886367764) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029675210) (lf 990885387516477482) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3260743)) (node (node (lf 121508719730829) (lf 136347764326440) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311901) (lf 1004418177973239864) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040943787) (lf 846777890384609336) (lf 16040943787) (lf 16040943787)) (lf 3539325)))) (node (node (node (node (lf 1138823) (lf 89620666974236) (lf 1138823) (lf 1138823)) (node (lf 1564833) (lf 102262903357484) (lf 1564833) (lf 1564833)) (node (lf 1564859) (lf 122608834773062) (lf 1564859) (lf 1564859)) (node (lf 16040943791) (lf 891816085681651772) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476770955) (lf 100065222246416) (lf 11476770955) (lf 11476770955)) (node (lf 129204361715851) (lf 131953610063926) (lf 129204361715851) (lf 129204361715851)) (node (lf 129206509478091) (lf 891802895300214792) (lf 129206509478091) (lf 129206509478091)) (lf 1153058410315284664)) (node (node (lf 10403094675) (lf 9150503878454858579992) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740197) (lf 136354072559706) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 747687708029403156) (lf 14430134419) (lf 14430134419)) (lf 3293461)) (node (node (lf 101715631349897) (lf 117653515894824) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115288719513) (lf 93469494992938) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827035) (lf 101166076461112) (lf 1827035) (lf 1827035)) (lf 3424599))) (node (node (node (lf 1155205) (lf 10939760680) (lf 1155205) (lf 1155205)) (node (lf 4362346521) (lf 14630469676) (lf 4362346521) (lf 4362346521)) (node (lf 614467) (lf 115455096930384) (lf 614467) (lf 614467)) (node (lf 7718199347) (lf 990900775847329862) (lf 7718199347) (lf 7718199347))) (node (node (lf 112710479093899) (lf 131951059927056) (lf 112710479093899) (lf 112710479093899)) (node (lf 11745452199) (lf 9150485886046581620800) (lf 11745452199) (lf 11745452199)) (node (lf 51132458688525) (lf 7305757404690416893960) (lf 51132458688525) (lf 51132458688525)) (lf 114852675792889672658288700)) (node (node (lf 99516339626131) (lf 10469310492) (lf 99516339626131) (lf 99516339626131)) (node (lf 6936804533563976614036) (lf 945830694914506760) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 828743700665794580) (lf 1761367) (lf 1761367)) (lf 3457325)) (node (node (lf 12550627475) (lf 1116992771199516712) (lf 12550627475) (lf 12550627475)) (node (lf 103916399648923) (lf 120959098191964) (lf 103916399648923) (lf 103916399648923)) (node (lf 7852597349) (lf 945866983428735050) (lf 7852597349) (lf 7852597349)) (lf 3178857))) (node (node (node (lf 13356032135) (lf 1116994973108994106) (lf 13356032135) (lf 13356032135)) (node (lf 1466531) (lf 100067638165556) (lf 1466531) (lf 1466531)) (node (lf 113812943986823) (lf 1099000918718709842) (lf 113812943986823) (lf 113812943986823)) (node (lf 136905641320629) (lf 1098999263142838360) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5301985295) (lf 1116976278524985368) (lf 5301985295) (lf 5301985295)) (node (lf 16107700368) (lf 113263120072776) (lf 16107700368) (lf 16107700368)) (node (lf 43435743043599) (lf 666609716033650700) (lf 43435743043599) (lf 43435743043599)) (lf 2056439)) (node (node (lf 5838675991) (lf 7379535384781250838556) (lf 5838675991) (lf 5838675991)) (node (lf 100617327796375) (lf 909804096918732812) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106505241) (lf 945847192219435046) (lf 48934106505241) (lf 48934106505241)) (lf 3473723)) (node (node (lf 103914386186381) (lf 109959484866600) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311931) (lf 91266445205542) (lf 68723839311931) (lf 68723839311931)) (node (lf 66527500509225) (lf 1098999266364260444) (lf 66527500509225) (lf 66527500509225)) (lf 3424633))) (node (node (node (lf 110510650499205) (lf 9150269686876188377104) (lf 110510650499205) (lf 110510650499205)) (node (lf 1035927981531652258) (lf 119858847760436) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729259986953) (lf 6789032397843495747592) (lf 57729259986953) (lf 57729259986953)) (lf 16577650871)) (node (node (lf 10035389081661512728588) (lf 7084369463003828371480) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 8929043885775664726162) (lf 119860458373196) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535388905489) (lf 747674510937079820) (lf 44535388905489) (lf 44535388905489)) (lf 17249018049)) (node (node (lf 48929945329673) (lf 112160655638556) (lf 48929945329673) (lf 48929945329673)) (node (lf 31339772715033) (lf 891794096455729172) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956382669815962) (lf 846774597486870578) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3195211)) (node (node (lf 8117414157133615939724) (lf 819754091852234796) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570745373) (lf 105015709335608) (lf 68723570745373) (lf 68723570745373)) (node (lf 16108044492) (lf 9002857885863061717048) (lf 16108044492) (lf 16108044492)) (lf 3539327)))) (node (node (node (node (lf 1335435) (lf 864780749122306076) (lf 1335435) (lf 1335435)) (node (lf 1564827) (lf 1116998268757737516) (lf 1564827) (lf 1564827)) (node (lf 11806492703664705601592) (lf 1098987168514957382) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8855513644349823500462) (lf 945859281344397372) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476885643) (lf 7379562399781945344016) (lf 11476885643) (lf 11476885643)) (node (lf 1053937981793255562) (lf 7527136375461634375738) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 129207314800843) (lf 90169081004040) (lf 129207314800843) (lf 129207314800843)) (lf 2056315)) (node (node (lf 14161207443) (lf 131951596797976) (lf 14161207443) (lf 14161207443)) (node (lf 134702859460787) (lf 16107143280) (lf 134702859460787) (lf 134702859460787)) (node (lf 1089990970954113170) (lf 846766899831734292) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 3490073)) (node (node (lf 828746454143238280) (lf 8321859624) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 136902151184565) (lf 105015978262588) (lf 136902151184565) (lf 136902151184565)) (node (lf 876645) (lf 103365099520060) (lf 876645) (lf 876645)) (lf 3227993))) (node (node (node (lf 1105927) (lf 11678277678) (lf 1105927) (lf 1105927)) (node (lf 12953329821) (lf 1117024657037197356) (lf 12953329821) (lf 12953329821)) (node (lf 1679493) (lf 120952655151184) (lf 1679493) (lf 1679493)) (node (lf 16443662515) (lf 108858631192646) (lf 16443662515) (lf 16443662515))) (node (node (lf 112710479093893) (lf 85772107743256) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040452263) (lf 113262583201856) (lf 16040452263) (lf 16040452263)) (node (lf 13758980237) (lf 846751503716155400) (lf 13758980237) (lf 13758980237)) (lf 1056879)) (node (node (lf 99516339658901) (lf 810733698323677212) (lf 99516339658901) (lf 99516339658901)) (node (lf 9002857884217955877012) (lf 990866691188293640) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215052822) (lf 9002857866071852417044) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3440943)) (node (node (lf 14698373275) (lf 12482723880) (lf 14698373275) (lf 14698373275)) (node (lf 138001394393243) (lf 14966620264) (lf 138001394393243) (lf 138001394393243)) (node (lf 7449927751) (lf 1098989370759610442) (lf 7449927751) (lf 7449927751)) (lf 3375473))) (node (node (node (lf 13745036271621) (lf 105564056027200) (lf 13745036271621) (lf 13745036271621)) (node (lf 1368103) (lf 837768495059386420) (lf 1368103) (lf 1368103)) (node (lf 127007486173319) (lf 6980100184) (lf 127007486173319) (lf 127007486173319)) (lf 2023543)) (node (node (lf 13892722831) (lf 819738698689380376) (lf 13892722831) (lf 13892722831)) (node (lf 32439284424723) (lf 119860189937736) (lf 32439284424723) (lf 32439284424723)) (node (lf 113813078204559) (lf 801730903021076492) (lf 113813078204559) (lf 113813078204559)) (lf 2023663)) (node (node (lf 10268893319) (lf 7379562406379015110684) (lf 10268893319) (lf 10268893319)) (node (lf 9076653869361651925158) (lf 945832893937762316) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549287205854838808) (lf 1098969579550310438) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3440961)) (node (node (lf 103914654638229) (lf 1117005965339246632) (lf 103914654638229) (lf 103914654638229)) (node (lf 33539064438813) (lf 93464864423978) (lf 33539064438813) (lf 33539064438813)) (node (lf 108807751456828358694338600) (lf 846767995316830246) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3539321))) (node (node (node (lf 7379382255801213173892) (lf 79167790317584) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 57728185999399) (lf 102266795671606) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333745161) (lf 8117197971152999383048) (lf 57730333745161) (lf 57730333745161)) (lf 66528306077753)) (node (node (lf 9731956873) (lf 9150404799263056248856) (lf 9731956873) (lf 9731956873)) (node (lf 33538930286643) (lf 117661569302606) (lf 33538930286643) (lf 33538930286643)) (node (lf 12396576851988690042896) (lf 8117396131735627300876) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3187075)) (node (node (lf 84626873552489231146975240) (lf 119857237147676) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35737953542169) (lf 81370236452884) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718605853) (lf 945853789289201714) (lf 68725718605853) (lf 68725718605853)) (lf 3490127)) (node (node (lf 270359) (lf 918833285130780716) (lf 270359) (lf 270359)) (node (lf 106115557138589) (lf 103360469073980) (lf 106115557138589) (lf 106115557138589)) (node (lf 1966284) (lf 909828285704781880) (lf 1966284) (lf 1966284)) (lf 819744752043212816))))) (node (node (node (node (node (lf 155653) (lf 810737553325326360) (lf 155653) (lf 155653)) (node (lf 778267) (lf 12214255660) (lf 778267) (lf 778267)) (node (lf 103916332548252) (lf 909835982755938374) (lf 103916332548252) (lf 103916332548252)) (node (lf 7449927727) (lf 101162049732664) (lf 7449927727) (lf 7449927727))) (node (node (lf 1138699) (lf 1116971880478474256) (lf 1138699) (lf 1138699)) (node (lf 1333122668064743432) (lf 109963377180726) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 50033081294923) (lf 8117233999950018412552) (lf 50033081294923) (lf 50033081294923)) (lf 113643491687329514818043960)) (node (node (lf 720655664502898824) (lf 9150449835259330035736) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 64324987412501) (lf 13825441870) (lf 64324987412501) (lf 64324987412501)) (node (lf 12470512453668972421186) (lf 846753701665669132) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 3318163)) (node (node (lf 84628054252200188107194376) (lf 9150666010240467468316) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 35737953443865) (lf 1004423673115541524) (lf 35737953443865) (lf 35737953443865)) (node (lf 121510733389981) (lf 846777896021753912) (lf 121510733389981) (lf 121510733389981)) (lf 3162451))) (node (node (node (lf 1409392645) (lf 105564055535656) (lf 1409392645) (lf 1409392645)) (node (lf 1564815) (lf 1117002666804314156) (lf 1564815) (lf 1564815)) (node (lf 141300197728441) (lf 1004418179181199434) (lf 141300197728441) (lf 141300197728441)) (node (lf 13577380161132323209296) (lf 990895278289256508) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 24740152582149) (lf 109960827043856) (lf 24740152582149) (lf 24740152582149)) (node (lf 1351112876580225036) (lf 112162668904506) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 981897982156300426) (lf 747672311913824264) (lf 981897982156300426) (lf 981897982156300426)) (lf 16846315707)) (node (node (lf 1220629) (lf 85764860084252) (lf 1220629) (lf 1220629)) (node (lf 134702859493557) (lf 1004384089891045384) (lf 134702859493557) (lf 134702859493557)) (node (lf 1728661) (lf 90169886441492) (lf 1728661) (lf 1728661)) (lf 3375401)) (node (node (lf 3959644179) (lf 900818886352863272) (lf 3959644179) (lf 3959644179)) (node (lf 1116994424628740248) (lf 11006632016) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1925351) (lf 909835987386449990) (lf 1925351) (lf 1925351)) (lf 3178845))) (node (node (node (lf 10134560903) (lf 864791194952532022) (lf 10134560903) (lf 10134560903)) (node (lf 1335331) (lf 109962840309806) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768226848834) (lf 134155384815696) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16309182643) (lf 120952453791824) (lf 16309182643) (lf 16309182643))) (node (node (lf 918820095354028164) (lf 864774695634141208) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 16174669969) (lf 12885917760) (lf 16174669969) (lf 16174669969)) (node (lf 14832738445) (lf 74772696924168) (lf 14832738445) (lf 14832738445)) (lf 909407)) (node (node (lf 99516339626117) (lf 85770228826140) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407757334) (lf 1004384090159480844) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804116066455) (lf 765703207124287526) (lf 135804116066455) (lf 135804116066455)) (lf 3359031)) (node (node (lf 51129237020685) (lf 12885426216) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227824150620029082) (lf 1004411579695415334) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16577781927) (lf 134151425392720) (lf 16577781927) (lf 16577781927)) (lf 3178869))) (node (node (node (lf 79791760605869319544422404) (lf 14362632278) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 56628540153895) (lf 109963242962996) (lf 56628540153895) (lf 56628540153895)) (node (lf 1035945575865442438) (lf 1098999263142862940) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 16712130791)) (node (node (lf 13892968591) (lf 1080947480969183256) (lf 13892968591) (lf 13892968591)) (node (lf 133602945179827) (lf 1117002667073142856) (lf 133602945179827) (lf 133602945179827)) (node (lf 44535523156041) (lf 90169349373964) (lf 44535523156041) (lf 44535523156041)) (lf 8658067577)) (node (node (lf 12282159239) (lf 7896107269240841109532) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558581) (lf 1004423672578670604) (lf 35737953558581) (lf 35737953558581)) (node (lf 104576584825608357357895706) (lf 909820594223661098) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3162439)) (node (node (lf 103914386137229) (lf 16643981352) (lf 103914386137229) (lf 103914386137229)) (node (lf 68723839311925) (lf 1098976173398679602) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925323) (lf 6936804531906789441586) (lf 1925323) (lf 1925323)) (lf 3416479)))) (node (node (node (node (lf 1138821) (lf 981874339165716504) (lf 1138821) (lf 1138821)) (node (lf 1319067) (lf 900822184887795756) (lf 1319067) (lf 1319067)) (node (lf 516151) (lf 945864779774967878) (lf 516151) (lf 516151)) (node (lf 16175194319) (lf 101162049798200) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033517067) (lf 7527082309176361648144) (lf 5033517067) (lf 5033517067)) (node (lf 90068884532266470469812234) (lf 113261912113206) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99740291233316286277107722) (lf 801730902752641032) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 141303956283577)) (node (node (lf 3422773267) (lf 9150485864056349065240) (lf 3422773267) (lf 3422773267)) (node (lf 64325524299797) (lf 136353804124246) (lf 64325524299797) (lf 64325524299797)) (node (lf 102158438020456222074355730) (lf 990868890010124300) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 3457297)) (node (node (lf 88520954912905) (lf 105557411594280) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115288719541) (lf 1099000914557960212) (lf 106115288719541) (lf 106115288719541)) (node (lf 778331) (lf 945857087824085048) (lf 778331) (lf 778331)) (lf 3293523))) (node (node (node (lf 1122437) (lf 1335336) (lf 1122437) (lf 1122437)) (node (lf 2214830097) (lf 13825065004) (lf 2214830097) (lf 2214830097)) (node (lf 17248559289) (lf 1004423676739420234) (lf 17248559289) (lf 17248559289)) (node (lf 1990771) (lf 1098981670956892220) (lf 1990771) (lf 1990771))) (node (node (lf 42334217805837) (lf 113259361976336) (lf 42334217805837) (lf 42334217805837)) (node (lf 11142328850567594852390) (lf 136351925076026) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1679437) (lf 828737103596027912) (lf 1679437) (lf 1679437)) (lf 1130536563082215610)) (node (node (lf 86321931657363) (lf 900805692213231644) (lf 86321931657363) (lf 86321931657363)) (node (lf 134702859460773) (lf 1004411577682149384) (lf 134702859460773) (lf 134702859460773)) (node (lf 16443482261) (lf 6936804515414115024916) (lf 16443482261) (lf 16443482261)) (lf 3375405)) (node (node (lf 10537361547) (lf 864791188308672552) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124558541550665754) (lf 12819136600) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925283) (lf 108862657855558) (lf 1925283) (lf 1925283)) (lf 3514795))) (node (node (node (lf 13355835527) (lf 100066497888310) (lf 13355835527) (lf 13355835527)) (node (lf 1351843) (lf 136351119769646) (lf 1351843) (lf 1351843)) (node (lf 98531217821735768159698950) (lf 1004423677276291154) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13724918087124272316468) (lf 134148204068944) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1140973575) (lf 981868287690604568) (lf 1140973575) (lf 1140973575)) (node (lf 16107552912) (lf 112163608428616) (lf 16107552912) (lf 16107552912)) (node (lf 44535523139655) (lf 1098953083654438920) (lf 44535523139655) (lf 44535523139655)) (lf 2105583)) (node (node (lf 6641530511650192507012) (lf 98966515908636) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107859607) (lf 801717705861644300) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568553853078) (lf 891803996690890790) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3359035)) (node (node (lf 86322065875085) (lf 927851479636181032) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738222026805) (lf 1004418176765280294) (lf 35738222026805) (lf 35738222026805)) (node (lf 66528037642313) (lf 11006705752) (lf 66528037642313) (lf 66528037642313)) (lf 3252619))) (node (node (node (lf 110510650499207) (lf 684626311150501904) (lf 110510650499207) (lf 110510650499207)) (node (lf 127005338427527) (lf 918833288352202804) (lf 127005338427527) (lf 127005338427527)) (node (lf 44535120453641) (lf 5460866824533992112136) (lf 44535120453641) (lf 44535120453641)) (lf 16577880247)) (node (node (lf 44532435656717) (lf 7379508360984463310872) (lf 44532435656717) (lf 44532435656717)) (node (lf 133603213631667) (lf 8043744298613848326220) (lf 133603213631667) (lf 133603213631667)) (node (lf 44535523123217) (lf 90169349570572) (lf 44535523123217) (lf 44535523123217)) (lf 8658034753)) (node (node (lf 1253401) (lf 900805695703154716) (lf 1253401) (lf 1253401)) (node (lf 35737953558569) (lf 122606553563156) (lf 35737953558569) (lf 35737953558569)) (node (lf 8191345281055680184474) (lf 93469495066666) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3293511)) (node (node (lf 6936696433977169445004) (lf 900815587817930796) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 33538661785629) (lf 105015709204536) (lf 33538661785629) (lf 33538661785629)) (node (lf 16846250155) (lf 846777890921480248) (lf 16846250155) (lf 16846250155)) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 810737553593761820) (lf 1204359) (lf 1204359)) (node (lf 1826977) (lf 900825483422728236) (lf 1826977) (lf 1826977)) (node (lf 1564855) (lf 990900776048754758) (lf 1564855) (lf 1564855)) (node (lf 16040911055) (lf 891816087292264508) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624254603) (lf 7084387473004291375120) (lf 13624254603) (lf 13624254603)) (node (lf 129205167022219) (lf 136351656640566) (lf 129205167022219) (lf 129205167022219)) (node (lf 113813212455051) (lf 909817293809729544) (lf 113813212455051) (lf 113813212455051)) (lf 136905708437688)) (node (node (lf 12013707411) (lf 113259898847256) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740181) (lf 14630748250) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309248211) (lf 765702106538917908) (lf 16309248211) (lf 16309248211)) (lf 3326229)) (node (node (lf 6789122479188201341064) (lf 360488) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 136902151184567) (lf 122607493218354) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827031) (lf 1098979475154960440) (lf 1827031) (lf 1827031)) (lf 3490135))) (node (node (node (lf 11074183301) (lf 98966985670700) (lf 11074183301) (lf 11074183301)) (node (lf 4362346513) (lf 16107044908) (lf 4362346513) (lf 4362346513)) (node (lf 680003) (lf 122609640030288) (lf 680003) (lf 680003)) (node (lf 16577896691) (lf 945864779305205830) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321394720901) (lf 136349106503696) (lf 86321394720901) (lf 86321394720901)) (node (lf 11745452175) (lf 900825486912454720) (lf 11745452175) (lf 11745452175)) (node (lf 51132727140365) (lf 846751502105542664) (lf 51132727140365) (lf 51132727140365)) (lf 14020102025499227422780)) (node (node (lf 10537312403) (lf 1080949679992406044) (lf 10537312403) (lf 10537312403)) (node (lf 9002857885867424759972) (lf 1004418174752014344) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106587207) (lf 828743701202665492) (lf 48934106587207) (lf 48934106587207)) (lf 3506477)) (node (node (lf 14698111123) (lf 864793387331960872) (lf 14698111123) (lf 14698111123)) (node (lf 138001394393267) (lf 120957285687388) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892455) (lf 111061680980042) (lf 1892455) (lf 1892455)) (lf 3260777))) (node (node (node (lf 7305658333200028598407) (lf 102265521143866) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11074289796) (lf 7084387492795500675124) (lf 11074289796) (lf 11074289796)) (node (lf 127008023060679) (lf 120952655151192) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443662517) (lf 134148204068952) (lf 16443662517) (lf 16443662517))) (node (node (lf 9731956875) (lf 83571205537816) (lf 9731956875) (lf 9731956875)) (node (lf 1466419) (lf 8043744296414825070664) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465358) (lf 666609716570521612) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2056431)) (node (node (lf 3691175955) (lf 7527109337371195686940) (lf 3691175955) (lf 3691175955)) (node (lf 135801968418983) (lf 1004413776973873164) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526426882073) (lf 91270471680038) (lf 66526426882073) (lf 66526426882073)) (lf 3350935)) (node (node (lf 121506572230797) (lf 13690830888) (lf 121506572230797) (lf 121506572230797)) (node (lf 33539064504365) (lf 122606687420454) (lf 33539064504365) (lf 33539064504365)) (node (lf 108807751488355205487820872) (lf 134151425392744) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3449251))) (node (node (node (lf 110511187370117) (lf 7379400270195359711248) (lf 110511187370117) (lf 110511187370117)) (node (lf 1035923583015338118) (lf 131953475846196) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333810761) (lf 6936606350433440595976) (lf 57730333810761) (lf 57730333810761)) (lf 9150697582724241866934)) (node (node (lf 10035389081661512728584) (lf 7379517368183718068248) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 8929061900174174208146) (lf 131955086458956) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 62127843418129) (lf 6936804511016068513804) (lf 62127843418129) (lf 62127843418129)) (lf 17248952513)) (node (node (lf 48932092846101) (lf 8043708243428550230044) (lf 48932092846101) (lf 48932092846101)) (node (lf 66524279136297) (lf 1004411578487455764) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810525) (lf 891810593760657458) (lf 1810525) (lf 1810525)) (lf 3244363)) (node (node (lf 8117414155484147122316) (lf 837768490630152236) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557187765) (lf 1098983324787834936) (lf 106115557187765) (lf 106115557187765)) (node (lf 1966314) (lf 891813887195267128) (lf 1966314) (lf 1966314)) (lf 100066497421366)))) (node (node (node (node (lf 1335443) (lf 10940022812) (lf 1335443) (lf 1335443)) (node (lf 1826971) (lf 105561438289964) (lf 1826971) (lf 1826971)) (node (lf 96718788228421268288241696) (lf 1099000917913403462) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1974385) (lf 103359999246396) (lf 1974385) (lf 1974385))) (node (node (lf 13624369291) (lf 105562780467216) (lf 13624369291) (lf 13624369291)) (node (lf 1053944578863022218) (lf 105565599039546) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 120410416439435) (lf 990882087102545928) (lf 120410416439435) (lf 120410416439435)) (lf 8389615707)) (node (node (lf 12013756563) (lf 136349643374616) (lf 12013756563) (lf 12013756563)) (node (lf 134702322573477) (lf 16644014200) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810643) (lf 891802896105521172) (lf 1810643) (lf 1810643)) (lf 3490077)) (node (node (lf 828750302635278472) (lf 900815587817930792) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 136901614280857) (lf 122608164307004) (lf 136901614280857) (lf 136901614280857)) (node (lf 876647) (lf 103365099585596) (lf 876647) (lf 876647)) (lf 3277145))) (node (node (node (lf 2617319431) (lf 819754099167117364) (lf 2617319431) (lf 2617319431)) (node (lf 10805780625) (lf 98967723868206) (lf 10805780625) (lf 10805780625)) (node (lf 13691846788) (lf 122610311200848) (lf 13691846788) (lf 13691846788)) (node (lf 16577880275) (lf 111056580640842) (lf 16577880275) (lf 16577880275))) (node (node (lf 702640716170477700) (lf 83565836828696) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040452239) (lf 117660629778496) (lf 16040452239) (lf 16040452239)) (node (lf 14832738507) (lf 7748524298456525225992) (lf 14832738507) (lf 14832738507)) (lf 1056863)) (node (node (lf 10537345173) (lf 864776894657429532) (lf 10537345173) (lf 10537345173)) (node (lf 9002857885867424645268) (lf 1004423672310235144) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038389123694614) (lf 81369766690836) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3457327)) (node (node (lf 8043618171440365453450) (lf 102262903357480) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001260109995) (lf 134151425392735) (lf 138001260109995) (lf 138001260109995)) (node (lf 6912794663) (lf 115459727442000) (lf 6912794663) (lf 6912794663)) (lf 3441009))) (node (node (node (lf 22541666230281) (lf 13423108168) (lf 22541666230281) (lf 22541666230281)) (node (lf 30239724216359) (lf 7379562419573154644020) (lf 30239724216359) (lf 30239724216359)) (node (lf 1035945575865450695) (lf 14966128728) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 8121147479)) (node (node (lf 11745222795) (lf 864774695634173976) (lf 11745222795) (lf 11745222795)) (node (lf 92487031301390908245950482) (lf 9150566955237920948296) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1071978770998051014) (lf 828752500785348620) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 2023647)) (node (node (lf 12282175639) (lf 7527136358968959959068) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651925142) (lf 1004418175020449804) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691900403601495359512) (lf 801734203166572586) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3473729)) (node (node (lf 121506840682645) (lf 14362001448) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570860077) (lf 891810589130145842) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925227) (lf 91266445148198) (lf 1925227) (lf 1925227)) (lf 3187075))) (node (node (node (lf 900799099506311300) (lf 810727101253877776) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 57727112241161) (lf 7379562420672666271798) (lf 57727112241161) (lf 57727112241161)) (node (lf 12101532535098593320968) (lf 630578721601978376) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 66528305946681)) (node (node (lf 88520417976457) (lf 7379535382582227583000) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339638579221) (lf 9150548944137946316878) (lf 31339638579221) (lf 31339638579221)) (node (lf 101553901283135817486237712) (lf 828739304229896204) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3195139)) (node (node (lf 84628054144109948558278664) (lf 9150566931048665137180) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 66524816023605) (lf 122605479264276) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718491165) (lf 97867541446706) (lf 68725718491165) (lf 68725718491165)) (lf 3178833)) (node (node (lf 270351) (lf 12080021548) (lf 270351) (lf 270351)) (node (lf 864795044787683484) (lf 990895278490615868) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1957999) (lf 8117477220718175928376) (lf 1957999) (lf 1957999)) (lf 837759150552727568))))) (node (node (node (node (node (lf 155659) (lf 819744752580083736) (lf 155659) (lf 155659)) (node (lf 188431) (lf 1080963973643681836) (lf 188431) (lf 188431)) (node (lf 105565801316508) (lf 1004413780866187334) (lf 105565801316508) (lf 105565801316508)) (node (lf 7449731119) (lf 1098979471933440056) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812045835) (lf 900799095143497744) (lf 1812045835) (lf 1812045835)) (node (lf 1400875) (lf 9150485880549023481910) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385855918146) (lf 666607518621007880) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 113643749955258445145505848)) (node (node (lf 1204243) (lf 7527172385566955733016) (lf 1204243) (lf 1204243)) (node (lf 33538930286613) (lf 119861129461846) (lf 33538930286613) (lf 33538930286613)) (node (lf 12470404365078690807826) (lf 891789697939456012) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3227913)) (node (node (lf 84122774184073) (lf 98959536521256) (lf 84122774184073) (lf 84122774184073)) (node (lf 66524816023593) (lf 105013293416468) (lf 66524816023593) (lf 66524816023593)) (node (lf 14832738461) (lf 891813892295540792) (lf 14832738461) (lf 14832738461)) (lf 3195219))) (node (node (node (lf 9463472261) (lf 112161125400616) (lf 9463472261) (lf 9463472261)) (node (lf 1826959) (lf 109959484866604) (lf 1826959) (lf 1826959)) (node (lf 12953559201) (lf 111057050468426) (lf 12953559201) (lf 12953559201)) (node (lf 1657395039200673872) (lf 103361073053756) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 24740957921293) (lf 8855337954478412857360) (lf 24740957921293) (lf 24740957921293)) (node (lf 164930771066892) (lf 918836586887086138) (lf 164930771066892) (lf 164930771066892)) (node (lf 1053955576194228362) (lf 6789167505832317108232) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 16846250203)) (node (node (lf 29139004497941) (lf 810733698323644444) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973625493) (lf 122606553464840) (lf 101716973625493) (lf 101716973625493)) (node (lf 16443400341) (lf 1098968478964940820) (lf 16443400341) (lf 16443400341)) (lf 3424553)) (node (node (lf 3959644171) (lf 12080021544) (lf 3959644171) (lf 3959644171)) (node (lf 1116998273120780440) (lf 14966620240) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1990887) (lf 108862657658950) (lf 1990887) (lf 1990887)) (lf 3244381))) (node (node (node (lf 11208302727) (lf 900819991971561526) (lf 11208302727) (lf 11208302727)) (node (lf 319523) (lf 112161863598126) (lf 319523) (lf 319523)) (node (lf 98530627489893313900199942) (lf 115455096979538) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224480056519836713138) (lf 6980042832) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 918820095555379332) (lf 900803493189976088) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16174817425) (lf 7600977402648716738632) (lf 16174817425) (lf 16174817425)) (node (lf 1679501) (lf 990866690986868744) (lf 1679501) (lf 1679501)) (lf 115457138689183988937637950)) (node (node (lf 10537312389) (lf 6862999529118679597084) (lf 10537312389) (lf 10537312389)) (node (lf 101717107957927) (lf 90169349496844) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553951430) (lf 801732004143317030) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3424567)) (node (node (lf 51131384569877) (lf 1116998268757737512) (lf 51131384569877) (lf 51131384569877)) (node (lf 9224227824150619963546) (lf 1004413778718703654) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15503777959) (lf 115459727622226) (lf 15503777959) (lf 15503777959)) (lf 3195253))) (node (node (node (lf 79791760605869320014209030) (lf 14631067738) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 88859811084653856798556166) (lf 8855337974269622157364) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 1099000919389798492) (lf 1646665) (lf 1646665)) (lf 16712130775)) (node (node (lf 7600842263877932630150) (lf 1116976278525018136) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 102816485367955) (lf 7896134317226884448332) (lf 102816485367955) (lf 102816485367955)) (node (lf 62127843434573) (lf 945846091097194508) (lf 62127843434573) (lf 62127843434573)) (lf 8658067569)) (node (node (lf 14429642887) (lf 109961632350236) (lf 14429642887) (lf 14429642887)) (node (lf 31339772813353) (lf 105012756545548) (lf 31339772813353) (lf 31339772813353)) (node (lf 104576584825607806998102042) (lf 93469494870058) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3211591)) (node (node (lf 121506572181645) (lf 1015848) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738221912093) (lf 1004411580903374904) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925291) (lf 9002857882564526833714) (lf 1925291) (lf 1925291)) (lf 3473789)))) (node (node (node (node (lf 1204357) (lf 10939990040) (lf 1204357) (lf 1204357)) (node (lf 1319063) (lf 918836583665713196) (lf 1319063) (lf 1319063)) (node (lf 516143) (lf 1004418178912763974) (lf 516143) (lf 516143)) (node (lf 16175194287) (lf 990893080071340088) (lf 16175194287) (lf 16175194287))) (node (node (lf 9597722763) (lf 98965710602256) (lf 9597722763) (lf 9597722763)) (node (lf 102816082649227) (lf 117659958689846) (lf 102816082649227) (lf 102816082649227)) (node (lf 99740291233317385788735498) (lf 828752500516913160) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 140754200477940)) (node (node (lf 5570453523) (lf 900803496679899160) (lf 5570453523) (lf 5570453523)) (node (lf 11363716799950966136852) (lf 14362312790) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14698602707) (lf 990868890010189836) (lf 14698602707) (lf 14698602707)) (lf 3490065)) (node (node (lf 101715631349909) (lf 109955994976296) (lf 101715631349909) (lf 101715631349909)) (node (lf 101717107974297) (lf 105014501867558) (lf 101717107974297) (lf 101717107974297)) (node (lf 778327) (lf 101166076330040) (lf 778327) (lf 778327)) (lf 3342675))) (node (node (node (lf 10000375941) (lf 548904) (lf 10000375941) (lf 10000375941)) (node (lf 4362346525) (lf 1080977167783411756) (lf 4362346525) (lf 4362346525)) (node (lf 9445602264933595545760) (lf 1098989367538212938) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7852679251) (lf 909835982286176326) (lf 7852679251) (lf 7852679251))) (node (node (lf 86321394720907) (lf 117657408552976) (lf 86321394720907) (lf 86321394720907)) (node (lf 11142328850567594852366) (lf 12483264570) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132727140427) (lf 828737104132898824) (lf 51132727140427) (lf 51132727140427)) (lf 68727329235005)) (node (node (lf 99516071190675) (lf 927827290380107804) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702859460757) (lf 1004413776705437704) (lf 134702859460757) (lf 134702859460757)) (node (lf 2007189) (lf 7305739396888977145876) (lf 2007189) (lf 2007189)) (lf 3391789)) (node (node (lf 12550643867) (lf 900819985864507432) (lf 12550643867) (lf 12550643867)) (node (lf 94905178124558541550600218) (lf 11006632024) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990819) (lf 1098987171736354886) (lf 1990819) (lf 1990819)) (lf 3309923))) (node (node (node (lf 11208417415) (lf 864793393975787578) (lf 11208417415) (lf 11208417415)) (node (lf 1368227) (lf 7379517383576880857140) (lf 1368227) (lf 1368227)) (node (lf 118211393167559) (lf 115455701016658) (lf 118211393167559) (lf 118211393167559)) (node (lf 13724936101522781798452) (lf 115455700959314) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3154255887) (lf 10200875032) (lf 3154255887) (lf 3154255887)) (node (lf 131954281660560) (lf 7896134315027861192776) (lf 131954281660560) (lf 131954281660560)) (node (lf 61028331806795) (lf 990866691792273416) (lf 61028331806795) (lf 61028331806795)) (lf 2105567)) (node (node (lf 1237015) (lf 810733703155580956) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 891789698409218060) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 909818395200405542) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391803)) (node (node (lf 103914386186389) (lf 13422362664) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738222026797) (lf 122606687289382) (lf 35738222026797) (lf 35738222026797)) (node (lf 66528037642281) (lf 134151425392728) (lf 66528037642281) (lf 66528037642281)) (lf 3375481))) (node (node (node (lf 110511187370119) (lf 7526956208386795044880) (lf 110511187370119) (lf 110511187370119)) (node (lf 127005875298439) (lf 113261777895476) (lf 127005875298439) (lf 127005875298439)) (node (lf 57730333745223) (lf 738667313829609480) (lf 57730333745223) (lf 57730333745223)) (lf 16577781975)) (node (node (lf 10035172900632860393480) (lf 7896017195049270280216) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 6863008549520194945170) (lf 117661435084876) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62127843434513) (lf 1098968478428069900) (lf 62127843434513) (lf 62127843434513)) (lf 8657969217)) (node (node (lf 48929945346057) (lf 7896125283639350624284) (lf 48929945346057) (lf 48929945346057)) (node (lf 35737953558553) (lf 1004396185324437524) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956933029675162) (lf 1098971778573565994) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3490121)) (node (node (lf 8117288054694580748428) (lf 11677319212) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 68723570810925) (lf 101161445818424) (lf 68723570810925) (lf 68723570810925)) (node (lf 15772246187) (lf 8117414170323392626744) (lf 15772246187) (lf 15772246187)) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 819744752848519196) (lf 1335431) (lf 1335431)) (node (lf 1269911) (lf 918839882200645676) (lf 1269911) (lf 1269911)) (node (lf 1564847) (lf 1004423676470984774) (lf 1564847) (lf 1564847)) (node (lf 16040911023) (lf 909830484191166524) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476787339) (lf 102264245534736) (lf 11476787339) (lf 11476787339)) (node (lf 837765199679471754) (lf 12214829110) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 129207314784459) (lf 90169080938504) (lf 129207314784459) (lf 129207314784459)) (lf 140754200477880)) (node (node (lf 14161191059) (lf 117657945423896) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025331) (lf 1117012562677792858) (lf 134702591025331) (lf 134702591025331)) (node (lf 14698569875) (lf 801730903557947412) (lf 14698569875) (lf 14698569875)) (lf 3375385)) (node (node (lf 720660063086346376) (lf 131948911886376) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 136901614297241) (lf 105015709827128) (lf 136901614297241) (lf 136901614297241)) (node (lf 1827023) (lf 891816091318796348) (lf 1827023) (lf 1827023)) (lf 3178841))) (node (node (node (lf 1220741) (lf 105564055535660) (lf 1220741) (lf 1220741)) (node (lf 10805813401) (lf 16643981356) (lf 10805813401) (lf 10805813401)) (node (lf 1679561) (lf 6376063056) (lf 1679561) (lf 1679561)) (node (lf 16846332147) (lf 945864780378947654) (lf 16846332147) (lf 16846332147))) (node (node (lf 112709673787525) (lf 9664692240) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040452267) (lf 112163071557696) (lf 16040452267) (lf 16040452267)) (node (lf 14832738507) (lf 846751502642413576) (lf 14832738507) (lf 14832738507)) (lf 14020102025498824769596)) (node (node (lf 12147925139) (lf 1116978477548240924) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424759956) (lf 74773166751752) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103366625961301253300994070) (lf 846758099175309332) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3359023)) (node (node (lf 12550627467) (lf 900822184887795752) (lf 12550627467) (lf 12550627467)) (node (lf 103916399583387) (lf 122610311790684) (lf 103916399583387) (lf 103916399583387)) (node (lf 7047274567) (lf 990902979702521930) (lf 7047274567) (lf 7047274567)) (lf 3309929))) (node (node (node (lf 1122313) (lf 900825489529700416) (lf 1122313) (lf 1122313)) (node (lf 98967120789636) (lf 7379535397975390371892) (lf 98967120789636) (lf 98967120789636)) (node (lf 118210990497927) (lf 122610311200856) (lf 118210990497927) (lf 118210990497927)) (node (lf 16712114357) (lf 1098999263142936668) (lf 16712114357) (lf 16712114357))) (node (node (lf 9731956871) (lf 783709901133545496) (lf 9731956871) (lf 9731956871)) (node (lf 32439284441139) (lf 117661166649416) (lf 32439284441139) (lf 32439284441139)) (node (lf 100949364644900102929432590) (lf 747687707492532236) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2056415)) (node (node (lf 5838921751) (lf 102265050841116) (lf 5838921751) (lf 5838921751)) (node (lf 135801968320663) (lf 76972189941772) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426767385) (lf 990883188493221926) (lf 66526426767385) (lf 66526426767385)) (lf 3375425)) (node (node (lf 121508719730843) (lf 112158508154920) (lf 121508719730843) (lf 121508719730843)) (node (lf 33539064504349) (lf 1099000915765919782) (lf 33539064504349) (lf 33539064504349)) (node (lf 108807751488355205487820840) (lf 765703202024013862) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3473785))) (node (node (node (lf 110511187435657) (lf 7895909104260166680592) (lf 110511187435657) (lf 110511187435657)) (node (lf 1035927981061849222) (lf 136351522422836) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852041) (lf 7305541231908302716936) (lf 48933703852041) (lf 48933703852041)) (lf 2039929)) (node (node (lf 10035389081661512712200) (lf 7527091320773662916632) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 8929061901273685835922) (lf 136353133035596) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62127843385361) (lf 828739302619283468) (lf 62127843385361) (lf 62127843385361)) (lf 141303889133760)) (node (node (lf 48930482233353) (lf 113260167282716) (lf 48930482233353) (lf 48930482233353)) (node (lf 66524279136281) (lf 909808494965243924) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605901) (lf 909824992270172210) (lf 68725718605901) (lf 68725718605901)) (lf 3260747)) (node (node (lf 8117414157133615890572) (lf 864790088797028396) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115557187741) (lf 1098979471933562936) (lf 106115557187741) (lf 106115557187741)) (node (lf 16108044492) (lf 891813888269008952) (lf 16108044492) (lf 16108044492)) (lf 1335363)))) (node (node (node (node (lf 729663413244969092) (lf 89620667662364) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 1237135) (lf 927851479636181036) (lf 1237135) (lf 1237135)) (node (lf 11806492703664705601568) (lf 111057050402890) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1657395039200723048) (lf 990895278289190972) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13624500363) (lf 864770301614358544) (lf 13624500363) (lf 13624500363)) (node (lf 8633913991695749628042) (lf 864793391358541882) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129206509461643) (lf 90169081135112) (lf 129206509461643) (lf 129206509461643)) (lf 8389615675)) (node (node (lf 14161240211) (lf 10201563160) (lf 14161240211) (lf 14161240211)) (node (lf 134702322573461) (lf 105015977697340) (lf 134702322573461) (lf 134702322573461)) (node (lf 16443482323) (lf 909817294615035924) (lf 16443482323) (lf 16443482323)) (lf 3440927)) (node (node (lf 828750302635262088) (lf 11677319208) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 136902151184537) (lf 122608835395654) (lf 136902151184537) (lf 136902151184537)) (node (lf 942183) (lf 990895283121127484) (lf 942183) (lf 942183)) (lf 3293529))) (node (node (node (lf 4764803079) (lf 837768497676632116) (lf 4764803079) (lf 4764803079)) (node (lf 12953329817) (lf 100067235512366) (lf 12953329817) (lf 12953329817)) (node (lf 1630279) (lf 12818645072) (lf 1630279) (lf 1630279)) (node (lf 16577880243) (lf 990902974870650954) (lf 16577880243) (lf 16577880243))) (node (node (lf 7526974222789667537028) (lf 810731499300388888) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8781505959233624260750) (lf 119859653066816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121509793849485) (lf 891787498916200456) (lf 121509793849485) (lf 121509793849485)) (lf 1007711)) (node (node (lf 99516071190661) (lf 900805692213264412) (lf 99516071190661) (lf 99516071190661)) (node (lf 1499191) (lf 74773770788872) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 990873288056635412) (lf 135804116164807) (lf 135804116164807)) (lf 3162419)) (node (node (lf 1286173) (lf 900825483422728232) (lf 1286173) (lf 1286173)) (node (lf 138001260109979) (lf 134155385208948) (lf 138001260109979) (lf 138001260109979)) (node (lf 16040911047) (lf 11006574672) (lf 16040911047) (lf 16040911047)) (lf 3457393))) (node (node (node (lf 40133852274697) (lf 13691543628) (lf 40133852274697) (lf 40133852274697)) (node (lf 25841275035655) (lf 7896071253637961613364) (lf 25841275035655) (lf 25841275035655)) (node (lf 963883583378350214) (lf 134153237332056) (lf 963883583378350214) (lf 963883583378350214)) (lf 8121147447)) (node (node (lf 13892706443) (lf 900803493190008856) (lf 13892706443) (lf 13892706443)) (node (lf 92487031319405306755432466) (lf 131954818023496) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 999912930287337614) (lf 846766899294863372) (lf 999912930287337614) (lf 999912930287337614)) (lf 2023615)) (node (node (lf 14429659287) (lf 105563585773596) (lf 14429659287) (lf 14429659287)) (node (lf 9076653869361651826838) (lf 76972190007308) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 828755800930844714) (lf 1794139) (lf 1794139)) (lf 3506497)) (node (node (lf 103914654638221) (lf 14630469672) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570860061) (lf 1004411580500721714) (lf 68723570860061) (lf 68723570860061)) (node (lf 7181262891) (lf 828755795830571050) (lf 7181262891) (lf 7181262891)) (lf 3219847))) (node (node (node (lf 900803497552822404) (lf 900799095143464976) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 57728185999369) (lf 105565330604086) (lf 57728185999369) (lf 57728185999369)) (node (lf 13490512009) (lf 738671711876186120) (lf 13490512009) (lf 13490512009)) (lf 66527500640313)) (node (node (lf 9731940489) (lf 102264782405656) (lf 9731940489) (lf 9731940489)) (node (lf 64325255864371) (lf 119860592590926) (lf 64325255864371) (lf 64325255864371)) (node (lf 12396716465226405969936) (lf 7305757406889440149516) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 3219847)) (node (node (lf 84628054252200188107210772) (lf 131951865233436) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 31339638497305) (lf 1004418175557320724) (lf 31339638497305) (lf 31339638497305)) (node (lf 1567303803656044572) (lf 990889785562988594) (lf 1567303803656044572) (lf 1567303803656044572)) (lf 3211601)) (node (node (lf 778273) (lf 98964368425004) (lf 778273) (lf 778273)) (node (lf 105565801365684) (lf 1004423675799896124) (lf 105565801365684) (lf 105565801365684)) (node (lf 7584211023) (lf 945857082321141816) (lf 7584211023) (lf 7584211023)) (lf 10939924496))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 837759151089598488) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 778263) (lf 1116992771199516716) (lf 778263) (lf 778263)) (node (lf 532543) (lf 108858027147334) (lf 532543) (lf 532543)) (node (lf 16175194347) (lf 945857082723811384) (lf 16175194347) (lf 16175194347))) (node (node (lf 2885787659) (lf 9664036880) (lf 2885787659) (lf 2885787659)) (node (lf 32438747504683) (lf 112162400469046) (lf 32438747504683) (lf 32438747504683)) (node (lf 99739700883462732043010058) (lf 747687707224096776) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 113643749955257345633878072)) (node (node (lf 3422724115) (lf 7896107267041817853976) (lf 3422724115) (lf 3422724115)) (node (lf 64325524332597) (lf 9150566962934502342742) (lf 64325524332597) (lf 64325524332597)) (node (lf 12470512451469747699730) (lf 891789699013197836) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 3293449)) (node (node (lf 101715094462613) (lf 100059182366760) (lf 101715094462613) (lf 101715094462613)) (node (lf 66524816023577) (lf 81370840555540) (lf 66524816023577) (lf 66524816023577)) (node (lf 121510666272924) (lf 909828290805055544) (lf 121510666272924) (lf 121510666272924)) (lf 3227987))) (node (node (node (lf 10000343173) (lf 117658683621416) (lf 10000343173) (lf 10000343173)) (node (lf 8191210140627507527822) (lf 13690830892) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 17248559293) (lf 122609103208522) (lf 17248559293) (lf 17248559293)) (node (lf 1974511) (lf 1098981670956761148) (lf 1974511) (lf 1974511))) (node (node (lf 42333143965709) (lf 9150485859658302554128) (lf 42333143965709) (lf 42333143965709)) (node (lf 1433647) (lf 117660227125306) (lf 1433647) (lf 1433647)) (node (lf 1053962173263995018) (lf 801715507442368520) (lf 1053962173263995018) (lf 1053962173263995018)) (lf 16846250171)) (node (node (lf 10182836929063844724740) (lf 837755296490520604) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702591025317) (lf 1004393985495842824) (lf 134702591025317) (lf 134702591025317)) (node (lf 2007261) (lf 6789167512429386874900) (lf 2007261) (lf 2007261)) (lf 3506473)) (node (node (lf 6107389979) (lf 1080962874132037672) (lf 6107389979) (lf 6107389979)) (node (lf 1116998273120764056) (lf 115459727548498) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1892515) (lf 945864784405479494) (lf 1892515) (lf 1892515)) (lf 3277149))) (node (node (node (lf 13355786375) (lf 981884785264377910) (lf 13355786375) (lf 13355786375)) (node (lf 352291) (lf 113261375242286) (lf 352291) (lf 352291)) (node (lf 98531217785703672605851654) (lf 122609640079442) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007157) (lf 134148203937872) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 918817891967893528) (lf 1171471) (lf 1171471)) (node (lf 12886327440) (lf 7896125307828606435400) (lf 12886327440) (lf 12886327440)) (node (lf 14832738445) (lf 945830695518486536) (lf 14832738445) (lf 14832738445)) (lf 2105595)) (node (node (lf 12147990677) (lf 7084360458003596869660) (lf 12147990677) (lf 12147990677)) (node (lf 101717107957911) (lf 122606553497612) (lf 101717107957911) (lf 101717107957911)) (node (lf 999917328870719638) (lf 828753601907589158) (lf 999917328870719638) (lf 999917328870719638)) (lf 3473719)) (node (node (lf 51131384569869) (lf 105561438289960) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227823600260169882) (lf 91265841102886) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1108016365720617126) (lf 1098993768806121554) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3277173))) (node (node (node (lf 79791760605869320014209028) (lf 16644333688) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 100617059360903) (lf 900818889842688052) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933703852103) (lf 134153237332072) (lf 48933703852103) (lf 48933703852103)) (lf 16712130743)) (node (node (lf 1187857) (lf 6715425574329711493144) (lf 1187857) (lf 1187857)) (node (lf 133603213615283) (lf 8043708269816829296716) (lf 133603213615283) (lf 133603213615283)) (node (lf 44535523155985) (lf 90169349439500) (lf 44535523155985) (lf 44535523155985)) (lf 8658067521)) (node (node (lf 14429905047) (lf 8855337961075482624028) (lf 14429905047) (lf 14429905047)) (node (lf 31339772813337) (lf 1098955282677751820) (lf 31339772813337) (lf 31339772813337)) (node (lf 121510733439179) (lf 93469494935594) (lf 121510733439179) (lf 121510733439179)) (lf 3227975)) (node (node (lf 121508719730837) (lf 131949717749800) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723839311917) (lf 1004413779926663224) (lf 68723839311917) (lf 68723839311917)) (node (lf 16040943819) (lf 7305757431078695960632) (lf 16040943819) (lf 16040943819)) (lf 3506557)))) (node (node (node (node (lf 1335429) (lf 89620399226904) (lf 1335429) (lf 1335429)) (node (lf 1319055) (lf 12482723884) (lf 1319055) (lf 1319055)) (node (lf 1581247) (lf 108858027212870) (lf 1581247) (lf 1581247)) (node (lf 16040943823) (lf 9003002001051137835064) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403029131) (lf 7379517363785671557136) (lf 10403029131) (lf 10403029131)) (node (lf 129205167055019) (lf 119858981978166) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410416455883) (lf 846766899026427912) (lf 120410416455883) (lf 120410416455883)) (lf 1153058410315284664)) (node (node (lf 10134659219) (lf 112160387203096) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447603) (lf 131956025983066) (lf 103916265447603) (lf 103916265447603)) (node (lf 16309215443) (lf 76972793987084) (lf 16309215443) (lf 16309215443)) (lf 3178773)) (node (node (lf 101715094446217) (lf 112155286667304) (lf 101715094446217) (lf 101715094446217)) (node (lf 136901614297269) (lf 122606687911974) (lf 136901614297269) (lf 136901614297269)) (node (lf 778319) (lf 990893084097871928) (lf 778319) (lf 778319)) (lf 3359063))) (node (node (node (lf 11074117765) (lf 136350381572136) (lf 11074117765) (lf 11074117765)) (node (lf 2214797329) (lf 14362001452) (lf 2214797329) (lf 2214797329)) (node (lf 581699) (lf 1099000918181838922) (lf 581699) (lf 581699)) (node (lf 7852679219) (lf 108857557385286) (lf 7852679219) (lf 7852679219))) (node (node (lf 112709673787531) (lf 119856431841296) (lf 112709673787531) (lf 112709673787531)) (node (lf 11142328850567594819598) (lf 109964048269376) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 44535388921869) (lf 828737105206640648) (lf 44535388921869) (lf 44535388921869)) (lf 14020102025499227619388)) (node (node (lf 10268876947) (lf 963856087935942684) (lf 10268876947) (lf 10268876947)) (node (lf 134702322458773) (lf 74773166686216) (lf 134702322458773) (lf 134702322458773)) (node (lf 134155184259220) (lf 7453313349478921994260) (lf 134155184259220) (lf 134155184259220)) (lf 3440941)) (node (node (lf 14698127515) (lf 12214255656) (lf 14698127515) (lf 14698127515)) (node (lf 103916399648939) (lf 14966620248) (lf 103916399648939) (lf 103916399648939)) (node (lf 133056612319394) (lf 111061680914506) (lf 133056612319394) (lf 133056612319394)) (lf 3342691))) (node (node (node (lf 13355901063) (lf 12483584058) (lf 13355901063) (lf 13355901063)) (node (lf 1400995) (lf 7896026217641687826484) (lf 1400995) (lf 1400995)) (node (lf 127007486189767) (lf 1098993765584724050) (lf 127007486189767) (lf 127007486189767)) (node (lf 16712114419) (lf 120953259130968) (lf 16712114419) (lf 16712114419))) (node (node (lf 5301739535) (lf 1080947480969150488) (lf 5301739535) (lf 5301739535)) (node (lf 131954281660560) (lf 8043708267617806041160) (lf 131954281660560) (lf 131954281660560)) (node (lf 61028197556295) (lf 6789068428839538032652) (lf 61028197556295) (lf 61028197556295)) (lf 2105535)) (node (node (lf 3691192343) (lf 7084387479601361141788) (lf 3691192343) (lf 3691192343)) (node (lf 135802102669463) (lf 1004411577950584844) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426882121) (lf 91270471614502) (lf 66526426882121) (lf 66526426882121)) (lf 3440955)) (node (node (lf 121506572230805) (lf 1117002666804314152) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738222026781) (lf 1004423674323501094) (lf 35738222026781) (lf 35738222026781)) (node (lf 62129453998121) (lf 120957285761116) (lf 62129453998121) (lf 62129453998121)) (lf 3408249))) (node (node (node (lf 84122371432581) (lf 83572547584016) (lf 84122371432581) (lf 84122371432581)) (node (lf 819750800901554310) (lf 117659824472116) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964745) (lf 6124949611188743929864) (lf 48933166964745) (lf 48933166964745)) (lf 16577781943)) (node (node (lf 10035389073414974177288) (lf 98966247473176) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8929061901273753084066) (lf 9150548943038434689100) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 62127843418185) (lf 6789149493632830849036) (lf 62127843418185) (lf 62127843418185)) (lf 17249018097)) (node (node (lf 31337759285257) (lf 8043699236229295472668) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524816023607) (lf 1004406080929234964) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029609626) (lf 828760198977355826) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162443)) (node (node (lf 8117414157133615939732) (lf 1080959575597105196) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723570810909) (lf 122607895248952) (lf 68723570810909) (lf 68723570810909)) (node (lf 16175161549) (lf 846777891995222072) (lf 16175161549) (lf 16175161549)) (lf 3408255)))) (node (node (node (node (lf 1204363) (lf 837759151358033948) (lf 1204363) (lf 1204363)) (node (lf 1269903) (lf 12885426220) (lf 1269903) (lf 1269903)) (node (lf 11806208975238779568160) (lf 108858631249990) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040714415) (lf 909830484728037436) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624270987) (lf 837748703850086416) (lf 13624270987) (lf 13624270987)) (node (lf 1053944579064422562) (lf 7379562422871689527354) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 120410282221707) (lf 945846090828759048) (lf 120410282221707) (lf 120410282221707)) (lf 140754200461496)) (node (node (lf 12013723795) (lf 119856968712216) (lf 12013723795) (lf 12013723795)) (node (lf 103915996995733) (lf 136355548954736) (lf 103915996995733) (lf 103915996995733)) (node (lf 133605361377491) (lf 828752501322219540) (lf 133605361377491) (lf 133605361377491)) (lf 3424537)) (node (node (lf 828750302635278484) (lf 136347495268392) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106115288703129) (lf 122607895871544) (lf 106115288703129) (lf 106115288703129)) (node (lf 843877) (lf 909830489828311100) (lf 843877) (lf 843877)) (lf 3211609))) (node (node (node (lf 1351813) (lf 1335340) (lf 1351813) (lf 1351813)) (node (lf 10805813393) (lf 1015852) (lf 10805813393) (lf 10805813393)) (node (lf 1646725) (lf 14965997648) (lf 1646725) (lf 1646725)) (node (lf 16443662547) (lf 990900775847395398) (lf 16443662547) (lf 16443662547))) (node (node (lf 112710479126669) (lf 7379400274593406222360) (lf 112710479126669) (lf 112710479126669)) (node (lf 11745419407) (lf 918839885421969472) (lf 11745419407) (lf 11745419407)) (node (lf 1679563) (lf 8117414143935113560072) (lf 1679563) (lf 1679563)) (lf 1056887)) (node (node (lf 86321931657349) (lf 85770228793372) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002839869819446395028) (lf 122604674023432) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151126) (lf 846758099712180244) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3408175)) (node (node (lf 14698111115) (lf 981886979388424232) (lf 14698111115) (lf 14698111115)) (node (lf 138001394393259) (lf 12819136616) (lf 138001394393259) (lf 138001394393259)) (node (lf 7047274535) (lf 111061681111114) (lf 7047274535) (lf 7047274535)) (lf 3285391))) (node (node (node (lf 40133315338247) (lf 12886237248) (lf 40133315338247) (lf 40133315338247)) (node (lf 98967120789636) (lf 102266661453876) (lf 98967120789636) (lf 98967120789636)) (node (lf 127008023109831) (lf 12818645080) (lf 127008023109831) (lf 127008023109831)) (lf 136355885498548)) (node (node (lf 11745239183) (lf 810731499300421656) (lf 11745239183) (lf 11745239183)) (node (lf 63225878454323) (lf 9150548940839411433544) (lf 63225878454323) (lf 63225878454323)) (node (lf 131405532717255) (lf 765702106002046988) (lf 131405532717255) (lf 131405532717255)) (lf 2056383)) (node (node (lf 10268893331) (lf 837755300919853084) (lf 10268893331) (lf 10268893331)) (node (lf 7010591510958326464662) (lf 122604942393356) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549304248486510664) (lf 91270471811110) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3408193)) (node (node (lf 88521223348365) (lf 13825065000) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723570860085) (lf 93464864358442) (lf 68723570860085) (lf 68723570860085)) (node (lf 108807456308923179341512744) (lf 828753596807315494) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3506553))) (node (node (node (lf 684626317392527492) (lf 85771570872336) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 31338833174537) (lf 12080611380) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874249) (lf 630578720528236552) (lf 57729796874249) (lf 57729796874249)) (lf 66528306077785)) (node (node (lf 9731956877) (lf 100065759117336) (lf 9731956877) (lf 9731956877)) (node (lf 1482805) (lf 13691224140) (lf 1482805) (lf 1482805)) (node (lf 12396716465226540220488) (lf 828739303156154380) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 3162371)) (node (node (lf 48932092846089) (lf 117658213859356) (lf 48932092846089) (lf 48932092846089)) (node (lf 35737953542185) (lf 1004413777510744084) (lf 35737953542185) (lf 35737953542185)) (node (lf 51133398229021) (lf 97867541381170) (lf 51133398229021) (lf 51133398229021)) (lf 3293515)) (node (node (lf 270363) (lf 900818886352863276) (lf 270363) (lf 270363)) (node (lf 103916399665309) (lf 1099000916973879352) (lf 103916399665309) (lf 103916399665309)) (node (lf 1917132) (lf 909828285167910968) (lf 1917132) (lf 1917132)) (lf 810737552788455440)))) (node (node (node (node (lf 872488965) (lf 98966985670696) (lf 872488965) (lf 872488965)) (node (lf 1564823) (lf 13422362668) (lf 1564823) (lf 1564823)) (node (lf 11806492703664705568800) (lf 122609103142986) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1657386792662138960) (lf 103361072988220) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 7453250302387237781643) (lf 7527172381168909221904) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538124898317) (lf 109963645616186) (lf 33538124898317) (lf 33538124898317)) (node (lf 129207314768011) (lf 1098968478159634440) (lf 129207314768011) (lf 129207314768011)) (lf 8255135803)) (node (node (lf 14161436819) (lf 9150666008041444212760) (lf 14161436819) (lf 14161436819)) (node (lf 103916265447589) (lf 630578720997998600) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832787605) (lf 90169886244884) (lf 14832787605) (lf 14832787605)) (lf 3490079)) (node (node (lf 1269787) (lf 837768490630152232) (lf 1269787) (lf 1269787)) (node (lf 864792845495992472) (lf 111061681037386) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 942187) (lf 103365099716668) (lf 942187) (lf 942187)) (lf 3391835))) (node (node (node (lf 4765048839) (lf 12080930868) (lf 4765048839) (lf 4765048839)) (node (lf 12953329809) (lf 105564793733166) (lf 12953329809) (lf 12953329809)) (node (lf 47834058006599) (lf 6980100176) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846315731) (lf 111057654448202) (lf 16846315731) (lf 16846315731))) (node (node (lf 918813498284261508) (lf 819738698689347608) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12953444497) (lf 131954281152576) (lf 12953444497) (lf 12953444497)) (node (lf 13758980237) (lf 8117459179931387346952) (lf 13758980237) (lf 13758980237)) (lf 974959)) (node (node (lf 10268876933) (lf 918820090991181852) (lf 10268876933) (lf 10268876933)) (node (lf 65424633258023) (lf 1098953083654496264) (lf 65424633258023) (lf 65424633258023)) (node (lf 118211661586583) (lf 990873288056700948) (lf 118211661586583) (lf 118211661586583)) (lf 3326259)) (node (node (lf 51131384569883) (lf 918839882200645672) (lf 51131384569883) (lf 51131384569883)) (node (lf 7010609527555859234970) (lf 1004400584578973734) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16040911015) (lf 120957285662800) (lf 16040911015) (lf 16040911015)) (lf 3482023))) (node (node (node (lf 40134926016521) (lf 981897979403911246) (lf 40134926016521) (lf 40134926016521)) (node (lf 56628003282983) (lf 105565196386356) (lf 56628003282983) (lf 56628003282983)) (node (lf 1035941177416278150) (lf 134148203995224) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 7986667575)) (node (node (lf 11745222791) (lf 927825091356885016) (lf 11745222791) (lf 11745222791)) (node (lf 102816619602099) (lf 136352864600136) (lf 102816619602099) (lf 102816619602099)) (node (lf 1071978770998050958) (lf 891802895568650252) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 1958079)) (node (node (lf 12282159251) (lf 864776898684125212) (lf 12282159251) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 122604942458892) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398278219) (lf 846770199440359466) (lf 51133398278219) (lf 51133398278219)) (lf 3522881)) (node (node (lf 121506840682637) (lf 1117012562409111592) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738221977645) (lf 97862910935090) (lf 35738221977645) (lf 35738221977645)) (node (lf 1958123) (lf 891806190613872682) (lf 1958123) (lf 1958123)) (lf 3375485))) (node (node (node (lf 900803498022609030) (lf 918813493921382416) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1333096278779019272) (lf 9150449851752004452406) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 13490503816) (lf 6936642379230459625480) (lf 13490503816) (lf 13490503816)) (lf 113643749955258445950943288)) (node (node (lf 10805715085) (lf 7379562404179991855128) (lf 10805715085) (lf 10805715085)) (node (lf 33538661834773) (lf 131955220676686) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728595) (lf 7453331359479384997900) (lf 1728595) (lf 1728595)) (lf 3285391)) (node (node (lf 84628054252196339615170568) (lf 136349911810076) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524279119913) (lf 81370236518420) (lf 66524279119913) (lf 66524279119913)) (node (lf 14832853197) (lf 97867541577778) (lf 14832853197) (lf 14832853197)) (lf 3244369)) (node (node (lf 221207) (lf 864791188308672556) (lf 221207) (lf 221207)) (node (lf 864795044787683484) (lf 1098981670956818492) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 7584210991) (lf 101160975990840) (lf 7584210991) (lf 7584210991)) (lf 734172511369134104))))))
set_option maxRecDepth 524288 in
private def p30291 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x111a225c42f0895140e21985028a1710cc2854505886614122b1c58b0ac5134e2c784d28ebf1d843af47498ec21d22104c7ab04111c6e3d5871a8ef31eac3bc476d8f561e82386c7ab0e191d4e3d5876c8e331eac38c473f8ea61cfa003c7a9000d1e763d4879c8f171ea43c547bd8f7e1ef239dc7bf0e751cc63df87308e831f4c3a047918fa61e423dbc7e30fc11e7e3f1879e8e9b1f8c3a6472d8fc61cb238fc7ed0e3d1e3e3f6878e8e971fb43a547438fda1d0a3d7c7b70f8d1e9e3db87a68f371edc3cd47a58f961e923bfc7cb0efd1dce3e587728f2f1f743cb477d8fba1df237bc7db0ded1e0e3ed87828d8b1fc436247ad8fde1b1238fc7eb0d8916863d785a08e3b1eb42d042098e3e0822380c71d0411001e38080068df71bec00346f78dee001a1d5c40907550eb620483ac8acb162c2b245618b16158229bc58d0a6d14ee2c6853a8a6b163429a45398b1a14e226ac58f09a9396e2778e5a890f10c4243448b8862122a242c4310909142621985089df3093c77c4ee3849a3b8a381c5930e0509ae06f826a9d73190c75c4e8f84a23a3a74fc4091d3d1a5e21786969d5316447544e8388223a0a15ec41505790a5612782948533093c14c4297849e0a5a2b4c5910ad139b61288e6c89bb165426e44db8b2a136a270c59509c10d66209835886bb104c1ae435f88260d7a1e3c411078d0f0620883c0877f10441df4275849a09d2138c24d04e10a6e127829a85db094417642f184a20bc2137c24d04dd15362c9854c8a97164c2a545498b2615221abc41306ad0d6e209835a85eb094417a42ef84a20bba179c25105e50a76127829c8a8b164c2a245478b26151a216c40f085939be3058e6e8ae316442b8456d8b2215b22b5c5910ad515be2c8856e9de30e547784ed5849e3b5212ac24b04a93a2e2c98e8a83eb09440fa4e9188263a42781c4c10bed1c5e3e987169e0304ec0ca4eff8b4a195a392c7d30e493bf602d8c8c9ddb057477681948f271eac3c947458fa61d1277dc049044d39a673482da9df30acc04a82989def095c3e44ef580a217142314ef381be036c00e4ef18826199c0ad835a9dbb3bc476e88c506da26b276ec3831db93bc647f8a7b06e226f2777c1b701a6089a65bc23b0325320e30486070b5d31fe209815b06ad1f463e987d0935731fc4d588c306de22fa4d5c38706ea26aa63fc38906e60e144784c7998fe31e40e281c718d531e664181c118f131fe63f8c73038632da774c045004e01da53fca7f1dd13bb62c98e711dc619b42a543c388220f0a775c20b042a064a53fca7f07060db44d84a7f938a0dc453f4ee991f223441b589029dcf3b847714ee5802601da771c04504e93b862e185bf0dc10b6e12482da9dbf08d40c94edd91e60dac47f4edb8bb2018c383c7b50f521c1a76cc23b03351dbe1ae815b02c601f239ac76f0e690f1620883c49daf06b40f84ed58bda027414d46158c2a18442d7455b8a66156a769c55515a93b462a9855115bd349e693817702e2333a693ccf702de334a652cca51a4e05c46ee4ecf8da21b1c34a470382ba1522123c4310bba1c0c123428b841608540ca4247848e022c145402f849600ba388c20b042a066a12ac03704a9095e3d48710805f00bc12b47138ea61c4a766c03704a53b2e2d185a50d5539c62e28e709d931b5c36986d104d20d7c10e82bc84d71b5c369826b05793b1e2ff86209d7b1b9c20d432f84960cbc75e4ec58e7a1c3a761c5950b26118a760c2bd012e038c252473d8fb61cf275fc24b064a3af601982549d7708ec0cec0d9020506660cc820d03393ae608f85188683102c1a04eb78096038c23144a38126128a75ac5931cf200740d482269d671d54758c7ed0e69088e108822302053abe11e8ea382ba066a062c65d1d450306060800b018909ce12682729d5b024c2524e71849a39c226fc59501c6137a755c093094d3aa635085130ad93a9e2f185f49d4b00bc1294ea38816096c2ff82af040a0d0a750c15b047a0e440cd4e9f8d3e069c1d54e9d88221a9c30386e09d37164420886a90dc13a6601a843a83eb190c08f82f083e707cc10581f48d2f16ec01f84488d271a5c36486929d2f1e3c3f687149d2b009407e80be9d2708d40cb40fb83ba03ec05d43fb846a08f41fd4e918ce2059c1ad418b831606141134e8f8c821aa41794e8d821204a2745c67102ce1522744c03108753a1e3428e858e321eac3eb4081812202ea03fc081001201fa741c6a707813a060a580171cfe03fc05d4e7f8222043c1134e7d8a8619ca734c73d0fb61f0a26fc61709bd0c76128831d1cd11e260ad838d03251dde2ca84de8ed71ea43b5476f8fda1ee23b1c7db0edd1be637c87628ecb1bf43b8472982ba089a37fc6ff0f111bf637e87648e07122438187288e431f7439047038e061dda129c24b04a539ee12582568e171efc3854e7982c2059400e4e7782c6057c00e4e7582b2055c00e4e73819a03ca738c05104e939be2c8848f09bd1076203841c9cdb0c4c08982f09cd702940764e69822618e41784e67841a08540f84e61835606bc2534e5f841e085c0f84e5d9cba398472f4e659b12366417c8d769cc339846d04e5d9cba0c1c17c8d809cc71b3c36381ad0785398617e8d709cbf360c72ecd93060235ba72dc4e915d1396627884e31155395e27784e515a1) (ReplayFast.packedGroup 6 0x30a82ac00d002e02fa829c011017d02f600680170179414620884130c720c54177504f8b5217da826c6790c95409625f90248917157c2455043807a41325c6d043098a2e3480282232091413626584468ecb1d94244476b8212049a38ec76b0e39412e0a08192a093105420782c6a08f186c2fa50458b4617d2821cb8d0826105413890418b4617da81fce8502f940f62f18eaca07719e453a50398b52195a81bc413081e402a81ac411082a0a762f6809d053940be8178aeca067002421d50318bba1222817caf50aa6243a816c47f1d3131762d8830318b91126224902b886640a637f8768a04f154c4564c678d9e104c36e840f074a0e7c32a868c98bb18bc80f4c579cb22b4427388a297e71b5c10c85210a4e15b25f8cbf117e6317433c8c5697e719f433d8c6697e32fac5f8867717e540962f18eaaa04716d42215021808e11825c6cecd1719407e33b864aa03b1044209901b823e190c17a5019805610ea80bc4c50875405600582529def104420a8f5c929b3bdc09349478c720bba4a2c947128a0f444a650138822103c1fe50118cee29d2807c09105294036318810d0865402e1d090098d9e1b743465007873605040cb500588261054801c04504dd14de2a98536a0030f8c3d0440988121a7438f4fff87a2055432f82d506c60d043d087430ea93cee1198f3a94ab2b7456884ed114518f64a48a6707ba2952115c6410c790726053822b03913ff610a85709edf03447b74ffb82ba06527fcc0b7046e07c27fbc1b90d5215b27fac0d301aa00727f9c1ab03523fc6037806900393fbe3df8fed9e2a107a7f5c66f06bd3fa632f8155068514de0a8865b0a6d1d3e3a2874e8f5b1d343d64fe785a6191c19c4fe59cee0074170835a9fc7172c4f04ed39da6246c484854f12293b4e7688ed316153f8651a8a1f0aaa2382669c1c5038e334a7efc1b300393f762e589e89e0f17347834fdb82ce15327ecc1a903d5046608e8119044d3f5e28685449fab06b41fb81ea9fa708c41f186e706f2106a7e8c8b309ce2c027e7c6e70d3615d47ac4fcd882206b41134f7d81c2182c7be4fcb835a0f127bbc05d1eed3c0611a87ef1e013f262c28f4b1f5200727c2c2990c1e3e127e3c61701c613827d0c1551f413f160ec8e7e9f8702447e0c5e505313e764598b0109d62b7a79ccf9d03723ce41e24fbf825e04fc00e4fbd804a02ea7ddc50d0a913ee6380871702f13eb67d681b305d93ede10e835e9f6b01740c04fad83ea3eb41774fb38bd60a6a7d8c1ff07593ebe4bf857b15e93eb6320856c9f57009c03c4fa9835204cc0f64e9f85aa3a7a7d3c1670a951d260ae854a8d8b1d243624f9f9f3e1434368856c9f4b18e432b4fa3835a07ba3f7c585042a05640ab8f211e961fba7d0c65f06813e7e286856b0a92125c73c4f9d892e06dc2b74f9b8026052a7ccc48f1f293e5e0d982269f2b1b1c3658f938ade3e4610b87769f1f00b405d4f8d842e15ba72fc1f31cbe07c4081802700d63de27a3cf47083d3db62088f6c9f17009c735801c9f1339ac03b4f878e2e1d6420f4f858bda1dda7c1c5c108c13e06738847e9eff056c0cb4f3985320a542f68f389efb114427045638eda158a7bdc41d03921c6c3ae4eb581663ad27bcc1a9035600727bbc14f03013dd60d781f086a3089c1a882bc9ee706a409981ee9eaf1b9c1f38f569ee319a43704f6f8c0a134a7b6c6a3078618f631e86e09ed708e476b4f69806639ea7b3c04700f13d9635383c49ec714347b0c56d0da21522797c3e91e5d3d7e01981929ebb179414b47298b261ca27adc6e71eb3107435987b70ead3d5e11980a91e753d5609b812b00393d4e14383ac9ea339bc24780e101ba15ac7a7c51500393d3609d81989e9702e40a281ec9e931a7c24185629e8f1c640c04f459cee0d7226ac0d109a93d0e35485709e83197c0aa85389e7f056c1ad4f3d819a3cee20e8f1501e13ce60dc856e9e6f083c10e81949e6b056c1ae4f33808a09ca798c15103013cbe373841c9e5b06bc2b74f2b80be03ca794c5c508c13c9e0d683fc9e4b085c0814f238eda1f9a790c235027607b278fc48f09bd1f1e34e87c70bfe0a1c786c7b91d621d2c78682ac9e3b123c78dc1b90d5215ba312c6d90a95187e31286b90c3d3c6611686ed08393c5e14382ac9e2b1c343ae4f13883a0a94398875a9e23137c16546238f7a188a787c09301851f063af87c08e331c643ae4f0d84020eb2785ce6b00f53c2634e86b29e0f17f43114f058c0a0aba2b0c69b0ac13bbe014803303313bb626380c09dcf08740cd4ec78842101275ec0b703d93a0634d86b29ce7025404e87769cd701040218226800f001c38e4a7f8c1613824d5c01100ed1fc611a8f008fdf02c400e47ed889a152a3f5c0cf01e51f8e0148e7a8fc30a141d647dd823e190c17947db805a3a023e9c24d1dd91dbe209876e8f97093477340c586e603123e3c6e51d8d1efe1158e6a8f57164477742478116091a3d4c9ab14fd1e862038ebc81f7009407d47618cc61a3220fc407083d0ab620682ac891b10c42464507846639ca221c42f0885112621784488687102c1a14265848a0992157c40d055d0aa620682a8891310c424443a988120ea2155c40d05550b7612482dc8837101c20d4419880e106220bc407082d10ce2198506888b10bc2224447885e)) (q (ReplayFast.packedGroup 6 0x192e6328b2b0a0225ec58a8b430c961cf4593802102e2095417b894c96572c5439e8b271686048c1108593042616542938c65032a05c45e18ef5182a0954109821b0b222caa5e1c73d164e2c545a18c6502e2048c1098221032a149c10d8591179e0954595c32b03de4252591c42121152c562c985951645192e0848107162a2cac321864a97830d141d04bbf86561f8a5b6c5a30be52c562c98591020a042428c8b2a8e7b429439e497b8b261644316862f16563ae4325473da10e2e72390c02501fa01ea16dc2db05ee2db2325c5930b2a2efa16dc5b50b6e0b6c632459d80561bda2cbc32704a90b6e16d85b50b6e4044280867717ca1b6c366868d0b2e42f40a0891a8b2f0b6c2da85b72022140433b8be50db61b343468bc10b66048c48d8221042606541c690a51dc62f0a16dcbc10b6a16dc2d9859702e20b6c59390a51786011439045978b6e16d42cb8b2b0db61b34808868d0a0219dc5f28591000642f484281470a52428480a90b10abe428c4bd857b1629165e2c985911d72303416dc5b50b6e404428086770b2e167432587c30e7a16cc0b88b27214a2f0c5ee8ee3020e0b6a808d01116db09545b6501197820c9c5b64bc197822d0c5b64c0d8a4642f25dfcbdd1dea2efa5e0c2210426048c0cb85b50b6e31945e081730db61b3434a867d123525364a6901e9657164c2ca8bcb1dea3032593c5930b2a2cac77a8b2697cb191c2da85b70d9a1b6c346901118c92f062c9859517ca3bd45e050cd898a030a842c5930b2a4212865c4c5017d432626285f696db164c2ca8b6ca18f13142fc50c581220a62861c1e316f51ece61b87b318210cf619e88eea18314b485e50bf88ca405e0189016a17b2d0c5b547af858602fa2eac64b0f5e175285dc2f1078d2f9e2af8be6a1730de40be90b58e32106a859c14701812d0e0018b731d4a2d0a857c62d0c9542b600b814a800742740014c6189d628aa5c1c11302952e0626590ac85bb0f7416e4acfa14a2e72001cacf0a52000a5bec18f00ed079e0f38b7b88420c842024b778bca0a6a5b9c03304a52db62db85b516472e3c77a8b9c959f000c5bb8acf17721b3436d8b230a4e2e2c5c0868d0cee146c00f853316f92c8e2368b80959f2ddc00180a1044a084c5b990a5164613045bd810301d212bc454400396da000c5c18b7709622e2c5dc86cd0db62e043468677216611e42368b23214a2dca3d9c5910b2a11a42658ace80072db400190b50f6612c42918bb90d9a1b6c3468c612147148c857855f216611e42368b33214a3032630c591188e157c58847b380062db485a84b10a462ee46308677188e157c5dc85930b2216545828af115fa10d456c843f0ba2304485287b298c3164c2c88c6118a2157c58290a315e142d65dc8c2f217242d433b8c26a1731b3436d868ca16b2ee485a8c26a16f2cb48528c04a16b307c259847321672b7c21a8af4a163164c2ca85b70b6a2f1477a8c04a15f16445884c658b2616545e68ef518211bde022807c8a03164c2ca8bd51dea306a224c11305e5000e5b68bb9185631940448003177231942d886cd0db6148c625868d18aa19dc224847908da2cec8528c148893405421885930b22165400f8533182a3bd48528bcf1676091401d827b0bb21ec437b85011621007e2c985910b2a2c1c56b8afb086a120c5774003a02a0004001801f1676148c8528c4b18aa3054316853308da112280ac5930b2a16dc2da8bcf1dea30525b7c5e50be52db62968b7716da14845c18b7d0abe16445184b6d8a5a2db45b7832b16d52dbe12a8b6a96db2dbc14f8b6d16d609542f286d504360c6c1e1901505353b960068ee48953178c25450ad807e16ec22349738b221654265855f12e542ae25d9082a153011c76150a58b26165485250a7895a132c57450a5808e11f422e50a3886a153c56c4bb99d9a2ee2850c5912049427e31c82f2a13b12dc841509b802202ea84cc21304363da401781eca12f164c2c88eb8a12b22e448b85791239424e0a381eea12308841098529032d423e210831f080942363cd855898b7164c45685930b2a2be42738aec8f5b1a7c3d68e9e8c47188c3ad47b38b261ecc59bc54f13b51ece62d8b3708ee30da3d7c7af0f65422e1a2839e867b154c53742db867a0b6a844c31f04a9421e0148252a10b2d3c77a8b4886530ca47b450838b221654840c5e3094141fe023845ca0fb01d4168507b8cb605443758387083e1d6438b87910fa2060429c84710d0941e635481b907893d66373869b1eb13ca60288f289d8b1bbc34a4127820e18bc18181271d8a0b72792c20b1e49409e81388b2a0eb16c480f45318a6210e42fb4531805600dc01a8531021231f2298d0790bc6168c2ed862d086e00ac01b80091926022429887870ee6325425790750911122e04484b1091514c621b802b006e00242198c990a6214cc2308c90a0f300ac01b8c9ea0ef167c28450758992132c22f8c90a0e719dc2ab50718bca17da837c5e50be941b61588fc0a0d7178c2525069835e15c2821c5b508e2410a390c34504e91bee39086fa9fb719c47ed50678aaa25fa832d05b0d01098e208840f06460ff2130c24504c2098c0034f7b845a3dea831c10d0c621422031c17100c5418625f905f8bc617da82ec3d113e9416e3af87d88b430b7439f85a0a0b31bac20f50578956) (ReplayFast.packedGroup 6 0x45060728226a27f025414c513d943e28ac2718a26a2770fa44a0465f8d3a197a23dc5d108f544e681f8680a26f0ebc14b47ad8b161eb2523ca4509ce291a89ac01700260392899c2df1d2144c60b3835ea25f1b2c36c868c8f5b102c3d6512d87261a3a895c22f11011b1669186c51ba544a66e18d1f060635da893c04709b91b161818d7e8cbf102c32f86c51fd1449656e8555162d3a5e74b8180a24708541af5121829e0d0229cc65b0a71447e3a28342a23b0cdc1728400a23739fc0b4511989d22ae285ac231024a0f8485a817ea22f13a4515444b8b76112a742c1811d0a1a0288ac16706b9444e0098078a1db43b451a50f5823643d2888c22d07d21e823cfc79f0ead443e2c28f20a21b04940bc41f9a1ee15ba0c1c3af066d05fe0c181f902fd442e87c80510c2e3152884c04d04e9441e1ce807e9a270c0c68951059b7a3e9c6e551039b5a346c1818d72a1d7023c87551018fba0d7a87fc8c5024a24aa87ec31f0fc543ee0dc83c6a1f3014413950e9809a43a27bbcc9908ee372a743c65d1d0e3dda82dd05b0d0943de0dc81af080543d61d882f2a1e7002c008807ca1370114021835e8e83002484d430d8eb21d0418650f19b860bf46bb50dfa1be281c1b18a18a1df0e044c250ed8aa628ba875c1d10175435601690d4a1d30d2c13a50e7811e074406150e58eb2438e3a28fe8a157002c85550e1876a0a6a86fc36906f627fa86ec43f0a71436e08982f0a1b307a406050d79cfe052a86ac1e30296005c05d50d382321462868c65d0d0928463e887ba941328241f183cb1421282650483d71435433e4c5899907a22622858c091017d42ae0088078a14f045c17850a3878a3f2c0da80c2a14308dc0f549b3938e0f6c4d9508b808e117a842c11b05e1420e4e383f1125141ee4cc892307d2262a83bc0110531413604c82988ac71b9c2b14fef84663fba80fc5b1209940562a7907a8d6b1b9435a4f77845e3dda79cc6a91e711fbe10687ee8f8f0f6c3e34f3d84663cf23e5d0050f953b0620a8ec0979f046c5e7501181fa3ef2595c30316553d260d38f489e9716147a54f2f845a3cba5e9c123168529fe06c8a7e803f007c5e94fa788e611a46d44f9784a2093c787c3fd1df71014740c1ad078d397e01884b91e1d159e2b384a69c9b08dc72f4e3f8ce23e9a71bc5811c6d0d0632e83409c6f14347194cc7998e2b6252acc6514a938d671f8e4f0abe3932719c1af0ad938b671b8e330abe38b2663c8af09d62bf265dccc708ee11a465d4cc79c6a11ac6634e69809e117272cc215041a07b2632cc6509d613d457f4c65915613a44584c558b7a117a625c04b044d311e72c88a909d62ba261dcc3b116213bc4544c3b89ea13c45794c2b957213ac5574c15951613ac5414c0d9a420bfc6bd4bfd846e03541134be5871e09c25eacee104ea056477d4bcf843608645dfc22b05e52d8e33a902e96771e943c34b33949603344594ad78c1e16ba4bdc23b0f563fc42c88f968ac715d434d8e811f9e1f9c0fb856292e708e4216496f8caa1a4a4b1c30317251ece28082130436164429087b312c62d7c62380030246149c0f68c55038625cc4b79083184d25be2af84b112dd25ce0018c55038630dc4b984b7184d258e290897b12c6149c62549638a5a14042998527217a14043d9846d12f62b5c2c9821304362d8c0f6896303822ff45998bbf17692cce11085930426065459d8171086a241a56bc5270b2616442ca8aed15f22c142419083185525ee280846d0f66164c109821b0b2215cc56b853312f614b40f68b3315da15dc5824b338b2625da4bdc5330b2625ea4b1c43512c52b5e2b9850108da1ecc290801f0426086c5ad80030386048c0f68bcf166601140158bd502d62b5c03e4bd58f66084c2b9821b0a422d6c001812303da070c1108bd5032e165c5d44b33824608841098195166605c45eac435116d2f3e09181c30442084c5e7819517ca2cca5e7d01915af2b5c61947b38a4214042ca90a10a4e1ecc2628e8917aa2f3c61190a718652f3e29085270a5a3a245ea90bd2142164c2c88533182a2f3c6068c1e982b14b411085930426065460a8b2d02e2245260ac5930b2230362af8b0497ab312c299843d08fe30ec5e7c0fd18b51ece2938c552142309c2908c470abe140421e87b3179e30da3d9d0a1184e10d43d94bcf8b22165426584ad15cd2f3618a82f097970e440cb4bc9865609525e2c657169316a42f94ad388422f0200fc01f179925362af90770915007e280846d003e2b4c2c98595000642f45a4852321422f2c5e28533129a2b325e1c017001a02ea593c57912ed007e5e48bc50a0211b436686db164e007c5e74b2797922f145e18500803f149c3468b270a362f5400f4bc9a15642845a4800302462f3c109821b21422d240f681c315ae2f225f2c17111712b5e259843512e12b4e56b8ad297bb070c4b24ad78a0211b436685930db6149c3468b2715ae146c5eac53317952b4e280846d0246164c109821b179e2f745ea8ad30a422d240f68bcb038614cc4b14bdd88da1b3436d86470cee1a3456f4ad3a1422f142c985910a4e2f3c5e18521179614cc2af8ad2978716545e484cb095a10d45744b2b820e18bc7348c5c964f2f5433b8bcc92f710d456a494d89962f2239ec435017d192e27289d68a03192c2d88b2b0a01))) (q (q (ReplayFast.packedGroup 6 0x49762c7858d0072011c2228c18a4b711d462f525980d23b62739c60b1ce63f0292bcc5715950a762f4829d0eed495620986670dc13a1e2aa8e86a4a701442e2845ea4a319b42a54fb3876e3eca927c22b05dd22de495805b116d493631f863b0dc1241633486e10c7e153244fc905113e016c4e4524b8c6a18cc370516f8d4245ba924c233248f0f9c20e4f2b846613ac7954f05826605147794bef81a23c125f5cbef17d6089a922c6630cc216ba7dac41f040a1d6438b8fb4a4871bc41cc9234a46f08cc91b5241872a3cd291fc6650d1948f6332923b889a1fb491cc21d09c148de7f680f28a7305442a98538a46b0fe44b94fb5845e3ed26adc6b7083d344e6898d5a80cf104c1d287a917290196332854a8003019c0008064a4670fdc7e550b586f242d28c7c45b231e48c62e086e0a45f0a2c0f6522d826e04ac20a8ef3044e06ac7aa49a78b96269a915c24d05791cd6119841c8c4317fc3108735055d03c67f680f08327056c0c95223a446136a914d22713ee284c1f18a24a44f489c52d83e714cd489e1ef83ed1565489603d8041008e1382911c46100961dda82ec9f320ba27f2910c04700f5416e82d841ea43f17842f9510182ce38fc74585a122011ece3d98bb8a4370e0c1b588f6a3272c3c58c857912f945c611d81391fe607aa8aec66922e1454e3749192a28719ac8a9512186ea448288ac6692285135630284d4a2171a848ae46878cd21a1a87cc671222916862e290f8849309242d04351882a0d4253dc6170c160b224dec9bd24360dcc1c28a7a8b7f16fc885521d966e273290dca8506d62ac290cc5cd0ba22b7290bcdcb04f2354a876d0ed11c1355613c8d54a42b0034009807c942b219c406855310c524fe14087250eb10f3e50a83cf127d45668ac8e8aa427003c00a807c98ab011c62a52118312089a72dc9e313b6154c46644e39cb6138c579520f89de2782906cd65053e338a271ce5b09c62bfa0c0c1810e331c6420b520b808a47a2325c9e10c96274a8efd1df139948261c2891aa3f747ec903c36b070a2a4a902cabb0a9e2b028f7d1ef1935480e53e8371120148060a781511519474e8e98ac0937b26f44e7836f135947fe4de89cf070e23123e0c7c123a931be63d827918dd47f60a08198930f262c4cb836f130d46766ff8cad08ee382a4aac955233947ee560837314f947e64e189af06de278a8e6c0610301405611890148f831f048e65031811640c28fbcc6d23eb0a7c64451f3807e001a8f8cceb04f633528f7cdcf04f635528f6ce75196d47ae6db827b1a9927fe1c2837313fd321e8f58c9d190e09e464651eba3d609f413b8d56a3d7351c13d8d90a3d316fc13951e78b7e0ae4139464d8c5a19328f2cc8f1b3e09ec6a451e389d2275a72bce5715952cde59b89e2a3c3470464a51df919a15544f151dd9ad609ec6a151c19b8209ec6a7416f9a4205bc6c6518d9cea066a78cd1c12319188e37686231e310f3e1e783e51419476e1ec8a98a3b308c44844e579cae2b728ebc231101944665579119157d4756376841ea3a72aec2a98900a3a3152c76951cf86de0e1c47a51cd8dda18820bdc23102f5472e548836d12310aae14382aa9423284430e51c9842a027a8e3c0af016a39da8e2c20d043a040a8e1c5cb0c394706118822d117125568e083d107d225528e0caad079e2602791c5751e4546fe17a8338a37b2c5c58084e915bd46660d99198a3771a1c2d743ab842a087404f8e7483ff0d040ff83aa9e9315ec4544f238dce0f447a48f231e1146e60a381f2a36f051c8b251a387aa0f5c4af47478dd6468a39dc73b0e8d46d68a28ed2a367139c57f51b19c0619dc7024e479bfe391c33c8e44a35f077412051ad82723b7a8c0c2df23020f0a225c03f089530ae615889aa2bf1b648af8ad6a35732642358da8a3530f5c4a851a79a0a11c468751a59212244c271890ea3471b8c5614701921213a448941bf837e1c0220dc6ed083546862aa885aa33f1bac20d519d92ba2a6c1ee8ac29f5f3ebc58d519b8b7a118a8ccc5150ae1197e2c6865ea32f18e4178519581b213728c9c6eb157d38e606a80529c5f14442a44cc99c5e32f6664847708d232f2664ccc908d638e2717ccc31c5e11c472251919c7e3b4a8c7c5bd08b5378e6f88d2b0606378a1e5c3cb07c20f8c4ab518d920208a44ae45e78af615e457844a58bce12928c5c08f011a089a8c4c04b08bd461e16a8fa0a30b026411351779cea45dc00e51838396030a8c0c21506b545fe0048011018545f655c8ab509c62aba8acc16722b20d7a728c6791ca145ee2bf8568a273049411486e30c9244e22f4c5e9052d40fe81f8684a2bb16048ae517984b63fa28bbc12d032545d62d285a90c3144e60a7865d227145ce1bc8a74a0cb0d6c1ac816304e541361e0904d07853f4e1c38fd30c9241928b8c50f0a9145be289848f0ad145b6016814aa2d7177c2f95169835a0fdc16f83c2a2cf02dc8b2c58503e5458e126825106b145862ef85f4a2bf11348a14ad78c262b5a8aec5131c65456e2a4854502ca117a8acc2510c8616ba8abc8370b5d45560e980c2a2a70b8c1ad50d186de43428a8c15b072a3b628a7c30b1b9945361818d7aa297118c027835ea29328d42a78a2ea28f172c2e88994a28b39e42a546878a1e1c0a341c6870d6e1a0a8a1c50f0a89) (ReplayFast.packedGroup 6 0x163c57e858d160a318c8af84db09c2087404b87990f4b178c2534799a4a21fb436c866909b61e5e24885ae8f1b136c26e86d90a9b08742a6477d89b613743698f8c8e7f15a42b586d31f211c4e0dc8f428df317842d746a18b1a218c2c78af90b162c14369860b15ae2c2428984ef0ad219362bf8aec8b3f1a8435285ae8acf182c3bb44f98d8207f410386bb207d13de06c84e0890b163c2c68aed15f22b5427784f1161229fc45642dd85ba12ac002858b090a131426084b716ba314c6128b3f0eea1bfc3d3857d0a06070c622852316fd121616e8473095600142c7858b098a130425b8b670f2a1e643b187830efe1e9428184f70c36121459f8c29184215f429181c316e912162c7858b16a212142ed85f285bb1df427c80050ace15cc294851b05ba2d9c3ca87830a062d647528b3885bb302c2d88b5d16fe3114744862d0a06042423e878d0f06167c389873f0f8600846278bad17da00bc18f831105ee2fe45ef8e8d05ba19322b3c00510be00ac80c847d0ace1be45ae8c0f20461da43b386ff0ee6140c62287971f8e3f0c5ec848d184a178c8128093208d1e5e3cb84ad207a30923cbc58f0b162cc457346f9800a217c80c847d0ace00ac2c7858b16ce1e543cb86f917661f148118523169a2dc462e8bdb04a2047c3218ac7182614348128ae7095a300a563cad709b61384049896d81c2007242fc00512da2d9c3ca87830a06217c2978b59176600d474c8c63174e2b1c228844d089e2da42d786a11d5215a4088809b00392b1e6098ead0ad215ac36882150a91217e002896d16ce1e5437c90230f2e1f14291885f16c22d045a68c5d158e2d2c5a284ad04a2190c01b8b510876178c2d78453089e304a42fc0311d1211fc42f8c630a2a144c2868c1308a22b5c3c0801c9827163c2c68af890bf163c2c58b69089a143442f4b698b1a218a4b6c0050b1a314c5ae80311d1211fc4b68523158e12b46129025012641ac28a850d08a249824b6c52f188a18b428187830f862eb401782f7064a407c5f644f98efa25b476684f892db001480c847d12da2da42b3851b18172ecc3ca8b67181e317c6224bb38df21e0c81185031815159e609856718a52da62c58573096614bc5788b318b1a1434576496da03211f400285290a462da4259896d174e49a42818c0b188a159e811879b16cd13e63be80050b1e159c294852316d212cc4b68ba724d2140c5988c4501d22d9c27c877f0f312e9e2f085e30ad12da66298c4916ce30b428145678efa159c0028b6916722d9c5d64b398f2a1e0c2818ba70a362eca2cfcb3516722d9c28d87950b3e2cc25b4c57309662b1e2c6852f158e2da457650578bc616ba5b4c58f0b1611342868ae6958f162c2c68ac68acf162c2c6847f08763a640058b6920ae159c2b984b3158e14ba82bc5310ab22eb22b3c0a10ace2b2a5cfc77f0ecd159e5a28ba7176612bc2b38b9e98d3189c370478b8f161f22246c58f0b16022c2ee848c98c7163c2c5858d160a113457e4c5fa0461da437f85028efb119423b84730ef9313e184901e8efb406459a47718efa1dc260cc6ef247d2b26023847d00f92b1e563850d15912ffe015847d24412eee2948b869713113453f4b678b1a41ca59fc58f0b162ffa575c02900f9140e316858b0b1a140a2cfc62d0b1616343c18502800b00145758c5e800b167c255800517122eec59f8c1918be15646278e8920ae2d9a60ccbbb167e00145c48c19189e317c2acc58d02e215642828c2d8f061e5260cc59f095631a482b8b670062146c63184ad185a178c8128ead012614542868c18a0af167c259905698d3186c63490578a36318a2b3c5e30acd31a62cf84ab095a3a9c6164bbb98d2167c2558005171200ac80c8bbb189e146c63184b3095a2d9c61680930bc6409475690478a2a14348238c198b1a2c244319262977711f460c9023205214123cdc79b0ed11e0604680930eed167e2cf80051712415c59f8bbb0f021e6c2c68c5f02e2156282bcc690b3e2eec3bd86f924ba1e043cd802b0b1a408c60c847d24be01f2811c58f0b1a408a5ddc59f0b1e13e45dd9087167e03a47528b6697ff0224243459f8b3e496c59f459f88ca00145c4802b0b3d2cee0e18505167615f25fac1c30af914162c5858d021214122cfc58f0b16405c21d8b67098212dc6318c2d038602242be84a1890e1d8c3d1400598d2415c2508c2d000a1e542c68c5f08e6155c33e8bf51d7e2eea285c4c5018100162c7858b0b1a1d8c3c18485090e167c002850b0a46313a250c52909412f8e08a801c95d711cc634496d8b162bc2315c6650e05111601e84448943318c82b858b0b1a178c25b8e9908ca148c627926516ce49a428190630c562f8c12885af09423fdc4b6814724cd12862c5858d09422bac22b866d0a8925b62c58c4f20c62f8c2c685030c5614140829267062e0bd45ff8e8b038e25b2934c58f0f0a1df482384f6a4cf162c2c685050a06418c082862b05e62f8a932c035096e3a642f1905701263ab406181330be22174931cf7d0039415e93190571859498e2569262a0af49945b384ab006a16340499057202e41ac2268451018604cc93052658966498e2948c62a0af12ac01a858d0126415c0f281cb204a178c80b906b0266148c2b685f10da23df42a2926190c6007282bc03520ad497e0b5855918bd)) (q (ReplayFast.packedGroup 6 0x14101878d09b618dc56b42038392080c2c581bd000a191c360858903fa081c35d844d15b21144329864f0c6e18cc3438a7116262c4448b85551fa60e0455e8e85081e11dc3e186e088a307242c5886515ae07242c581bd089a2b6422b88650eee036445784f109ea2bc43f68b0e8407162c0e48865037a0014369863509b6115c37c41c9837a217c286873e837b163458681c90b1a218c2c58b05037a2c24101845122de123c56b8f910d6111462c681bd16122bb427988ad01b211442c681bd0b162c1424c85f08407162c2c68b050c26080c2478aed09de13cc56a88ad089e13da101c58b0b1a2c143f38004837b07242c688630b162c140de8977221606bc3588b1d0406410258ec60b0b161634582820f046e138473788ad089e2bb42788ad48e370e4c4b946b18b3e16bc24c856e84073d2c7a841bd800a07242c681bd04061ac458e871b08052c762c6858b160a00145fd857b15da123c3f3c5210e7d1c6e0de858d065628bc200871b15da0b142bd80ab01822d8238dc58d145e2a9c2c58b051e3e39bc52480dd050e0a545c846b18b1a00142c58b050c1606f458e81c910c63c6c78e84990d4341042d741c98b1a162c5828581161a25dc0e4820387e228ba0e4c0050b1a162c5828581164225dc2bf8aed161a15cc32386bd04061aec35887e70e36072445680d90d412c762c68977161a162c58285890ca618cc9258a6f1d36103c1f783ff16392c862c6858b160a15fc5768b0909e622b406c8ea708a12c7e29380048fd30e7411e842c8efb1fa43af841c8d43182c3bb84bb20bd143e56588a309e62b7222cc88109e62782228c7770c164582221c61308ae138216ed24b0c6e18cc10f854881071b2c364923a800b143c22c80830b1a001416e844d08a2218c28a8513086e007456b849b01ba1dda16ec58d0a1a218c28a8513086e146c56b877d09c2126c4b640058a1e116404182dd000a110c232858d18b211fc59e8c4d0ab21134228844f170e218c2cf8529006a1cfc2b6849b1fbd110e232858f0b1a11f47e38c17189a140c3c286fd08861a5c2d98f3317a1143e22c808305ba163c2c68af910c2143c35084650a1a10dc24f84530b3e316459e8c4d0ad215645dd46a18a1e163c430858d15f21164232808305ba143421b849f08aa114c2cf8c59167a31342ac8b870a5215b404d8fde8a1f1164041858f10c2163457c847d0056127e28691151fae151c368866d042a39e42d7849f0ae11166041858f0b1a116457c886115a2143c3508ac7203215fc2868ae78cda145e2cf85170b5e12542b44ac7958e119c23a8b28958f303c2358b348d43163c22c850f0b1a2be47eb80828a2f145c573450f8b1e116456888610b1a2be4563850f0d422b9e334915a958f020c16e866d18b211d459e9019005615fc7dd82151f3d1a862c7845910c2163457c808308be167c2d780090a1e10ec326c49522f5143e286808288b3020c287850d08b1121692885ae88b30b7462c8083090a123c2c68ad50a1e11d422c851b0ef911660418485091e163456a88630a1e0b7422c846100961a8222cc61308b21ddc59e80dd00563d3a242c48520821932287c0830a1e217e24787c5893217da326d03308c1143e2c6850f15aa020c3268571042e1a8635087768c9b020c39f858d0a1e2b54369877701b222b4278864c8a1f020c261850f0db21b4c26b8ffd0a91143e26184570106217c10e8777091e1f14287859e8f8b020c42f821d0eee123c16e8c59087640640078b3d08ea123c565815d12121f1474490191c6e47144b288a3014e2d745a08171163d217e261845701061524368866909f21ddc24c848f0b5e143e007843a89f3085c26c85708987151c2a2821d0db21382041c58b10ca163c57e858d160a143c0418c6322be48e42a34083800a143c2c58b130b1a2c147458a8f0b1e2bf416e8ad901062c443248a7109f214bc2619019005612d43c687c30eee036491047c38b162c4456c858d160a1b6438189170aaa3162261c0050a1e162c58982dd0b1a2c147458a8f15b2020c588864914e213e4297858f15fa130c57885871d1213c44578799846e0672261c50f0a5e12d426144f98b16048c0a0891706ea13e2261c58b01062c4456c850f0b1a2c147458a8f0b1e2bf416e86bb0a5e130c3cc85490db21ddc10780d9032a22bc48b83751d0d1e662c58ad90b1a2c140ae91c50f31020e2c5858d160a143c33285490106048c297885f096a1f0a42fc58b15b22bc4744901909e2471445740838a1e162c2c68b050cca152456c88650b1e2bf404184750f861f142978b21096a40623e2ce99006a124c73c47c38b161634582858f15fa143c3328549043a1ddc365923e8107162c287858d160a19942a488650b1e2bf40028c4516fe140c3c387730b1e162c74c8439095639e40418493090e309227cc55509f11e6616e8c5908ea119c21c8b3d1ece305a287c58f0b1616345828afd10ca1e6456c87c308ae1f1406c88af09e213d45788b0f0a1e1fb62f785ae8f8b1f142c5858d160a1f0c2c78afd08ae21943bb90570a1f162c2c6850f16091f162c5858d160a21942c787c515f91f0e2c5879915b221942c78afd0b1a2c143e184e10f8b143c56b47c38b1621942c78afd0b1a2c1410e80d924a2152c45786d90cd213c426d85af09222bc23ccc58b10ca) (ReplayFast.packedGroup 6 0x2b408141a59e861a4c333839e83470e2c91a4007819a1a7414382a10e661cac398870d1d621d2c3f282ad05520eb41d486b90c02180c12e827b03ee068c0d282d70d5e03b42d880a3000d187614385ff1e1a18725fdc6d10d920fcc5fd83c29f3f0ba41e34f999e4a02cc7bc475181fa45c20bec65d029e1c5c3a287d102fa448434081231fcd129630b84a48d3f069c34f83ad05461cc43a84f9587860efc2f590c49f2309ec6a94f8d95c225942bc8ad89f0f198c2e34f7b805601ea718c405077d145e2dd8516997f32fc23784751c6132fe6628467197d3dc66808e1d038634d27b3c251049e1aa41e34f4f81c63d3a7b0c0e3073a3d3e06c82c69d5b1c2c7564f438dde1a32756c75b082d3a7e3338ec4859b1bc437782cc9d37199c1ae4e9787ea25ca747c65d06de1a02743c23123a93a161fa8c169cc70df41c48a749c5f10848f24c638de648d262fc3f71f4531761b2917898b3033c79d4c55846a07ac629c215032d313e76783c6989b1b9c91b4c4982820e5c1984c458cce1a4261dc6e7083130b60528f7a9853086c3704c25865a1012610c66706b1305e0d683be981f3a3c2b4485f85be0d641ab86d110bd302e36886c70d21300e1a6827497f7082c2164bf99ba235f417e8d8e97db05742a34be3842a08340f74be18c16136a5efc235027207ba5edc23907f207ba5ecc3951efd060e0c1833a97a308d47e64bcf979e34941808d14979f0bfc1858d809777298c2aa88ee976b43dc1dc8eca97670e4463f4bad936a07fc4e84bab8b8219948104b918c1631525c3c5df0bc21b825bfd18b22812dd61c089a096e319c48ac45ed89be17b2455c4f309ca22aa5b4cb0f023e3a2a5b3c6651c5d2d8636c86cb0d29127606e849c96bb372c33c8dcc8f9b1bc43e64b59846a48b40cb4b51882a036c04d8226969b199433883a296970a6414a8b458bd60f0a5a0c5c10cca118a59ec66706bd2ae62738ab89673139c4eb4889948e222259acd910cee364a24ec49d0eed2cc667581c31a452ca62a981511d2e14e2590c0d90acd2c7e3328548963b110c91f488582b64422435c885163a21e4030886a963b017c02e88ba910b2634442805b11b92c3e33891308e9f113427b47078d4e0f1a37cc3d705aa3a7c3a78fa08bdb1be477a45d98e0e176204ec09d0bda0a62573d08d0ed1251633392408fd31bc43f4429d852a037414e43cb928a0f2c8d1894e959b3b345d54ac7896e417a554c5931ee12a9e11582f4836706cc28a856a954b0adc1394a8f8a86118a514c3b105e907ee11b81ee81eb009c5f140ef81de07ec07a4a0d8422087c0ca485f842a0f0a171c66b06ba0d7c17183a68e6f1cb439b47e784ee09ec342474d84b61d323efc27104de168c83b41ff87ae07fa38dc6f10e351d361ed869d050e1d341008205075a1d3c1a147d58e4a0a0a3e7c295012a46123a6c3db050e1a7415487390e6e1d143a68fb106851f361c987c58cce1a523e1c313074d05fe0bf82311f0d1ef636c920b06b91e5e88d82268efb16ac2fb473f8e7e28a41e88a0c8e7f0f9c1e68aa48ac7120c2b146fb849e48aa37cce8b1ce11b8e71f85a121f11b0e333835a85c30b841ab46c19ef207aa01bc0370875099637d82648d631044209831305d919fe118823310dd18de0ad84130dc23cd41af838d077a2f3a2f8d087020515367668bb48a2f09148f9450f8b26165457c44f98996119c2998acc89df18b428444d7836604820ffc36905aa1a74371864903fe1f7c35741ff8e861d2c0ff44c38b42038c92944438c9e16ba211c32d0646065a041c3191d210016041858f0b162bf4430858d15f2108c22184530b3e1154002850d0a4e10dc24cc56d08a306dc7ef44438106163c56888610b1a2be42c58afd000a14342938443188e406474491c51e4a3d82221c50d0872145c7cf866d042a3eea211c58f010621842c68af90b162bf4002842315a22b1c29090190a4e2b9c7eb44238106163c430858d15f2162c57e83ff886e127a103c235032907263be86ae837b30ec2874083810606f40e481bd163e020c3e28f94839315fc7cc40838b1606f40e480830b1a2c143648005040e245c2908702840f162c1c489dc810706f42c5858d160a081c0418ad8840f072421187d50f7a06f400286470d861af42c581fd040e1aec1ff91c3161d0ffe3798b1307fe2af2211c0050c8e1b0435d868108e619fa1ffc6c70f9a1f3c3ec87430f6e1d7c357900107920fa41e88a7112f22aa4731916905a60d0454741c9837a0ffc0e486cb0b16219458886ef247a2c3c56c84ef09ea2bc445780d908861e5c3bb43ff8b16163458241c987fe001431b85ad037a1b2c364858b0b1a2c140e4844d15b2108c2a48e8b0e060854106821d151e245c3bb84931cf2194c3278f4b14e22c4c58889790702155489c442387fe162c0de86c90d96001431b858d160a07242268ad90b522bc427888af01b21ddc253800b08750ffe0028637037a1b2c3638203091e2c7c7fb856d1c66085400286530c721b242c6915d161a2bb44bb8a6f154e15ec1f78be117f60b541ff8a8d08460d6a101c4db09f21dda0e4c54d09c106f658f81bd000a162c2c481c910ca080c228845709ae0b7482b4451837a00142288637098511462c581c910ca06f456b84e1043a080c92890568407162c0e48865037a)))) (q (q (q (ReplayFast.packedGroup 6 0x20241438015049616ac126800f190e01dc308873510a2215c1b588488e6b1bec125824d1b1a202c6a3401b80361bec15387e508421ffc163401b8df62024143801b10a21cd4402837d10751cd61b883651005006e0078015049a092c64380770b5617cc37d824b049a351c12d8d8d0036003c26a814b0e6a345c402883b024a2052404c0150496093c007880900ee203c3ff883590d235723ffc6fb054e1f9421087ff059220d41d3480f8df6092c126824f1a86359c405c25b10722122404c24d049e092c403d1dd19111ffe76387e48e571f941e488070ffe2024247822d101e1cac405418184620602428c6fb054e094412685a7049e30841ab9065042a1b441e388510712201a434c24b049a093c4344c2988420e7a5dbc25b109121a66a182791ad521361ab9065042a1b441e3483380ea406226ac015001e20cc26a8cbd00f9211658783a4906b20cc07e82c5108a20cc26a88350dde08dc3f2884d03da0c841cf86670a5a1a32426c5850ef9211641984d5106a1f942d6801b0b5607340d681d5035e1aac1628ead064630647404835802a08dc3f28251003609341628c2101f21d340b488351f9a25bc1fe4837971a2edc13c8b94906b092c1268b97003e1ff613c8bb88e9b199476244d58e9a20cc41b84d5058a094477886fb0496093c422883501f236446b58f51050e085462787fc908b0b143f2818907360ff475686d501f22f4241ac2511de201d437d883504b609e46148844906b1bec125824d049e351c6a182870ffa3b3c41a47fd8ffa21323a6c83300ea1354128824d058a1d3463f883d10d13d4637d824b049a093c5dc8d6b1aae2f44143825b108120f6125824d1852485c23384730496169c6d5908b107a4062614c24b1b2211cc6c648698df6092c12689bd108a096c6a3474d8efa1f9416288330312214c1fb838d06c216b42d580b7221e06bc3a686ab109f189c314885c8e9b20dc32c884f0df621a43a6884890bb0864614485384a209341d088531d5920ce419885d1e5747143f8485d90ba32f621a877c90bb13543f283c904a20054125824d0b4e3cac643885d074a2c3c2308ed3197a216a795c2370fca0f24125824d0dde321c42e88331e4a1df426081ed0a5a0c8434686d11d591cc6373873098770f9c61d42dd8b260b72623cc4724ad3bce0678f2a9d5b3e5c3f24603872e180a753c1b11f3d2a3e2e08a8e9453046c51442e182b249620afc15f05c1395e25b8ea69c5f131c86c460f8afe45ba24ec60f09391ac608986b096f300145bc4b2f800a2cba61fc005187d30e60028c38978f00145e34bd7800a2f5a5d1c00517452d560028b54983b001460e4c31800a30c2620c0051881301e0028c06986b001461a4c17854e1bec77948658afe3d42271c4e31cad21863738fd290b31bac86848538da20d7a26ac7e507923f9c16283610efa21a442b8c3b0eba3f7c3bc843504961bec42d8dbd08da1354430883d896e2c82419c0b70ef9208637d883d050e20ca40ec0d90eed2066128824d029e05444108b0f104d1ff6128824d06c20dac61088408fcb1f9441b86fb0496093c756884f0ffa2074128824f077e0f0434c81ad091e1f943738e2f0eae1edc40d86b30af221923fec7fd10ad1f9640e88370ffa094412783e707e21f9460b8818903b20dc3fe8251049e21647ba83cd07ca214c60b881c9eeb20dc37d824b049e20c4823825b10963dd47568852a08f092c1268d48a07f1dcc818503da3ae215a80fc1af0b023c82717c251049a107420c823106c220ac717880ca00315e41168f588ffb16ac30887fc9eeb0944126824f07820efc36891229e1308342164bb384723dd240bc251049a2eca3fdc817014a1fea3fec8690ffa20dc128824f07e20f6c4278e8510351ff641b87fd049600640078f090176206c0528cdc9e131bec128824b049e3a144278ead850e357a717c36b18fe212259ed2171b19285613b8d5290bb092c1268e2f190d20e6128824d161e1cd41c6838f14291cd6128824d161e31fc6108a148df720ac41c86fb1ece0b0439a885d10c220dc42b8233203e092c12691c10fd5217641c8f6705861ff239ac8391ece0b0c3fe88391ece0b0441b8857200220e437d8f67049a183412782c1057a031c10b820f043a2184273885d1d5a215c119883704a2092c3ae87570e1a1edc39a880d00b640f407680a110d2321c8fb91e51e1215cc0f68321073e2cf41d3473590721bec7b382c310c2139c42e8ead106e0064007903f0176206c0528734a07f20e437d8f67049a183412782bd043a2184273885d0fe23ab67b38839049a093c16088570466183415e821d041e085c06382c3002a003c02a8077207a161409d910f03de065c05083c906c23ab4076503d9072093412782c110ae20dc30682bd018e206c3df901f8e161d6c800c8691ffb1b9c9244f098dce3c247ac884f091e21927f3cfb11fbf092c6e04fb1849609346c482791a9d3e8e06792369f2735dc6c482fb1a3d3d9e2d585f29e1b051c0f64e818a3214ba41ac251049e3a023f2c83510b20f6c426473584960934399d1f118d91cc61e887348df7038c30b86fa8e5715e47ac46b98b56184616285f28c070944125813907f20cc2300c2510496050419b448f83723d9a1d4c48f1f250b5e30882bc855b1bac91b425d847604dc7aa81f79fea) (ReplayFast.packedGroup 6 0x13fc28e851f0d35000e00182f704aa2e5a421c84306020bfc8608b8b17a62ef2421c1550a9a215418188430a4e3002421c8551086000c181879b17ed210e42a812305a605542a690890a4e210a428c46d10a1215642a81e72179216e0048f9a83cf000c5e98b9702aa079c2a6485596862e6a001c0030ffb0bdc12a479b82aa149c2a64003975e05542a6879b0a3a000c42a87fd10b5000e42a837d06c208842c982130006065c48a485b975214cc58a479b8f36215e0aa85290a99215600183610db608845d78213032e1b342c986951cb51e6e5de830916d5156e34b879b0ab5000e42b885505ee048c00181550a9a0d845a38b93005a07948488b8290af0554295854c8f071d8c3c1894c8ed72ea43b58b6a90ab0bf45de48518a661a5c814900c908f0d9c53e462f804e052a2b2c00904e90556766856504b22c540aa8435096e18bc5d2483b8b463cca3fad09d216d1a5e29986968f672dbc15e476d831e01fa34dc5910b26210c75c8ba88c5f16545d08baf0b13132c2338ad08a6b18b4317853517511596766801f0aca055421a90168acb2ee40aa85730426086c21a8b470006070c09181ed0aca133c5678bb9174a11a44b2456582aa10d44958565164a11dc5d245658b261654567892d087e24ba29ad097172513462e585cf1269133e13d8b24894708c43fa415590761ecc53488550792128c84b84ff0b222bc42ca8ae9144e164c57685f90442084c2c4884715ee051c1fc83f70d362ad455186e7034e215c268890f200e2bd432d853510a20e345438c3b02aa1d643ae87550f221db4204853b099e1592428c2210426065a29ac2210db60d841b7853489a3101c2c88af10d361654574859315da08842c486db02a2214411884d10f420d841b6853586b62a1a268c7590eba1e443b682090a6a13442b24857a12e089411085930426086c36d865506462bd41ad842316c6473c5f548558ae6084c10d9093108d128e41d87b314d2164457885730442084c10d86db0b2a211c0a38bdb03de07b455a84a30a5e0c6432a832315ea0d6c543836f17ce2fa23d9c2f7107615cc42a8857108e426443487b310b62a1a434c6d50436218e83883c68f67088436d835f04b21eca42dcaa305aa2e4a42bc8470b22164c75c859521020bdc41d8af10ae642645d0855f175121562c885952102211c17b859110762bc42fc857321322e842af8ba9212e210c09d890f175e21460b585930db63d0c817484d828e2f6a425c0fd004a414c03d4849802201ea423c83b0b222bdc578857912e1210e5b585f592c62ef2280c5a90be900f623f9016807700ec01e8500907720ec2fb47f78fee29da41dc83b095a12c45ab8ea5174920ee2f185a30b52164460f84b316a6405c5dc883b180a14048548b2d04f627942ba89dc9077307c21e883b108303f423f483d93ca19244f1483b8b26164462d90550a32308c2998c269073002482948358b622ef2410c1230a5d020e1918082903f0e2c5fd918106b61b1c78448178c5231a240ac00b0022026403b81912421204e0128f88901f19442d7480b858a1ea2404cb71100b168471f480381ba03847df47ff85ea0bc418790788b4f169c0b085468ff707d438947f994d215d453847f7929615e453847f582a242e23f9c2351e4204ec62941a18af206823dac12710551ebe093881e8e3b39d40ca45838b0606bc38e479f809e312a3cec0a51e751cd611b80b70b0a1cae7bc81ec8e3b08dc75e46b9869a19ca308cda1060635c2301c6e90c41174e1c68f7e8b7b08d410a81eb0ac302b40598e74834306842b0879f222116d62d084df24a516ae0488fc30f5e41ba2d3c5451c7e19a4178448f8b6a11cc2e987b50f3a155a0fdc1af0b0207ec2918e32888f1c74223433d824e208a144c08f23050976095825c84ff02bc08140638042018a12fc5bd2461092e19e8a74849312ec84042438aa60602093c007020f16b42d585a722ad005642d88670a9e218a007c251049a0e3463f4007820e1bec15387e50486108416484d50032003c86686fb04860054003838d176e1f94121800706460c8400a816b0df60944125824d049e350c6a28d1119aa35641438023024d090e08380150df60a9c125824d0486096c6a3836b190e355c03a8fb10d720b2441e885484870054128824d18fe001c125824f106a1f941e486fb050e210442583f7091e0fcc40a88472002210a083c007002a1bec15387e504960064127800f058e0fcc30188170176041c12d87f91082205414380a519ad041e00c800f000e005437d82a7058e180c05d87e507e6092c126824f1a86335414387fa800f1bec15387e5000e108416482c709aa1012003c0150fca0f2437d82a704a2092c00c8243049a093c63f8107058e321c124901107ea097c3fc883b0fe6212c4208287000e35aa12fc6fb04b6092c126824f1a8e350c1b2882084930934125825118fe1bec127884904b6351c6a18cd506ca1fdc41080a51d0a204a083c7e51ece1354162840480371bec1538251049a169c127884c802b1bec15387e5002a108416382c909aa006c404903d0fca0c8c19083610df60a1c14483c9020e20e442b83a51092105c377868d04b61d6432c87250e8a09fc1a1816d0e55041e17b86fb04a2092c1268dcb1aa635ec6908dcd04be041c2d8862f0fea092200ac01b0df6)) (q (ReplayFast.packedGroup 6 0x384262dc1311fe931466f88def0cee37aa449c89307b62272627c7970bed312e0488f950529310e04780ba986f19cc3cb4c038b86300a619c259171a08ac1a987970b5d30be0479154984f19c40b386911fc9308e10b820f03dd30066108c0112b130861f383e512d52e4e5c98d1e983f420c1f283e7126d2e7e5cf84fa8913365c6028089095e122260dc169044d3046329833a981300c48654c059b2e132c6ca4c0187e22aca5fec19103121a425fdc189044d2fde6cc8477191d2fae67f8cfd099634025f4c3091b4102fe34880be97cf49147624bd59ef2089a5e9c11300392f4607f80f7044d2efe0209126977b11b42348dbc9777336466a8cdf19ce21446724bb9816e2ea25dbc237035a07b22c4cd331a5a16246974baf842e08740904ba98caa1012172c41105ca1a4400e49f59cea3a4a4f8c5210a8d0dbe86f89f113ea0dbc53a4b8f971e221a5d2cbbb14e92e863a48b4e973b167c2b44b5996b2406a5cdc11702d12e5e80d833697270c246e14b8f98c2287a36bc6d70add2976698852d1c0923b652e88ed06da293a5c5ce790a8d29be5378a74970f110c0aa40978136025c0c54b7f84560bc25bec3fd1e1a100258cc4e916312dc6274897496d7298c53684e914e52da682485b2927f24fc20f4b63960613ac45a470f8b3e15ba094c1090386008c3c1870f02512d7e2d280450086004c1cf84131fd6165428783bd05e52d6e0c5852e96b33c6c75c46979b6636bc6d88db91a9a368c2338533021218b4815869694df298c2a78a6e96af084c29744979fea007428c80af08a2125c04f473582761cd25a9c4970ad52d469039204969f452450f4b47836a2d0e0d8801c9673220427589d6965b150c7c144a78136129a592c59122fd2c8e09b812b162b3fd40814b07846e06542de81e923892bee209815b044d0aae2ff82aa95df3bec1e04ae5846e1532569c23b01ae089a308c6111a312b3e4f089cd09d2220427b89d6954f0e348d6481f85be0fcc40f464d8a1a1932551c3af0fb9258e0ae8196929b305c15e45d788ee175a49ac04d0092089a497c02303863a32496c101044d13962728a2a920b009c3e748698c161ddc26f913e90af026411348558cce44b2341c5cd07121a0a116c22d06f24432421c239035a0fd40f548358ce2059c8808b69003a3fd40da8226902f1b642e0881d08bd05be0b7879f8f3e05dc0b88d168f3f32340b98c7c82df05bc64c400380061e7a40ac0031f11204e001881284bf000c12f47fd800620523fac003102d1f6e001924e8f9f000c86b47cb80062d423cdc00316fd1e5e0018b868ed7000c5e8476980062d62370c0030f2d1b6e00187ce8dab000c5534637800618da366c00312091a6e0018bbe8d23000c8c545f5800649322f8c00324951766001918e8b67000c7854595800649520c5c0030315164e0018bd48b23000c5fe422b800608aa2adc0031f8915360018fcc8233000c08c453580063e2a1a8c00306a114760018f6c8a1f000c73544cf80063b82247c0030f95120e0018e9c8867000c73f42db80061f6a124c0030dc1089e0018226844b08d472c81968427000c92690d283cf009c5be4155a48a1a42031c0030f3e117a010c53315c9007e59c88808007007c0aa854d0d9a164c36d85910b2a1e6c85282490982146c5dc868d0006310c6048c1f186e30cc33b853315de2c1c2418afa80071b343cd86db02aa153400f868d098200ac21d80550b26164401081e700ea40bc031850f160a000c24187f4800705542a684c10042164c366879b0db6007c346802b0876079c03a902f00c6143c2728bb9044a084c00185f1106a16542c882490996123c33b8c2e80c705542a684c10042164c366879b0db6007c346802b0876079c03a902f0006146c2ca85910492429403184af16b614cc5a741e780421b343cd86db02aa15343468bb90982165462d81e70cee086e7e88af480070084366879b0db605542a6801f0d1a2ee401585290982000c36a85930426086c2ca8ea501fa316c71790b120aa0f1482781e70cee29d47e88339205e174c17a41e782aa153400f851b214a1e6c0f38c1a804300847528bae804305542a6801f214a30442ca85910492309c26584c116be00845744221961213a457c41e78a663142031c01f00aa42dc2998c22803f3b3400f8bae804305542a685910b2a12bc1248c26803f007c7668b24803f007c76681550a9a149c5de401f90ae3b34031801f00062dac01081710ed6095c3e490751771018e76685348077191c34640398b0a17e200fc1550a361532001c7fd0f36007c5d7800310ae00ec01c8bbd164a2c545b5802102e22ee416d883504f611e433b8eda8077215c0018baf003e1e6c2c98595177a2e745928b1516d63b0c22e85b31772119441a827b0cee176401d4003975e14743cd81550a9a2ef429a8ba90a66000c3b486ff086604242948b6a80072ebc00f8b2508de14745d488431726018c34d800305ee1a5c5918b8e80c7007c1108213032a079c34d401f82aa153429490bd0d9a1e6c36d868d0bea1a6c00182f700c62b4c00f40638d9a1e6c36d868d17721a6c00182f7177a2ebc2108677074e05ac031846d159d018e28e8ba9175e156c567403b899e2c9401d80628d371e6c34d87fd17791a6e34d87fd17351a6e3fe830b10ae2daa28ec1550a9a) (ReplayFast.packedGroup 6 0x19c802810101f218a479984cf008a09bc126862701fa42f4413802b22ad090e6ee8df91be61dc46ff406780ce12dc12142dd9d0a419482483a708020c847cb424380ce17bc07c80fd020218a431382c5058601541e4882700560b741218e8519210b76400806709560b744129212900300ac56442dd90160b141d280670586189c314810101fa03e44138fc10956186c07382dd172e11946d48800972f0b14313862900ce0b0c08080fd01f2209c1d282dd10162e5c7698df3177a382a749c6290c4e38143f6866920912e5e40582c5074a0b0c3138629020203f407c8067104e3f0430d80e705ba3b4c400cdf91be637744008dfe85bb20bc0048e050fda19a4824854505ba2e5c1fe4e058cda171a417ce79228a494433487ec904f17bc0058011002e00648a08ef7214a3f1481582491d0a3814696866d0fd9019e82f82c520320404038847d000e01ac07c80fd0c52410483885f7228216a48ab801d103219cc0338796903305848494007800e20aa400d0e119ed0cf63368e928487094419e800722aa2c3c4008819105e090c41351578826007473b914d044d455619e800710020e1c41748e987120e14474514d9ef206c42005141813e3de40da8400a273378457d44d589aa20aa54ccdfd153144c620882269f63078c7d88404a25b013c0ae8462a24f0c8c6145089a38a0e941d0823b032a4224081512388021014890c2df078d446e792810300c6168c77c51158532026439490f2a1f708541a590faa22330040d68a96a21b39dc73a83a4a1f70e9411d8f9a992747ac6494fa586323e92870c4af0ee1422609680351fe93ec618b8fb0a063093c0348189044e1b6c04c8b429bc301a47f98ddf968e1002687c9bd00ea1ea2682cd051a0e119c6874d0588e634126ead0892319255e4ab8da51b7a11bc64a4da9886a40ba3b8c4cb09f61dc48184d1d84761fc406146978d2e34726b1cd531b5217746d94d439b2e17746ca4b9f973e350a412c007086a20925c0cde11bbe2e046ea4b9f9ac62e046b04ab1816a2ac25c0cb8109962e7a86fc0ff17a2000c5474ab1815e39d48e383a48ecb0e241c18ab08bbb17743b250cd880a100418790108ecb022c26587651701324673b8f6c9503096c540495f9cea0074219819692af46ac23a84671921253e8668957129e0f6c4af48098ce220242419100a0cb104c2d78e850456419228bc42f0a2d435e9048900917b093c1da83a7117a0b7c82486d11d0a0f0c1498b429fbf47647ad8ae0806700cc0a08e7a876b22f42098fc5076a3f7a86acb0f24a638fa7e9ced32322494c58748bd88260a5c36d85eb1fa50dee45e88c306f62342869cdcb04fa3262868d03304dd2ade6438837099e09c21e5d0cd07952a6611d9073196d255e1e683e712ad1cfe39f8a9907b62ada866c3e507e20f6454e4a97a19a2acc1ed8a96a19b0f9c1e68aa0a19717c41158338a1830f7c1f583ed12bd42f62f085f686b73a141ad50b99d0a3cfa85bc38d07f93a3610e820f032d05ce0b98e8ca15304ec0a08404a14b02648704883910601744e7509d8642435284cc59f0ae214f41244dfd880a37f4200509781320a6a849c5110a8d42461af86d11f6142364dc869d13c942260168198a10741bc20246858dd21a1283bc0b5015e47b283acebd078d41ce09e9176851300b4144506f85be1002835c0d31f91414e18783210241412620882491d5b120c75650478dba087c2a5503d826a007267eccfd0db540ae7e08cff1dee034c1135029a48a1a326fec30f078d34162348d049bef17dc83885e3013d34c605b80ad0efa3ad267acd311bfa33d46fb81291c013f162f58fc4a04f045c5bf50118d5243ea806c7970d55401e7e085e5227e1ff2800c02521d6204a7f3cf830b29030e34880c29fcb17c432b4e158c0e3852696c0111a593f7e1138fd3869e09227e6c00308c53f161db82969f630f1c200449389261dda0ffca9f150607fc5314b2d965a13641134f9f8b061aaa42ac6f110a93e6e49a826e9f2f08dc0f64f8b8da20ecc1af4f899d0a09227c1c6d107660d6a7bfc38f101e1a3a181cd931ade0c0c68b4f75882a09243388c6a9edb0d741af830f074d32f615386fb03a202cc65e4f51a25e2d84407839e9e1b183415386fb082a1bbc92282489e170e3479f4f09899e09d277dc249099e3a1413a4ee1869a092276dcd891b0a132c6c345a783ea169a761c1210039211e52f884712013af62f08ead8d4616ba554caa90cda16ba74ecd21229a3732749c4530b8d349e1848a7498ef469c63b41ff83fe2b7a635c41504be3ada0b9cd2718d605cc63b4e8d9a4e31c222fc25f08bd3a16337866b0b5d3a0615386fb082a0a341da8e75044d39fe813886e9cd7167c228856e8e7b00c439e4e2b8b520bd270ac443225d38161138aa902d137c6344868b049131d623c846d18e9355e33982489a6b17942d74d2f886a17e2696c01702d12e5e07a8b968ab7156c0ec81cd183534461158e6c99ff0ed404c8b7699fb0ed41134cd79736089a65ec4151cea2b4a596c04f165932a63cb85f298a331446548e2b0cf63892654c6790cfa389a644c23503d531866548d0088d711ac65c8c89196511ae6308e1308d6387a630cc8918c132a670e8e151a6a04a470c4c8988d211dc6584c7d9bde32a423b8de898d302944ac4c6188e2))) (q (q (ReplayFast.packedGroup 6 0x13545d4860082ab1354202408b800e022c2f7800f02aa2f9a1dcd077238a32da0aac39b080a0ff405b81ad221d001e00383b902aa0934643882a82ab001c1dc808b0bde003c377815505ba2ea2003c3b9001e001c04542dd816e08dc11191c51e4a040c2c8906a800f17bc16e8323080a0ff45dc8237035a16140818f4b1f52001c7fa477d880a0ff405b8237035a10442878fc88773022c2f7800f0dde189c400802b086a484c37b92452052171c22142dd8dde001c814408b801e0b7404582c31f8603f41dc87111d9e3ec40cc43b9801e1df404582dd0736404c20281d10ac22f42131c26307710b7616e808b001e405c01890bd0bee20942f1847f16421e2436e8c671d891e2686f87f48ee31e447a042dd81fa022e045823b0efa0b748e2810301aa08ec76c819504ba2dea16ec00f0116413c820877d00de3784130c06f04761bbc07c826117ce1a5482b85e50dba0eac11342618736062480982268117003c377808b0c4e42f42ca9071209e088c124826105ba10ec006896f0a630bc478742dda08211fc33280b50d2608dc5d44261801e1bbc85e808b0c4e088c12486651e4a17dc2f18b210b2a410483882c304e20f241b08dfd1be230a411b83f7061e0c8405a8f9708fe15cc28d843b20d20b74130884f13850b7623f91e113be46948be8231082e1d5475882dd1a0a11d42988cba85bb214416e46978f2e203a218c8cd13860db44d740b59e4a088c0ce8fcc8117413c3be800f0dde039c1618627020203e480c806b00e2200483890bd0bee16542ed85e32282007440c808b0d2a25bc36e80531e1d022e3be9141003a20648a681050dde189c2ca846520823ccc82783c90c3602d46338c291bfa37c4029811907ee1cac2c08573011610c46de8d63170110c63c48dbc8117186c428826101162914543825b1a9d098646489d481172e7c34b84310ee2022c6b98cdf1b5a369c6d58d1b1a9618c401185b104c22caa428c7891a9e37046d28d7710a236ea427c8c113c91e2634b84af177633aa1dcd0bd1be102d619083fd18523af42ca40539452335a00dc50f1835003e16287890bde006c0298a41016e1014033800f1d09019e202840105be3c2a029c789086a1e242f7801b00ce290425f80b7015e02d4590840108222a6455382170772213c0d882c30c4e18a40038aa9003a176402985c304e12a9e05b840108222f4254cc0071ce9290600d823b00ce471485481948f130b1400d806714821e240ad8413208208ec36882c316a23e2c85b8f348f13006c520877d0476019c54c8aa703a21e22553c06700361df45208a9902b6104c5e84a9982b6104c11d8f2502060b0c3fa80d301aa40ac54c825d1dbe2a9c1a48f0e95332a642024a41a17a019c00d877d2082413c5208b7d0822087c3f8840096fb2b144f44a41a38a2902562c15d0ce61fd2520d0891db11e2620282890f1127a60188d1c937f08ec366d1c503290bae004882500050b763668a4117de2b12121c9dd0aee24c20f4cea32439006e03381e90486006c16283a7064217bc20984c50982189c8e28f25058618a40038e8505ba09247b685a50b8a26dc21a8cc905d526de23f919085d70f2434c82eb07ee1aa44f442eb9f3e100200dc5ef08260b1400d8e8511960bac1ad87f507663b2c20083fd062e160a00dc24d04a2006c1ab8401016e4712175c5af11960bac1ad48cba38e4712175d14305d60ff2464c9bf118e08c44db48c1936e08c446588c91e4623024dbcf5b1eb21a744db4b5184e600244128934848707a40338b510586090c564c5a108fd090e2fb85e3164241c420990bd0fea19c433782c508fe118c564834904852d4685e81e90826019c21d800905861fd4337867104e63b4c23089df19922732121c4130012058c1214ac9a0821df416185a121f22a04564846301b22c845a882370f3202b4059915696a3101420082df20220d5c81291c49593104c0048163104a0d5c2c89082950339cc7e0801108c527a65578f8d1fbd277e6e58f911931214e8208413190e09cc0048011009a20947e08591080a10047c19120848720942c8909083d307a421a81e900ce13148e284b7058a0e9431482c30956202c30d80e710a6321c55b85a10da23f142a58ed3233a090a429c3a523be46744e641e9858a07a2389c57b126107a603383a520820b0c1388c870c52189c40588530bee178c5908b95217a09240f48713006220944ecd0df08fd1c4e2fb85e3217a41c41e48f250ade1c4c81c8319078e100411b8b7c8e270e944ec8d9083d3410482790bd049219cc2fb85e30efa0f244ef81e90802161c28d871293bf3c941d28d9108fe426429389d99b26363433b89d313b2277c4e2856313d116262c480030dc126f61dc840090a727348ef8067233920968738f248b130a247924067858a040407c806700de16240ad8afb1bc20934128800f10a631fa2c4c007104a0b0c033806904de01d403780f901fa04043148627058a378425b84c121522c847cb8b7d080a104478d82f7044e1ca410981891cd2240c4de8cf51b1e336c5ee8588920723a44818cf51c1611a46f94903a42e47e2474cb3716a233d423384731be9209641980668d9b27245408a40890b1b3424240678c520b0c03390051e66133c85e84b71049209e731882706ee0dfc481482791d229d2412c2c3058a) (ReplayFast.packedGroup 6 0x3582428c7e5008e230442f885092071f948888c01152e489c850841122e2050c287807c918735ac14f8cea8e7f1e2400785ef0c52189c1618007058a1f9430d80e7173212dc2608b2111863c948e28ff90e7e3d7489f8f1b0a3a040c3f6823b120616844a9c46b1f1a3672481cfc1002247944e6846b08be11740fd8feb11a60e943d48c7c91a748fc2908b1e8e7f367c5fb89cd1056168439f48c3801e130425b8b21000e2e643c485ef0c52189c16182c50fca040407c802b118223244618fc11eba026488a90f31e363b5c28e818b15f6084c244852f02aa195c17b89031a1e3e346f648c9808a3ccc80186f70b4a133c57d84fb08a200740d886aa9187001c00787e50c5217bc3c48b99096e2c8408080f91182186c073873f1b3e006c5de84731c2123060238801211641fc40b845f0b4a1c0c394811d09f63fc242fc7e503e207cc0138f788faf114c22a8e6a8f2711442b546d784321b5a3c4c435001d1cfe6af8cdd1b3236548708d968b1333a414f8d6883f70eec7ae40b5842a027c73b400f816a405c07f803101ee0b0c7e185890826003c3148627000e0b143f290410bee17842f187970b2a428c59086590ce2217c0fd82130f12253c39f80ad1cee2f444f482891f322b2471c843d0a5e191c4608e5b13c61e4c3eb89c2918347848f784ad19251e2605a800f202e0b0c564800f016a405c23f8007001e47942c48413016a03fc31386290bee1e5c33890410bc2178c590859500621f94231878900220a2438e8e5b1b3507ee01887e503f645fc735485f806230bc4ec40b5858602d421d800b1f8200240078f25000e3a648508589082618a416290410bee09cc2f1879710562c8440b8c1f08d6272442f89ca816b17dc2f2800f0586001c05a8ac9105502d62c484130c5217dc3cb8671000e179400785e10c4e1654820847f016a006c11d8e5a917b0f341f2895286bf02b4059835e90bf24ac0558bea8faf0e1c1f388d28f271d1c34087d70f26217c46185391381217e1f389e490574794407d1f723ba0a7c8f845898b12003c407882b202e471476c482b801e0b0c8208271101e321c2c48629000e0b1480b8e99087617dc1118f25214200242f18797183e205c6c1846b1db9203e2c4800f101e08ec80b8e990d99203e2c4800f101e405c111480f800e0b141cf83a52082162400786290c4e1f9434b90171d3210ec2fb8f25067200342f285e1078a1b5234bc6890d2d16260078589043e203c76c8589058a003c4078b950dba18a434a87a8901f319c506852d028240da2c4c589001e18a4820904f10563b642fb85e10bc61e5c5628b21101d20ae82790410b12003c3148007058a1f942fb85e10bc61e5c590880f158a27a4844480f8476199423f80b5225a27a22c4c00f08fe17dc3148797001e1624161904104e2321c8278007058a203c405867308aa150c41580ff01ee00c469880c2905717dc2f2904f003636444e989e30cee364c32b85272372307c464480f92de269440784311b05203e1ef89c28ef70f140d88b7f0781162683882c3000e0b141cf83a520822f94827800f0c52189c2fb85e10bc61e5c6f88b210cca11fc2318009002603543bd80ff214616248df477ba08217dc2f18b2108c6013c00985e1209e003c00382c51e4a0f142c8894f05ea479419c85291192274a244c06f1dee40c2007c833001d05562f28be6801f003c00382c502aa0e9c080880f01f21224209890501fa0b0c820904f0cae3ccc87c85f70bca006c3bd90c104951dee6288da11a32349c6c14155891218a40aa44fb836e06d4355435f882639dc00e822702360d7a244d01920e2003c407800701fa122440582c5073e006c6c8904f0cae364c33b8a752182360a244c06b08ca001c162800f073e203c07e87e501ce3b143498be71d9e198433190570bb617945908b410a4e122474190850789122630d894f0911006e6cd8ce7053e359a007d019000e1f943149041058a03f440788510036003c41580f9020210cc01382c31e6601ac00e905f20e2027c0db81b50b0e253c6cd89d50dc60c4c587401ba032203c41580f90202001c16280fd10a210cc01382c30c4e1f94035801d09f60e9400d83338a5a0cca00dd04f05ea06d400d874f0ef641c404f477b813a41e484044fb9056009c07c8101000e0b1407e880f10a210cc3f2806b003a1194820861b01ce195460c86e1013606dc0da8b210b0e253c23185f70bb6122642f84fb0ef61d8c66e84891b31217e4a788c89057406400382c501fa203c42882c320823ccc07c81010c521f9403580711056003c45e833b10be43e44a78527148122f6820904f10a21f94314800f1e66189c4608339161e22f429385f71d06253c520cd9b13ab40bc464ccdd1b3212cc6ce44fb9b32301427d48c18c520d1c1a482df044e1e5c3fa84510d5520ae038806b000e0b1407e880f10a2413c82080f90c521f9441583a50676415c2fb85e50f2e19cc40085211032151c8e4801c905701c40358007058a203c428904101f204043f2882b20be213a428c411129e2e62427c6290c4e39ac32a852f1832084a415c7e50b0e25bc32a8c6708a2306466b8338901f406407e8101000e1f9403580711c9a14a436044d5828e1b020aac4130cce313a045c3391faa0bd2007c6670f2e3dfa003c2c5001e001c04581550736)) (q (ReplayFast.packedGroup 6 0x274130800701fa1f8c16282c320061014080883707fa06b428780f9020e20042608e930ab63e5a130c09d099e03e407e8101000e0b14083840507fa06b42a68261005637dc73b4261880a0ff40d687e3106e189c3149027189e1b444314155800e041c16282dd0809014e267809d00a609848a8815484c3001c08382c501fa01bc1308de1221e1012130c06f01fa001c08382c5209e3784820826080a7027426786ef00a61f140aa46a1942627ac4fb88dd143a0ddc1188bef1d66105a0aac255190e20dc37782c505862adc1378271181601345da85911751014e029809d099e095441b90f3242a055435386ef0cce001c083904f0f2e1a820aac2c5000e0554353c007020e0b143be4155820e055482783fd0a621a9c2fb4053813a133c12a82c300a62b246434053813a1d3437784cf000e041c162810101f21f8c03588370d2a1b44330866717ce014c2f28f0e8e77001c4c946a995f6026c7f8436b93fe28641b58a06899f133c04e8007020e0b1439d88250f32262c4cb898d1186213c4658991202a1aa445d48cba2660b7420048c3800e1e64412873b013a406446188bb0476056c82548c3899e209400382c5013a1e644cb9019131a262c2aa838723391e66412873b099e027400381071186213c3548ecd058a001c4058798909f001c08382c50586040407c802b11821bdc400884e9187209439d809d058a0b0c766901910a523060379138904b001c4c98825013a3b3464382c31591060650c818111c9213e31386290bde419474285c6904b0b0c04e873b210e01d426782c5000e1b8c39f89931b1a202e4058a1907062392405c3850712236a402cc87106e09bc7cd800910491e267bc8dde8e77133c04e8007020e0b0c76687890e761aa4402880a8e773b340038107058a0b0c08080f9200600ac21a884f1bc21cec5a78d8d242e261a427cecd000e202e40587999fc236323c4cecd099e027416180070f1220148688798900b11fc2d08799990e264a3c4c02b087600ac07c80fd1d9a0b14232807500d611f46878d8d000e041c876849f000e041c40c801d14fe0b14838908122811cee394815d0846421c41b8bf1132d1aa6170823b1db206648e280af20e5158612d83430e762fba267c09d12dd116e12c8271076b2e3426742eb81a603547df4223961e16847ed40ff8b4616a43398482813b027411d80ff16f60b140038107080210441118195080a0e6c8e28ab1013a08ec07f8b7b058a001c08384010822088c0ca91c5076a10141cd82c321f6423c72f8b21109d088e11d80f900de37845fd40ff813a001c08380ff08b60bac0ae823b000e041c07e806900de063c111872b0dba146c2a4445b813a0ed40038107169e2b3411182eb84760bac8618b2285d708ec0ca8b070ac23962111c23b01f23fcc5fd40ff813a001c08382c507360ff407f87f10ac2471207fc23b01f206242a6409d8f12001c08382eb058a23041d288cb100a1014187832316f60ed416184890e7e1aa450f809d199216847f5845a813b001c08382c5074a232c16180d9164229fc305809d0b42088c7b680ff097a1b243cc48c1900a0b141758007020e2302354c401219a06e4354857f013a15ba460c6ef080a0c8c34685ef248920161758789000e041c16e4799882612245ab42eb85d620143c483b5058a0e941d3830f063e0b0c00384891da61e6416282c3164229fc04e85a1219a088c755917f0b461182175c2c5100a0e9c187831f074a1e241da82c309123b4c00382eb0f3344f46de42eb846e104c0038107058603645908a7f0f32168417581d1165a0d7a428cbb707f9213e89e91e1132520163778789076a0b1416180070c4e41c41319017217a17dc91f8f250b2a178c6fe8c2916420d841c783f70ac51e261da8007020e0b148798789100a0e9c1d2830f00561bdc8868feb05c61fb2402c789076a43cc3778007020e0b142f7902906461df23c4c3b52031197e023904108c1158e4f68a2b0c0a197a244c805161d0ed621a83b5208217dc2f18b21091208ec2b1876588fe44b40ca456382762dea244c5f70bc62c8483890bd208218a431383b509120b141d28413049219c423f856308c51cfe00390ec876b12240038107058a0b0c08080fd01f201d40358071074a189c3149157076a2b1c8a0465f946e285c4f68993145e280c50786e704b6197a244c4890c4e1cfc21a82628e7f11fc3778007020e0b147a190290da21b742f285ef0bc62c845a0856380120bac41282371bf9122600382c5020203f407c807500d601c44008a7f020e122420283fd034a153429685271cb11226377832106463d0c81486d10dba198c2f285ef0bc6213c8a0851b003a45342b88a27146e285c51585631461088e1d28f25238a1e647b686d11bf907ee3048e14801f1d9447f83851215001e766800f098a1e2400382c50e7e122479291c503f6255c3f28c01152e489c11b90a10a9a050c62d41fb8912471479282230e7e1e2400786290c4e0b0c00382c50fca168425b84c116423fe460f894f1056321c28e8fc122361fb4008823b04be11740fd88d31089122639f8789001e17bc31486270586001c16287e5020203e448184b709822c8442888c11dee3f047ae8099222a43cc76b8f3915f6084c244818b2182055447491049183240c90688c108d2230a460ccdf053e) (ReplayFast.packedGroup 6 0x2382003c0070e7501360e58f24800f0b14003804d142d04c649d83ef1435041e0da872880d72bec7428636809b01340038143009a001c1b5800700d601341e4810704761d4409c85bd032904761cd896e80e31544517406b800e0b1450b806b000e050c026406b846e047403884a3000e0b14405806b009a238451a8a1f146e01842e8817f01fa32ba08ec2c5000e285c08e806b000e0b1440582c3146a27b447081550dd608c45c4841f14561d5430280d11d620abc12c825b21f2280a08ec007058a285c038c06b000e01c41c1837712de235a038c06b0dde1f14035874d0586001c4f688e1145e28dc50182310dce096c872841e80d70b140038a17023a01ac25182c5087e013400382c306c201c40984143a27628da098c3a502620e9a038c055020201c2098ce3f0912168418889de80e303f4470817f146d01ae162811d087e01ac1d283a7009a0b0c24482df12a901ae16283a502ce104c1d3804d0792001c083823700d604c472680f7015a3ad422a847e80d708dc07c806b00e22f52098c46d238a3c9408181eb0b22034c0988143003911b605680b303a644345e8443f823a0d840aac73f0586001c51a89ed11c228bc0aa86eb0462196c20f87590eaa1e443e88eb10a721f9c21e8bef14fe28aa0aaca3511c228bc375823102a23d1a08ec11d058a001c50b411d88da0474319865f087e18cc0038107058a0b0c0aa4697808a3e1a0bfc3e307d21b9c1e889fb128205fc34b8a0e887f18cc53f846d023a0134003843e8cbf001c6648a1e89ab086442e81ad201910fe50f88e1145e28ac118843f09a918ce236811d0cbe18ca34bc1231fa9197e08e810101fa011c03e8027009a001c51b83e307d20f444fd89411faa283a319c007143e2384030863289ab135451b46339d9a32622b1c237016e040a2adca2507d224f227dc00b0f49133e1f183e1128511b608e86ef009a0b140038a1f142e23842a88a2f247e19541b5ca3707c627ea0aacc1900ca38fc10f8154823b1bbc0038107058a0b0c4f6836b023a30642678c19000e041c16282c308d913561b083e30dce27ec20f838f0eb21dc4501411d800e04741628a17009a0f24161847f086a28dc82085f707d20f4454085e112823f2c50744cf899e11fa236c8011c7e055680181551c0a11b2267c45308da0e3c404446d8dde1a5c1cf436b88262e3412d8a02823b01c403580fd02020b140038a17009a0f240838a3707c60fa44fd84d51281027665a8e2508ee386a026c73b099e13ec037807501f2040408e809d009a001c08382c5058611b41b584131d9a046479985a30c522322236c4fb00ea02740268007058637a46f78ecd023216842368de689f7013404e8007058a047440582c31d9a200408c90031c7e1cfc6f544cf809a0274267411d813a013408e84cf9d9a09b66c18d9f04fa323a130cecd190d047604e86ef009a0b0c84381191e66198c34a41199b06352413c8d9e813b098408c809d06c2013416282c3000e09b412c85a114fe11ac08e426d8232013413644a3800e3f821dcc6eb083104f609e812d0039098608c804d0586098208eca23142627ac50e86eb17de3acc20c411982320134003811d210e0ee2236c469143d0ee650f8d9906de366a08ec119013a01341628075074a3b3471f873f1b35046602382c30b42040404e804d000e041c1628119074e0e843f1807500de104c6cd8835169d0466843847d01f2040404e804d000e041c5cc8d9b1fc22d3c1c6818f0e52047484585a50b821c0c08c85211fe20ce40da82f4823b2c8422b809b1fe2046c08e83390e0618cc82b41b1997211b4658409d813a0e6c0d883b9009a0b0c003826123ca16842358a1e877308ec0178ebf0d9906c604e839b03121f8c03a80f90476013400381071732366c6cc897b044e06c450f836f88e6119c70941b180ea1bbc5c88bab04921a343cb86350d5613ec0c0c1b11fe102760268007020e0b14161809d04c206041c7836f04aa47921b7c04d058a0b0c00382590b4229fc23586a083031bbc1cf826d17ca168c0c0426d9d9a4792130c47f1d9a16848f2409d813a09842098667071e0974377868d0202001c08382c50c4e17c43f68b5f005601f2130c4130cce10d412ec6ef189d02763778007020e0b141cf809d032717bc0c0c6552051027602686ef058a001c08390871b322e641cf90410d2e306404e913d0cbe29fa0aac6070c123d4204ec07100d60b141cf80f902021bbc1b0804d000e041c1618627210e2e64820869718323d0c04e92450bca05541138f7908a2084c2c3852f06263a0c2b14155842a2e6c3708338813b200453f404d809a1cea029cafb21ea31fa026c4cf013a001c08382c502aa014c0c08837190e064c02683b902b610141fe825d01aa1daa0c9c181190e20dc11d8007020e0b14161880516a2064c136825d0809060611d802f1cf647147af405382aa014c267809d030203e411d8007020e0b144604181858a001c1b787e3106e01bc034807501f208ec08387890e522d3c6c64155899e06040aa8260809b0b14161826f009a10141fe81ad0b210986267825505860b1404e84cf0302214c40282370809060600382c500a6202c130855b01f203f40808055099e001c162840507fa15340a681670e7e06042c28747176e048c4fd8a1711c2128c517455b899e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b12478c6f10f9a1a543328a1486ef0d941be837713220b4474f88f093231f344c84aa9990e3b3c554473f84aa2ac46438ecf15521cfa558c25506fa0ddc6438ecf12022aa637887cd057e116a551caa313492a9e3778594954723341b38aa30f9a26ba551c37913852a66371826f0b4209c40b292508d5b1ab443886930d5a26ac7668b3515bd26ae4d584791d9a36424d5cecd1919233e8ef887184aa3632356c6930d5a0d444418e6311de16fe2df88709107269446783511356220c46648cf89860d444d28a99000e27a446885cb119d2a6672983091b960ca46a049e98702278a438ce6306fe26ac485805f10e1220e1c088829357332c1848c991ed2320246bc9ab1cc623941bf88d68b7f398c003837f1216247c2e782551b95130e4f489ce86a30dec76991df174a2704731836506fe23e48c88e9102ce3a2c87c84c322ba2a8c2df90f5084a0d4254bc6f114fd293e462836713592856477855106e2293a4c8c37d06ca23da490ca1519311ab676689210d2636346c98d831b1e1ab46468d91166a11e457149218d2624847668991151e477c731837f10e2242c02f8c9f060e323a08dc11b0789293652688eb06e2268a476c5950cca23b253fc6ef05a1248676680070d262a5c53f8d8d1fc2477c13683ed191a2cd4571806112412a5e1bd82bf13822a3c5ae8a74951f366c1838dcc95031bcc4b94a7f974a269c7054a6792e61bcc2fc4a65822e0bca52dca5114b60302476c8ed0aa223ba52dc6f112e5294611f86f10859128e2518aca93833b4c8ef8ba50dc6398c1bf89c094332b1c26f495989e622324a7cad709b5239e1e083c3051a2d0a41ad08703491a5e34b8ab307de25620d2c1a505931054163ca19058d06960d2807f000e0b2407c802b0dee214c3d947c39daa137a34bc3e307c225aa171c701024a23a20d2c1a51002294400382c705c60e943068ee50f6a18a42f88651189e0d3474285e505ae00ac60b46518c1a1ed42f787ed1d0a09a42e345eb9abe350c6a442e38d1200ac03b82e30ca218e447342e380ee01147728c170f6a18546f882bd0bd61a5a0d2c2e3074e069452845539572226a1ddc5531cfd0b8e50d880114b6294416386271dca0b8c0158077182e011483882bc85c718a431383a50f8a1ed42f788351d0a253c3e183bb05c60114015807685c70af42e382e294b70e3c50d8ee50f6a294437787611e863b8c0159245058e179460b82d694a3286c1684a458b463b8c16b4a41876e0ff2511c3b7080128863c48dfc943710d45094a19800e0b22308cbcf0c2105fe1a5817e918729ec8cd48ab8bde1aac3fa4637842a230a276c1e103aa089a0eec8ab09d907460ee81d1044d17b62f685a0822f045c31b4a13800e17e2367c6dd0d9e1a52503c9ad175a273a4ffc6670d1927ce6898d6c91970e2446549e993460e0446249d9931a288c2e68a2093ab3c6c3ee49cba32e18e44e2c11b022e44c417749a794ea269c4d185cd14c9269e2e889a693830d9447c49b19cc60d9c4d849ab932e43bc45d473f8e7e297a4c8ca75134a261e1c488ee8e031c0448c4983860235da413d07f2042184c40e437b904e0dec4c1838722e5260e5ba89c492fb16547844933926601c2473d09b073d232e1b988e69163104c33387968c4b1a2c46544858c4a1212455c8ab236622c22adc55b142525ee823836a929f104c7c441c19c3a342c0e08d3c929334340e08d3e8947128c4874943867641bc19b43bb8bd63ecc1dd829a89db22a457484ed15e524ee3698dfc926710d451349038da21b1c34648ff9a7634240e08e1a8c8b1b64369864515ad23a64b28b7112f91a5e3da80770d2e16ba268c4d11306174449948dd9a76342471d8e4302523902007c00f23fd236e25b901891a73a1435347c39dd21f0a465c6890f2e110a464c93913fa0f744f942e3843a0b8c3f647c38f8a009c03b86a70f86426a461c20d03d51e761f2879c8d831f9436048658f6a2192098d0c1026123062e08e7c90cf087c8134863815a32f2429c00722d5213e3758e8e8b7b1f942de484981a609fa326c6a50c99211e31c8bcc836f06dc5a947ed8f6a1fb20b0c16116cd20de0278a8e876b09641da4835800e0b1a132c24504c9209632f91b4901b1ba4783480b87ca30b2404c6712201201611a922e8ffb1f9472647e789be16822a9c4e71fa2244c2a98af88f8b002c4d547a59ace358c6de4799812a1ff23becb931b111dc619b8a2906751b8600588488d9b1b3437083e307d2252a3a8c3011af91cfe39f837906ee233239fc8ef0706269239dc73f0e750d6e1ad824d06ad1d262b8851b0add1cfe86b838307122b0239dc9c313c60e1c46646e194be0fbc4ae46cd93022b0c1f08a768d4f458c7a246a18ae2146c387465f90ce46844064363908e197c477836311ed197e1b6837914a118de08d82268c67005c0da90ba825b04b40cb460582ba1d2436e84848b2333e42578dfa8a7330346cd41ff83fe2b8226ac9010aa22aea267c8b90aa225da251c55115d90eee1dd83388913252452d83e914cd11b61f18998887f238451a8387142d0dae55482488623282482e4131899e04c216fc885047624d456982728287050c50b42c5969e2e843688aa8858724d413940b3815a02cc00e42af835e13520bfc40515ca0ff20aaca0304b627b2038ca1f00e2) (ReplayFast.packedGroup 6 0x3a443e435da1a636320b9c7b508fe16842298a191de9003e041816d02e61b3c37182c7001e46743d48cc90c1a1e7c15e90f90f6a17947428ac706ba137c734400f801e3632371c6f3246a1b8c45fcf771b7922ae59c8dbc8dc7277c003887d1256029467346cf82e6405a1bdc0e30579090e4d68375139d05ce0418d8d02e61ea4163860d08fe1e7c45582bc82e71bcc0b686e3010636345668627117e10d42fb90bd2082413c2f1879708fe1bcc91a89210f6a2b3421b837b119a20dc0b985230a520c5c5ce8dc906ae3ebc1218375150d0dee3da8f7d0d9e1274441815f003905ce466817306f6274a45fc01b11571794438c4350bed1b8e041816d1b1a001c01886e3058e1ea4306815f182e0af40488c088dc7001c0b686f3246a1b8a3cfd0f9043a3adc337835c8dc710d406046959eca16ba041cecd0105130e45180a512c909de2618c6f04fa09dc678420d86e22a22041c3a90106396c7698c87086a11fc2d08ef520be137a041c0830f6a05b434a81750c4e18a42908523066e083437182691865083634a81750752020c3da86270c52114c291816d0a420cec28685110a360b242fa8e7110e20b1c3d48fc71b123644239820c88a711fc2298e7118663a4234ac695075205b464391df086a274c3cf85230a52051c2fb88cd0bc62e9c121859102ee326a2c8c5911c011e7e643879f11991a561d480830d2a05d4291808307521a540ba80310592001c3da816d11561b8c1338c27058246bc290833a915705b41648083000e148419d8337117e406c2e183b30fe91a56018800702da321c87c91df086a1cf406090b1011a023c0a388ab06760cdc1fb90d90d2922ae0a387b50ca6149c6418bdb057a0b1a106c0071b12311c3f685c324a222ac1068c5f1f1a363a1ddc3bb205d22fe13a910904e20adc0e88740911f2734466855113b521c61f983f910e11f7e15887de9107092412f867290e3109c2128871002206ec49a487184ea3b2c784481f8566089a40cc2c705a2035c15e47e79b7e12c46d744c399f631c413d8cee82df17b423f40838752130c0b687e70e763b34438816f1232246c1b9867b0b9a23dc6e9881f11fa24742fc83db04da020c40c487190e2246448d83730cf6173447b881f1ba623f4196826d07b2051c45c487187120dc4549881f155617e458d83db04da0c5c7488819886a3b4a3f3cecd09861f9c48c83a9123617346c847e79d9a05bc3f384c3190e0ea429281751a5e3b4a3f3c5f9075236246c88d9308e619dc21a8ade8ddb44242a54695a03614ba2dfc7e71de9130e1d48d2f23bd0ea64b7816c86f702ac49843678afe0ea20a4c149207905b61b3837b11ae21c41b3837b21da235c261800702da1b3c76684351b120e06513888709ce28aa1bdc4c306ce05b42df838110e20dec23f8ecd0e7e277a1c0c381119916fe26183670dda0dec34a82c10b7e0dfc46586e3049516fe72d89a50dc616fa39fc2c10b411bb61c084c3000e05b434a847f1d9a233464385a1058223bc437890107be1bac33f8c8d1b1203a4789469587020d9c48d438186ce1a5473186ed07022692376c3670d2a398c4f1469590e2130c1b386ed0d2a1cfc261836702da001c4408e5b0d9e10d44eb89d309ce380c655867702e2297239fc73f0d2b3b34261800706ce1a54643816f0a4605d239fc36713c51bb61bd8e631cb626942df82c10dc51b3e3da8f7d0c161134270881901ba10dc00e46959cb63bf473f42db81ee0b6a2dfc5bf11a20da445f45bf870226c21b3c5bf134a16fc4c985bf09863b1433383670b7e130c3a689e507da001c3da8ec50cc61bbc5c386671d9e1a544e1867f082e1d643a289af13b63e847ff82d313722bbc356c28f058d1a562df88cd0986001c2df88810d261ed476286630dde2e1c33087ed0bca274c054852d194a05cc16080c1133a3a5c14389b886cf23341b389ae8b7f05b412a8c871f0205b43338ec51a5d146656b881c898734bc0b643519ce24424032430d9f02321a16ac579115d05b60b689a51d9a0c341a8816d23be0b544418a8e861b0d44467816d86a205b45d28a75130e21c20b6c2d506a205b42df887082db0d440b68ed3061a26ac731837f06ca23e428d8e8a861b0d4416a830d0986242c12a8d930c922432261c35102da3b4c12a879f190e147c0ba4377949a293c1b2837d11e50d4634982d58a4e05b6356816d06ee095416a83510e7e26944f488cc86a30dec76991df174a0d444e08c871cc60dfc13682c102ea247c18285250b9e348a1bbc2d51356467216ac16d05aa0c362618e6312160dfc47542d58d5a09540b688711da6477c64381750a4a05bc48441759d1639c42a285470b8644220b6c8f1143e23c41bb86ad04aa05d46c68ec50cb23b3c5b086ef0b2a001c4e68a63190e23b412c8aaf191a0b5433f83df082e016c0b68759223e223a0bac37704aa363447889cd11e205d448442d591d61b3c7678b610d2a17c42ca897d076a199447982711ce2004c48382b11b0a465c2998d6f1b160b5428c901111f505d6356825506ee3234478864700b605d40b88add14c6228c5548aaf07be1bb4186841e91e30ddc8ce837713550b2620782c891db1bbc6438ecf0f9a0b0422d437795460ddc39fc25521a50dde1bb8aa314c60df4484437795461cfc5b08ecf06ee23c416886ef11da)) (q (ReplayFast.packedGroup 6 0x391c8d8867b0cfa392a508cebd07891c4653a87111bc5282e7078e090cee38324f4cc17059d279e08b82ec8d0b366c8a78d208bcf173434245778bce15da13dc27b23c927064e0809c939f3adc77a82bc938b25644a549c188e611d465c49b1998a392423c8e42889f113c30984da935b06ac04f49ab88260bba4c8c5e108223a0c3bd841388260d243cb46438eee13743098460823f190c08f896c9237246c5314987977e01e2228c4510b0d260e0228f7a921b137c2d0890c92db241c4aecad70eed256e87a81ec8047347c0118ce292b3245c7b8493d8826402a0ecc1d9039a143a490c00d2225247e31f8544923b0d241d98248923729cc27a888c8ae31044176445188a215c2249c01d120e124a035c3a700d60e82267c1d7099d15de57b857716251fee3fd82ee8c830bb432083c49233104c1158fb70eed245e0e281c719a110fe21f8b1a860335fc6cf83011ba5099e13383a0922b0524865490d89ba136c07091e890bb085c10781ea877b0d1c1a483bd10ba089a31ec63d121a46a44b5490d87de0f5455048cf881e10441e5427b91a20c044678d4504f635fa35cc1750d710bfe17f8d1e921711644e9490781ba25b2175d1c50476040c175819491fb0eac0ca48fb9f1a47ba2a4c8bd0a9123160c3822683b723146cc41cf83b6073c11346858dd2284434248f9813e39e21dec227077a299247bd1e523de071c39948f59fba279a479c62b1d160e82478c15d0a9223b636488ec8c3f173430f47f98ff229da476c6d10db20daa475ce6d05e2055c0ca48d783e63b5c2244867a1b6219c0ca47518ea23672468cc9f1ba609ec6ac48cf993e0c0464548cb8cee33aa0d2c39907360692462c9831b851d463a88dd09187366c6e683011af522f636886d90dba0daa253c5e3094d22ae4e282f0913b3f1c738837a8f970e341c58834894b178c76087cb0949226644c8a68912f225c6cc46f991ee245448e88fd0df2245a44cc95914e5225e6e1830b1a3d224e0eb80be8f37077c0e9879a90fb0f641f88aa090af073477545718b3e15c2424c8bd23b6256a3d4c55313a5050e3d481428f3f1e7c44347b3915202944b847a98f522b0c1f8895c8f530f9c1f289808337066c4c6474f95ea153c57647118e220c2417e8d288e2334e417d8de48d2b3a1479a4095812a215a28ec51d0d291bb605c80b11ce91b8e3488f8e8d2f044c34d455b87620d5a236cc010ab50f2e1e5831088a7114c4c2846d13151a3e34786610cc61fb2319cc69113117763bb894f01c211820e4c6e70391159651b8ac3079a2ab21eec93d07ba282a244c6970911154e278888086b32ce44e640b586b20d5c742821d0bc602d2279c20f1e0a07b21aec98506ba26a2229c453138e0f7c4d444d591260f9c44e83cd112d133e09981cb00060072229c3ed07ce268200fc01f13a510fe2bc8b1086bb0fc449243299b0a35746c48d470bba361a161c4d5155d02f605e916c84ff154c55a42779c7e1bb2136c4cf12c9098610e8b1e8423173c51c41e9898210ec8208564833721f4052892a82e70dcc47a416d876a0b0a07fc11705e1003e007819901fe14b434940ff81fe05cc4c940ff801e06640a0813b01fe05cc2028c1f02da31444f1416d801e14b40cc40ff801e066409d80ff001e08f40cd815904c2066400385f91ece08f413f8fbe81ff0d74007823d03360564750821103321ed407f869316c23b3c37885f1049209dc2f2924481ff03fc69780ff16da003c11e819b02b23abc0b981e9139a118466440ff801e3a843798eaf06ba05b420180ff0a16066411e819b02b20b0413787b502e604fc43881e908a609b456383aa84db0ca4739826c86bb003c11e832f0bf21f9421f835d059510fe007823d03360564750832f16da09d421686cb04c21eca1b4ca8f1b190d760cc884906b90d96461881886bb00d48c6432f847a1bcc216430d8a46151a108c211043e066a13bc141027609dc7df426da43a050445589cf135a0da44d14261841e3b9a0b9c173001e06643888261058e1a4c767832f190e0ac47a68c25078a2554136426182e60b2400781990e2208f475086f10d263b3c1978593190d05ce007819900660c341308173001e06641ae81410276148c0ba8a6f080a04c4136430d82e60b2400781990e2208f47508eaf0336056421f82611ce23e6c15f8b7303320d747e3814114aa29bc6c4837f06ca255c542417384c20b24007871102e60b7c2e2847e82e70c34163826105720b44314817285230a4415e430d801e0664019800f1d420c3221fc6f3058210b41378329190d09de319840282db47f4007c00f13261ea40b6896f09e609dc0078fe121da264c51982d1086a289c76682c7001e10fc64382b90e9e13946c444f382da25bc766800f13261b8c00790ed1326321c54c82bf110e09dc5198fe1086a289c2798d888f533b341ae42779d9a09dc007835d132509de0b6896f001e3f844c98277058e1834314817304c109de0078fe1086a289c0038887132643b40b686f3058248d454c80c104ee1e7e05389408dc728d41c488e08107078c060400f81063b341ae800f0bf236f47bb843513991b3e7e0801a875312ac2fc437b8c2e0dea007c3a91d9a003a229ccad1bae382c13d84528487090c462400f8106003c1ae86270c5205cc45f89cc88a732b48ce8dff19ee) (ReplayFast.packedGroup 6 0x2c3436b85130a2a40d424b8ff10936138c40b8623120106d63da818902620e5c0378069047603e43c48226830323d42bc84d0826304a429780750312001c12a81811d8e1f940da840f072204c40fa8611134e1fdc6e741b59d8e1f940c081290a5e06241d0893d043e01d4037823b0a223fd47f887290d5206d43ee880909be435210fc1290a5e1f94098825500ea071430887f7043d0a3674e89a71b95087e12a8007164e37220e2c25102623ae20c0c1290a5e0e540c4839d080a1f948048903026207d412a86110fee07d412a806f00d206041e58d9c83031f9447382c6826308ec28a87ab1fe104a62968527026206644198129016e0892094c52d0262066441985270a42060409482df0ca607148438330838b0664419823b032e001c0ad8157042a0c6c17a81c5085a1b1c5b783c4838b0664037823b032e1f9473a81b7015e056c03a8007051a0c547c68aa3038a13447054129830214b4098823b032e056c0ae821f02520bfc3298007084e32a45b6867285ff06042968131033220cc293852105bf08ec0cb81990fc6057410f821500ea01bc0038eff0cae0b7c75482ff062a2df217fc2ff05c3363c6aa8dce8253060429681310332149c29080fd0476065c0cc806f106601d4003840505ee0cac170831502b62a8c67b8e071a6604a472b8df8862b057400a8b0d036e39d217fd21d1b910b8611d819702b60a365518d8e8303001c2968131033201d4419823b032e056c0ab821500de0b8429385210caa1f8c7678b61232e15b40c087e514a20f0c73a83cb015e1f942498d9d1f1a0a345b589c4851b399429c84731b3d06067678215000e100c5b783c68263149c2968a1b02622c240988a1b0a4e14b411d901900d201bc05b87b50e5504c650d85270a5a08ec18a839d0caa193c1ca81310312060419387e509ae165c2448f8d051a14e42a48d7705fe36622a4c4730d9a367a244cdbf1b92373c23984891b390606098818914360c5429383950caa0e743d78ba909ae1fdc0c044d78a4e14847fb8fad09ad06063d7818903010a368288884830308ec07c828d119e0f2c11381b503010a367148e231c3a11cc5314131943614b411d8f3702623a2408141b1836211e42378e12826314b411d819502b20c543278655072a23ac2cb85270a4218ac345839d143610e414683270fca25fc38e8ebb036e117429c81311b3a3e3431a8d9e864f0c5432a839d08090a3611d85970f5e1c740db84050fee36741468452862b16b419187e5000e286c193838d072e0c5417b85270a4214b437a8687203206242488a4909ae2c345d8800722d62db455044d78a4214b45f984d689231c0c5f684910a91135e11d87ab09ae3fc2524c0fd000e395c0a18ad28d0f16b419187e5143614b4524463588f206c22d6c6570d0e286c29385210a5a165c00386570c6a16b458b806900de12645be8b0d164f205c6e74b0d9f1a10fc2a78b0d164e2c125becdc91f1a10fc6e592191fc52c5e32b85ad149308ec79b8a489613201405b8e889493040c4bfc23b1d1200c4057871c8c472924584854f158225fc3118a4a961325945218623155d292655d89771492188e2ff8622902f487448085cd102d28360e188e892032b74584854f162d205e2e78ade892319b484580470922205a442c0f901fd0a3679b823b05162bec0ca8157108e0564506812723de1c74442859304de3b2c1468e308cff19fc480822f1135048610e8121120d15e62bc89dc817b078c05e49899312248a5bac2b31d012dce2c081f2903f105440f415582aa264a480c67f120126ee1e683e713752dc626f82c696cf3adc16345178c5a145a5afcb9d0aed169e71f85a683bf03040ef80be96af230c7368684958b11344a748cb919633b205dc7b5003a2b1405d45718ae22dfa449c0c1005a224a5a9c2c919512d460e6814a86d70b241b54b43881e0e2c61b4b2d811a03924bdc98907da24da493c30b13250f4e1f583d3124d247e45e891f12f52cae2738a6c964b01b438e49819d16452a389c71313c915de2bb8971130215d44bc4b2384663fb407648af915e22a42ba88b4964315ec4a54b1f942a293453a4b1391860eec0ed4b1184f23702583d21b24052bce6c48c9504fa3702572c2bd175e2532424c8490a8d2b8e23f896d08c52b4e7118e211a06385c0948d36935b21744d64ac59ef2048255ccb2510712a2645e91ba94132a245044ab787ea3daa559c6e7248d0a4606d8290956309445e945d5849e34d2162c2c51fc105f61ba817c86bf08dc1af44478b621752217c42f088d1a862cf86a08d5308ec3544aad9dee401a172c25105c92aa66d48ed2954747ec8fc4aa19692487c37a8d56953b3dac0f881ab16ed28c651b8a310af2250221fc43f12fd23e675e8fca8b1316246ce4849842a087447c41c59092071c0e28cce933347d4647498987de0fac4cc43d587aa262254ccf7903e12a3e00590ac95130f7c1e983ed153925660a2813300390bbe5e1916c82370bc408d82ee838325640e04a858bca3be2424cd2b1bda070c67943cf90920f3a4cfc9070eed150e2a1822681173f6404543d9924a26141ec899e94cb0c2c8f089848617338c6b2829f1b310c1e185830717d23462183c307060a3492185cd831b260c2c68b4a5d80e6293e036801c917b1b2445e4a4d9b12370c1838d98942b))) (q (q (ReplayFast.packedGroup 6 0xb1a06ac055001d034e00a800722321c048de88e916d6454c85a404d942610d40268065896e284a026c069006a08fc2078015000e00e442d814b0f9e2a3c5c1807d0222045406b80d901aa117475f8b4b009a14040698b6b11d21c041f58061180a2b42026c015006a00e40a58115081e08fc3e780d71706035475f807101ed00e601a84210fca08fc003804d002200e454c404d88423afc21582bf10a601343678133081e14a42968ab70d360192026c85308421f9401a8133003a013475f842b057e01a411f840f002a001c294852d156e126c34d810f07261a34481845b0cc21ff431186011cae17e4023881d01a612ac5b583011f4e17ac1f68ae0821f00543fe8ed281ef14b4032c8c313f501360a3804d01fa108411f80650636217a032c04d057e08fc207850f0086011c0d6806501ed013601a84210fca04cc11f81f7006a10843f281331fea08fc2078e79009a089a07bc01510120e8a06ac16104460e8a069c30b09362a3c7e04069821e00d400382bf08423afc4e6899300d2085c06980d501b203dc5588b4b061610d4325406980d200d40878529084227343f2823f081e00543e787fd015a133c4204069873201a400a8a1b23bd01a601a8321026a0c9415f831313260efc07e8068877f001c367801b1eba02640b44069800e431c034435b93c21ba44f1431b802a147c74583a30de21994295868c821f119400a8ebf0a5a0c6c08790f301fa0afc21086cf1325043e2328035021e04cc80b8069847e01a458a431b802a477c44786f1247d043e2328035047e0054087814b06421f9480b8b14821f14b475f823f081e10cc0878111022604d415f823f081e108407b835b077e0c6c23585a113820d922dec6650ce216f2311c01500e22d5c4fd46019f8220aa2dec149074516b61c9883486db108441a41c5800e446400a80070e020db48e581c51505165e03f800e853709241a487da849f093c73a829b0532305c3b54579914e02944b4456d801a004c03d4549872e01fa28ac4570a95048610b81208a27115c5444511869a09c2280c99918d913e649a8c0285b7005416d44e995aa2a0c8c38a9e89cb1d6456a90e31505135e6d086771b3d12d63f289588937399c76b86da892f125c6698948892f34dc68181c31c450b8e00a800705c50c9e4f388ab035a1a8c19383c489233ca423542e796da2dbc173416996da3d9c5b79074809f013c0b444898c6e1b6c31b854c882b425421f85551f190f765b6870e87b3005447043d5a25e1a342b8801316810f4e29e85c10c7619ca0e6c1cd1189099e13382c6825b055c09643cba12e0af21b2c1db14c90d6e89f8b450db5084610889a2824f049c4e9433989a224ac4b485cd12cd0cae3e1889c864f431462585a911550c6e1ec83d307aa248a173c7e51421094e18581c1112e24e211dc2b91dc103fe08b80fe842326341f5892a834329a45908a76830b061443e896b07b625420c2c3dd144903fe07f91750ae1060e184903a825306844ec9147042101d64bd835c80d310843f2401580d204ec00a807501fa066203ac007002a01a401c87f280df39d47df819680d30c6c07e831b00ea406418d806900de094a061cc7f10760d6a034c007063601d40378069002a04a411d81830a5212d40cb821d02ae05740ad8643030a0cec300833707560ebc06182bf080106160ad815d02ae1a4c0c2825105da0eac1d7830716d62c7a0c2c69305ce29bc3be86c5237a19f459a4183863601d40c181850a460c9c38186c90f6a1242193c183096e0c6c034807501f2190c41380150252001c291869305ce205c6d58dc11b8a13e46db42e78d2636f48de828d96ba36320c1c007063601d40378069002a04a411d81970a5e055c0ae815b051a180419b901b05ce060c24b428d82b607d40ae8693064e29bc14643278d263a7440b86c4863f41fc845866d0e050c6e00a800e85ff19f472840c3875e38ac89b4015818603f4061806f002a01a403a82ff20310c56164822685ff08ec09d86c10e6a1bec21082a7058d030e00a80c3027608ec0ca85bd10c60bae21082c683a30b240e840c39e56005600a818f05fe1f9409f8315086a0bac0c3823b0592030a18ac01505fe063c3f2901705d50bfe5bd801485bf3fdc76a829b0d4a15a210fca91038b13a45454127a41e2732057c10301ae0b1a00ac1c50476049c3f2801500621c740578e5f032a05640ab8ffb000e405c280904515c506d632088ea8343265c8a3898c824f001c7638127072e08ec00a8195051606840e2803112763a2405781b51ce9071600a89be834308ec12789bf0062024438e41279d8e0e5c00a823b032a056479b828b15f63fec093800708fe39c41b24127886e08ec79b824f024e1c72098ca2709ca28ca093c0910205005603a8015020f130480c401580de0624094823b0a5e04c41c680150fca049c2888ff51fe2060480e81072035049e094852f024e06067668338824f40740e2401582620e5c1cd81290a5e13fc1b0831f002a143428881271fe201bc7fa823b00ea01a400381a10aee02bc3c487290dbe124c0c08c3d16ca28345c241819f1a10fc90c818083432ec410f4127824e20444118829034220c210fc06f1fea01a411d87890e5106d61268818802b04c418f83c9000e01d41cb839b025214bc0378069036a105456680151762) (ReplayFast.packedGroup 6 0xb8c3ac87170e8a10cc0bc81230d2616145db8e590c9e3ea417986c309d1128e00a80070e0208c42518220894b286c00a80070346446402a8701046208840a8822d16d6128e1f58f310e2e1d64171ce8715b908861108ad4834703f40038a1b03462dac00a82e3210e36341f5c96f1da50b8e0038a1b03462dac15f801507320e2c87982eb1da6400c17190870d9d0b8e09481551bb5068e0038a1b09c60b8c05b82bf0346048c1f582eb22c90fae17180071436138c05b81a30246210c2c1801521e60afc83f84ab052a0bdc3f1800716da12a4799842f0651068e17b87e30346345c00a8a1b242643cc90a82f7047e103c0138535022229447698d8c83470bdc0d182e3000e286c27182bf05d6459a171c2f7047e103c50d8015000e23a417182bf01fa03e43f190f3120a128c252807107d6345c1758d18894b0bdc3f180f9057e12942108d16894b1bc417b823f081e00540038a510b5a03fc29c44a39da634cc6a082eb0d9e04a2227cb19160508b611883e10e3208b2219ced11e610ef611a872a81330b2477c82b120da1f7c163809906960ef2166d1e1139909b626f861309b6113c40e84570eee085c1078433043a065425284ed04da168c77c85c1202e17dc2f982cd09821a340f684a308422ea2251c22300e210e42c488651f1909b63098777041e10cc10e8195042e136c22b844f0aea15ec23a84731982321480b8c7b095e128c26081ed199a070c136457b8aea184c26d84570866113c3bb820f043a06542e291e1111d15d621988be8a2f2b7c3758aae89db10cc3098777041e08740ca84db08ae171422784ed1da6277a276c4a50866184c3bb820f043a065426d8457103a113c1b0843d139a276c4f188cd09da017444044eda2562ca2252c00f0867184c26d881d17fd04f609e8faa885f36442348d8487ab3b346924357808a01ea188cae10af62592178cb311b9d0aee0f98b8f0db50a3e44684eb14d9097610b820f03d909161e4891703e625020d4c7b50592083c10e808d01c22564371415782c60d5a09ac10512e62a04365894d0595041616882c70c1a0af2072ca73000e2232071c2350f6a01cc036818909da1caa05dc2350f6a32247ec8a5d0515021e50480870175023e11a87b503de07cc145808f0352009452740bb94c227f41e68a58810f0c441ed83e714a5008e11a813b17b21ed4010819703321a4c767821d004600fc04388431d8a198c3568442810f08d409d8bd900421a4c7678197043a008c0cc803f108604d201fc0150f6a009437690b0804706b491986f4804306b40ab81890ed600840118903078e0f0c15982ea804706b4208868900461c3c887825c8047055c0108015046a04ec0c4876b035a10442878025011a148405d4021873a1ed401085a90c7240a437781348043055c11a813b17b20e6c17881f5051e0ebc87e83b3004200541ce82d1002a0e740ab8017020a0e6c479823502762f640c4876b035a104428787b50dde3d842c980e50c1a31ac6f88249181249142ed802319c637046a78d651b8636ec6d280870b62145a010c28f0766055c87e83af0792005411a813b17b20e6c178856d08ca00341ce81f511e606243b581ad08221ed417582bb20fa038c15b8df10dde3d0c1ea86630fda02fc21984a504fe15cc35092450bb60e04010803f0aea1e942578db2807f09146768cdf19d6339467085b10b7600fc31684cb085d15d62ba88a901d616be57b8f5915e115d625780a91b4636c429988ac804333546a68d531aa2352c25784cb00410a3e11a813b035a07bc0f5801517b20e6c178858520a9055e09d8f37073a0e6c11a8411002a055c897828f14fe0c020abc13b046a2f641038157108e0a3a241c9e50aea274a147c39d035a1ed438786ef0906240c34683c70cc61984163828f0b5d120e3da8f010dde1a2424185f68e1f0e7409a46f593960f1a25ec1ad046a0fdc5ef84bd1fa9086610a821919f9150e2a18248822304445a846e58842003a19ac3350e2117d616485f48dbf08fc21641a3802a20d407e810101f200e601c81a28db707044a0430184560c02032c015100201948ca46d7800e2dba30ec4ab14250cce199833086eb2a545018a91147a29e4150c6e507b60a82155c375071226ba150c2870d3a187413c82a10e6e0aaa30ac9bb219d0a462d7861505211aa6003887b01522612288c6d10d920ed428843498d920d242b846a58dd60e1482d46a39d9e2d844be468b843a224c05f80251e6d1a1e41c879b0181151647685448c97086c13f8385003d190690f916b1be22f12177cecd1b0101e6023847d00f10b6e16d82ee8187056c061463b87260b1a03dc07b002a01f231ac4c52165131e71784c7142518ae5fe87c48b6703e449644b989723a2207dc02521d61b8407d85b287d342740f1818d030e1b8a1f1c3e307de0fa44d043e3924a0f8c494462389b61ddc23e8f368a3f08cc07644b5800e165a24bc05d10fd10ce3da800d0026415439543cb8796415417943cb92b607ca0f8c1f1035612d21dfc55f192d0ef62148226864b08f445542238036088a0ddc3f303750c6e59a867d0cf6374a0d1c40f002a00d43e7408b8346022a189c217035a0f2a180c3bd1155088e0f98497128107de306916a826b0054168411582a215448e6410f845e01742aa86eb070e3ed491b40f79d42)) (q (ReplayFast.packedGroup 6 0x3f141638425084e06a40b642a185920a820cdc2f9060a3452094c5d10d49039e0948339014a066c0738578881f08542ad428d86360a32205c96520ce22e21adc18f10690aae57688ad09ce2be2114c63b04dd087e52a843503b9071648384dc837f20d42148814833b227c02f806110d905f619582c682cb3f1c163414f84661974352414b847207aa081ce9501fa18aa03bca1b00ed03fe45b887281cf173445240c58852067400240b7808e11f403d404d86963e6a01cc85d0911001621082bf047e001c07386d701a2286c0028b6d02ca3b3401c804d02060c2c8c48ace809b00144c94039800a034436b8421210e01f4493400594260134843800500720344210842b000e103c32086d7000e130465481f3016e094a026ca1b01a21b5c210823f000e040c5b684111d9a03fa01cca1b01a23afc026814b01f200e41cc80c48297001c822823f02064624816404d9d7e0344210842b000a130402640698982284a002c0d10dae108411f8399071601a4260814b03e6264c185858900fa040c063843500fa1404002800706b600548ef88e90e0246f44e68229043e11dc205814f02fa06fc6cf4069829601a2062c07d0189052e1c5839901a21b5c21082bf047e103c50d80c500fa3c947cd80fe818b034436b8421002a0c2c7f080c481ff001c0e2882b02224782068c4c5142503161b082bf000e03fc1cc838b018a052c4f68a2b02aa28d406886028297265451689ef147228140a7865d0ac1031600a80c511c903fe0a580ff1325052e0038a3281ff00541ec814b074610841b082bf13f627b45158a350bfe0344374861f0bce18843dd865b04b21f445178683161e191c07f414b86c20afc1c989ed1456055450180d117de18840a782aa81ff225c21087e508560afc11f8015000e103c08980351fea052c01c848501fd0aae39c86b7223d031600a800701ce0aac47188df11aa236440687b91d621d0c0624039847e00e2026c04d0dbd12667f0866500e1121605681cb1cee2f42098c131000e0e02227c319213d0a4636b8aac84331ac4688401980320a420d4c2170431036606c81a887d30b241f4441f8dba13e220dc2c911250d2636c834880f300ac03c441180922a921f5c66d0a290b6e16482da87c71f9448a43e195ae17721efc23915390e0e2ef899086f319ac48c4375805a133a1b8c5c30d710cd63f2851c861b10443bd42f3a08e1212178c7b5105d09462d489aa823f094408f42e385921b8a155c8bb002a21e2150c095053108b650389a28443181c2fb41c5990e10848f2880f143d06ee628833483470f8c4e389a907c224da0bdce570a3105e66758d6b053e367a0b2c5df0c31044688b8a3280fb286c0bd802b002a01f40bd80b7002a20042a540b782f619b405b8a1b2116199436c800709c600ac00a80e721e6484c7668b4d159e03f41b691b70222148c5c5411191d246f427184c124320bc205bca1b02f619b484580070cca46f436c80150e02039c05b8389159d02de50d817b0cda422c0038665237a19a433886dd0db21b24271802b002a039c05b823f085a0afc07e80f9210e4854879921300f62b3c45e8e790a1e336c3268cfd1452034c5b581110bc640e43628d87220627cc2e885cd21c1034e1fc81ba816f286c0bd866d211600ac00a80b70a36151c03ec16500f902de84380071436138c0bd86710cd219b484580d3016e00543809119046219948de91530dba015420f87590e2e068c0bc85b3061a1dc20bcc14d0a8220840bc41a38eae1edc3ac87d11436001c474817b0cda422c33291bd0da2196401580150e02191c29086810a8e3f8432f8555224a05941f2849915c23e3435a40b7846e02dc2c2814703da396484389f10ee1034e50d8015000e1c0488c817b0cda422c33291bd0ce21b4432c84e300aa2dac12a80d30b0a38dc0d18861085e2b820d1c00709c602dc00a8701223208c48de91531fc2155489283df05e62b445418ad90eb217f40a787ad0e2e2a7c0bc8123176d034e0038b6b223246f400a870111d2034c2aa8a83029e08b20bdc1a314360a840e28007002a1c0488c8387237a0de45b5836107d60e0c20d88e90442054483f80e700aa0aac2278f2f0eb21c5c0bd812305c601148f38ace85c7286c00a8e9b02c62bac32a89428557068c50d82a1000e005438084a322310a8620781a3143641fc00380150e02039c1508b6b06fa2b3c36c86cb19510a8615f8a1b000e005438082a103460d8483f80e705c646f41558389159e00ac36c920b0edd0b8e1b082bf002a001c3808a5107e61294171837106e9129632a88548543286c00a80070e02068c1b0843306fa0e245b591bd057e294450f8ae107e62b7454f82a1148510ce50d89cc8837068c50d8015000e1c0420d84a5223210cc4e644a5800e286c20d81a3002a1c04251c3831399106e50d80070946106c88c44a3800e286c0d1907f002a1c04073843322d62b3a219c37d07122dac92191bc8837286c00380150e02068c1c1800705c7478c4f041a380aa001c50d80150e0208840d1911905c608c42a88f310e2e1d647438055000e286c00a87010442068c88c82e30462154479887170eb21c543c7815115fe356c86e42e3802a068c41a82e285e7106c56e42e381fa286c00a80070e02068c88c8231044205442718055094a23a411b84a316d6) (ReplayFast.packedGroup 6 0xc1a2c1c01f17c2242a2bec5a123dd15662a989cc808f39640158047077a3de42d98078862f0c5c86d45578646195a028c00f20e204140288c028a73307c83d433d867a22f482445058c2a26cc86744f3842e13ca242c2390909140e82184cb207e1d9a27cd04f0cad13a613885ab176a116a088c111143d139e36b830a899f12dc72b8431a17a15520f8cb07086102ce11b8f730fca02cc0f881f28973286416344b18416314a250c6c7084e0f0a120c23d02b62f2a0bfc01502fe0e7a07ac0150f6a05747518703032e011c37080f483a3074412089bd062901260248b2c88df31d4683846f18f51256210830f1089124e3a78aca891b1ed4249444b8b52247a1a9c7b507fa13a478742d590ee0b5445a42b58ae217fc29a42b3915e38cc43b8f4911690a5624a8b9c851f0a3c5314117856a14d400b8295022d09ce1da8272852b0acc14a401386a6170c13a80130a7106ae00a813b03e62f8c04788390e421fc209ac52d03e6308c5f1883920aa302480b80310356024427c847f037e04d2222c00316810ad615a85e882e305c47dc440982e21022104c171041110f60b8871e87b3221c50f84f514650e262c1827486234474202430187b2221a155c46d000e0c447c68ae1114625945578a1f159602943738f3b018e033c7378ad0854b2b844518965155e287c373879d0402202a043c445083a3b1433280070f6a2f9c2f7905506023b3c2f180c1087a1794333866316c21bbc33a80a10caa00bc2b8808714b60b0411c8e97001e09c41e480fb03c617643118363003e0e0417087f9115e0a94523872f0e8a0aac62e838909ce2a2a1b1c4cf05922692043c6550cc23b3c333853115de021c80b802f0a5a023c1b18d82888b149c180443d8b023cb220ec6ef06021a242a090c886031bbc00387b5098a405c6048761247e20e434981fb0f02118c081847e83fb0c043084171986a05c4603841d091a07f4232847d0aad07f680b81fc82e312342818c35094211143c286fd089610f40fe8b79178e05c41268b2f008a12c425c8465204630fa258c48d03fa149c01884ff0f261932250c505083b11145bc41fd96aa123429681fd09562de4246858b0a4e148461c8b3b186107f60fe8c3508ca40645978479187d0ffe054894083fb11145aa8b7903fa15f461c81c312ca2d5461c81c30b1e162c2c68975103625e44bb844d07fd07f624685270ab22d545bc8c3903e60f241fc84b103fa12dc2508c1c83fb07f435d8ab5083a1d5c3db848d0c8e1af435d86af15ed12c62588ac7183919362c7858b0b1a2bf43c68b048aaf155c597457d8a4e12322acc2551745155e2ac85038a4230c2222c52d091905c62c6817108de2b9c2c7858d0889112e2c7858d08951286044858f0b1612c4250857c891b140c21a8c350a0631045638c1d091a19dc61f448d88ca16342ab87950ec612348388bd68afb162c2588bf48a072b1c3268c4116aa30742818c39098200dc5d145038b1612c459f87750dfe1e9c281857d1862070c2918b788c9f22f47eb464da18e001c3da858f0b16189c80b90610062142c604878118262bf42c087d7093d19063d1857c87132bd44a28a86841b01cc0368f5513e905ce106838902e5083610689108c7704ec62a44d988c213642874485835a0fd40f742078012004459240f1846603c20e9c235002a081c0368073017e12120e7c02503a62da20acc7b5001200440ac81cf13e918ae001845c8c4b00946ea4129846604a2310cdc11b8619e46c442c98592362213cc27919b50b265888d4e84f333ac13c8cd4809b0b2402641bf859206fa2a1c2c90a85038e16480e28c3f0b2431540978592025a0ecc2c903b118661648686812b0b2404a461385921a2a2d9c2c90b65151616485448c0f0b24351449b8592126a01cc2c900710a6e164829a86030b24180432785920c9a0e6c2c9039908ee164823a8c070b244f345ff859224720efc2c903bd0dd61648374839f0b240e745fd859223c21f1c2c907c502fe16480be8be30b2444141178592045a2f3c2c90c49177e16490ca858b0b2416245dd8592257a2edc2c91fc91766164900088bf0b2422f45cd85923c222ddc2c91be116ae1648f9a8b270b245ad4583859224d22bdc2c9189d15e61648ab884270b2410940638592018a001c2c9000515d616488148ac30b24409425f8592097a2adc2c90f31155616487f48aa30b243ed454185921e5a29cc2c90da914d6164869a8a3b0b243484515859217c2289c2c90bb1143e164872883170b240c5422b859208aa208c2c90a1d092616482488763009c37b8a1b1dd1089e1648efa82db273444084f513c1047600a82ca8047008c3f483950cce005476282d0804704740118227076205b420143b1847a1bc40ad8ef1072a1b4c2898bd882db0b2411e86f1128a0e542ca83b505723ccc42b816c844f0b24011823d0de2056c4a28ef1072a0ec47c18227076a1042011c6670a2a008c0334515823a0ff2289c2c91fce1a5a27cc2c9046a1a4424244ed81ba2562274c6d11d59138e2718007188d0e1e1c3919e89bb0b2411a8bd4899f1df44a38f92895319947dd40fb859203ea252c2c90c8102de01580b689470ba401083a0891313142d54485846a1b0219cc4690996228450e80a512c10c16289864282070b2408142f99d9a34620d4c2c90562)))) (q (q (q (ReplayFast.packedGroup 6 0x1c00e8e57177d07764d1821121fe0be20e2c1c5119a01744e641c580b6017c48441bb886a04c20dbc1a50f9619ca0ccc4db038a044c3224185839a0eac3bb864322ba2b5a099c0e711b600ac0998bbf00f504ce07380f502323b346cc411980fa295203cc31f00f103d60738107202e04640f980f5000e236c0158ecd0c4e02dc91282bb1b360dbc5688965114602945f5411981ce001c3b690871b3e421c00380e7130604642968c510fca40642f78be70a4603d430d81331c4e38846ec83690c5a16dc223413381ce11cc56f40e78056286c21a847d01ce34bc02081330a4e14b42908199030a05647088e190a6606dc0438b0a836f07cc0e08d0112e22504054887482b3148421a852d0fca04c410d8655010e0954563904120e205620c2c02b143610d423e8d2f008204cc293852d0a4206640738675030a06dc84383bb065e192c6c141998fca127c2a38b8b0a8a420410a821d17c61794060809e830b3b3421a81330a5a149c23e8a1b1a5e010408181f320e206141c086da830b148429687e5158e41040accb9d0bb104ce23e8a1b1a5e0104073843501ea04cc10d908709ad04ce21a80f508fa34bc23286930066107437787611d9a3b8c563907119ba365c25785ea81eb421c6cc40e788fa10d450d8e1b03ba286c21a847d1c36421c02081310bee179400d80c1010e040c540864b01a901065638be080670e542d6402985f2360c17d8d70804b08f421686cb0d920cbc3f487e5004a00cc01480e71d4a03d2014c0410fca08f4012802901ce00cc0088411039627d2073c0410e420092020c23d085a1f9401280330d960cbc00a918d1d4a1e0452a8dbd002a0cbc11e842d0d9600943f28033231a1e0452a81991d4a3abc3f4814114de14b4526403380161892012c0330082009411e87e91d1a12c40cb86370a1e45240144041806608f421686c90fd204ec29180290e062d3a019c23d008200cc7778015033212c45b44041808200d4015819880830cbc11e842d0d961b243f487e501ce004407a918d0052006c020815907bd009631d802481eb0054008918d008a03d490e922514aa0b22073c23d065e00543f280e700de127452a812d96de0c2a073c32f0be500a63f4832f001e0354012823d085a1b2400a80f50dc23ef409692211e5200a4013921702da039a096cecd2209039e47f84d11c8900960128185065e1fa400a800f1c4a1b840738fbd1a0500960c2823d085a1b243f480f5243a04b4537800f030a08f421686c9004a082c01381bb026607fa105c23d002a12c4095830700522da2096c23d002a04b40a08199096209045b48029023231246089003056208bc17a4185865e082c0c2822d05cd08be11e842d0d8e0f14116c141096106ee3f481bb0417298c57083ef12c906ee6288ade81eb057407a854a804b1fa40128adf0a5a3142012c23d085a1b2479f87e9002a066425886e116d2128401280290c7a08b408c8ee31dfe06ea012c1990fca315401289f483ff005418e91970ada06620e6c8031d1906ce0d98c0e836f37a433e8e1e80ef01dc03d418d8eee09841f0415b83e631e44b84097812e3efa099cea106ae3cd2097c15b214d04ae11e82411d1a272a08ec06d00e62d1a07bc645133d037e0a0813b16f600540c3818d023a0b8c314862704aa1ed40c780db01ee14b401a8e990a4612dc09785ef205217f409580df026e063c2968015058e3a8410c8957058e1cfc0998364826f1ed440185668267117459c8b8f00221802095c2c1182e1b34248806a81ef14b406d811d027604fc5bd8015030e063417186290c4e09543da818f1d32148c25b85ef205204ac6ce8f8d036e15a47fb8b9d0f260b7c13580f703fd04ae0c79229030a0b047508f3901be08647c685890ea227da08ec18d031e005406d8ebf169212940958133023a29541688ea11cda076c531411d823a17e400a84df1f8e3c7c25f82d11d420cac7388ed711f62732099cb6d169217e400a87b5202e148c72b8035027604bc2f98b6f052a25b4632830b146226c2095c18d002a2dec2108137025627a40e640db886a036a091c4211e1d037e0c3818d0541036e50d8523158e048c2f690410f6a42f42fc90710aaa04cc08282c701be036c75b8fbf0b7904ce50d85f920821ed485e85550a462b1c09185ed08fa2e74296904f20e20a2475f80350582108409985770afa079e2c4899282671ed40a38133092e25b40b8c365070220ac00f412394361ed456390410a462e742fc90bd0bee14b4827907105123afc01a812306c211fc5f0884900aa063c0df835b06da079c314819f04160b041f4885b0706235c20d839302e216240988dbe82e30acc3fc86f903b608bc444840d019a48040b8441b88362c4c3fc441b8b121d444fd43e9834a2d0a144ca1b006a1ed41f48489098a302428586350a46413c2fc90410bee0a2420d813b11f2112420e849d006a06fc1d190e9205a0d3c4c043ff9b3e357c6ca8d970a06323a053c0a707fd14d680c800e892f1b2436886d91f9614d206ac0d5092e32b20eec5b303b9125e8438d8c833b227c0ce8497118d193611a813b1ff518560ae8f628bd321440f9456181fa15822ecc1f30aee16222d9ce5722c2136a0b2c16509c513ee271843b09f62f82241c48313b9163e11c81048b1b182c912458b87ce15920fec2f703fa) (ReplayFast.packedGroup 6 0x3d676691e0806f2b5c136818c802703d409a8693006e03d42fc80070c4e1ed409a90410a5a41c4563874d010e19d4091801312de149c290815904aa2e7411186230bb224ca09ac0f50bf218a409a86890af504d676685f901ea021c0918013000e00dc3da86290c4e30643b090bd205227fc2f28295004211fc738813507322d9c08241358bca0c341288611111627e452b8a6b0a020f6c0748cdc81eb004c2fc80071d9a057c0b981d50082007c10d8b3d063600dc00985f9000e057c0b9847f0082007c09180f503aa3b34293813505c225c428581c704f107562fc8007006e057c0b98123002611fc01580f5008a010403b8381065e09fc1f38af682e72ffc007415f8bf218a40af81730353168473890bd047505ce01b815f0bf2001c5ff8ecd0246004c3da86290c4e2b1c83885f7209e410414a85e1035205cc06080310e7a20e47bc8781011a118c2c785428353263c1c089df158a188c49941739056274a0afcecd0246004c2fc8007006e11fc07a810300820e0410d90710bee0a5400d81790cee057c6b6829f1195057e2938521174e1762091c1231d9a17e4009800720be06a400780b717c2160c0af821b14d20dfc76d8ae882bf17e400380370026417c0d4800f016e2f841c0858300563b343da815b0c4e41c40b9815f129a0b1c1fc850b0f6609e20b9c5f9000e189c31487b5006e048c0d4800f016e41c40ad90bd0aaa417c0b9814109623a3408281d507f208f43a4858712c6084c2c941d58bee145429085a317da19ca0b9c5f9000e1ed401b8ecd024606a400780b720e2004c82f858302b611940b98328835300dc09185f90f6a004c0ad8007217a155482f86290c4e0d8421082eb09be0e0410d827f03520154015883502060d6c0c48191037e0c3c0ea8a8519fe0c520eac6eb020a2b9406382170a3607b44b88fef115106fe1d0866b0cde3a1420985d51e1d06a682f82eb09be108485e847f04be06a41d0866b1d0a3dd42ea82d6835341c419082eb084204144e78f370929048e76685f9006e42f42aa86270cc2198c33285d5024625bc21082eb036e12e44e7847e824717e40038037217a155433386630cc2175409180871d9a1ed4009815b20be11940078693016e149c2c181f905c21fe42bb87f306520df4487412388420a6c0918c2907fa128c202415ba17a155482f815b08fe17b429e85be82b706a42e1802b008a3b8c799807718060d5416087690f12448a04dc1c103e60c2c4a0401393a600dc10185f90c52001c2fb854103d60a54820904f20e22b1c76687b50c4e094c10584370a360a8c2c3801308420bac0ea81e102b606fc20f80b717da253457281b70946104c2a840138a82178404d8181135a3f2c209801301760bd477291e0854717848278581233209cc04d818108261ffa105c5f9000e00dc76681eb0c5217dc2a082530bc20a548388ac70f6a082c7968971038209ce21090cc8417001c76686290bee150412985e1052a10dc10542539072040c60191e08417001c6df857703e61084175820b09e6014423f42038bf218a401b85f70a8207ac14a904f20e23b3434485270aae14841b889d323c236fc0998103241a09120f5cecd0bf2001c01b87b50c5210dc83885f7208217842a0820303d6149c00789d30592011413a8f3306aa01dc12084b10ed2448c4b8850b0381080e29681eb942a1a4c57a419d83e6094a0adc5730792131c0ce858702b6078447e867e833b1604866415b8b5e2ad204dc30b112e27e201bc53520e2026c21d8009006e3a2480c85f90c52001c0ce82c1159610a485e82730406311c04d8e891d3217e40ad885d03d62dcc253856684070c2c8f0898e82b7026c85e9071006e3a2474c90190bf2189c0ad851b158e080c2c3415b82b611d4111419da0e2026c21d8009006e3a2474c90190bf242f41638629000e1554601810506f6085c42e845f078a0f3c8f2846b1391026e838843b001217e485e8555180617e43da90191d324104210905f006e001c04d82eb020a067426f821723121a8427d8c9485370d24091409b9e6e041202dc61b01ca29a4054883f0c4e016c52f823314ee413c55983e70dce1d5c7e7872d14e20a8c142829b056628ec79e8287158e13c452b856714c64044107821d01c21fec174843701350ace30d80e514d202a402d8a5f14ee0f9c3738a19053729b45958c5880b70a6c1608a772082413c2ea805a8537417c16082eb04aa269430d80e514d202a400390410536295c1fa850b04f23ccc4868b2b15e50a6e820905f05820f2451d861b01ca29a4054883f050e1a7c53890f70d41016e12a86290c36039453480a9147617dc02d838314ae0a1c1ed8d5e80b7269430d80e5000e0cbc54088ef1296142c02d83f1026631ca14ac52901b50a2617e8cd884d701fc01282c68137241c00e809b0eed0986377868e845f0054002883483771b342028132806713dc03e4021800e2ffc0d2822f0f6a1bbc21a90bd0bce010481481bb0bca008414d81230266184452b83db14ed00863778033061a30a42108021080908be00385a30c1221c44c18bff1f0d07ee0fd8aa6845b0bdc15a91288137026c18a42118cce1a9a105c2c7106a0624081806d03220ef43c4881f1bf907fe0de8be1188d0316306860b2269001600290170189001600284210056005490a90f30fca)) (q (ReplayFast.packedGroup 6 0x12ac2418091015903264408f571325024604788cd13861b9c04880a31385023e0a3808e8167187425584b9003d02b64f284530c3a22044e186e70466264c0548f1281470f9c4c9409193c608c43ac87570f221edc0488ff7211a1abc323883d134a024e0a3852e812313fc286853713b501263898675166e05742b987f101220054440855300aa03bc385875b0cea2cdc0ae82350276065c1b084ab08ca06ac42583c908420ee40244091802a22040548992809f3b943e2802b008a0072024c015113604ec11a81ed100a089410b805513860d8407180ef155e1c242e887d4807b46441d2402d8276051c01e802d074e021c168402d807a078c0f281470fca072c09d802d1ff202cc05685791cee0e7a01ec1e303ae07947b981470fca072c09d802d0ac214b401e8ea5011a3c144838ff506ea012423f804f23c226940ed8dbd0b4e223a027c359051e29544ef827b0de6013c1a4868c809f0e8c8c88e3f086a0eea01ec52d03ae072c09d8561028e078c3f2802d062a00f41d181671cee0d2c1a78163068e0d7c05880931d4a013c048827b1cb6230a048c24b1132277c2b3801e809f47840ed89a4807b075c0e583150a5a04ec2b081e303ca3dcc38d86f1247e013c01e408f8f6a08d40648437077a3a9401fc0a30f6a08d40648091086e0ef404784230dda00fc10e8f7917b6174c1638a450bed028e04887b5086e08d406483bd019a028c4fa40cd846a174c28e82750126057419b8b590a5d024611a85d31f0200543da8437046a03241de871d01223de479b8bdb020903263da8206817311f428d8bec814701cc036813b002a1ed41de82750e79017e1c6839b072e00540b5805f13260a8c50b8887146a053c501405f872e0054064889b019204ec11a80a31faa028400a8465039e0fdc0d6839b072e1ed4560805f185613c427a8ab5157e04e437680b917c2137c2b3804b05ca3e5202fc9c300be17441b080ef0e121c94140825901e9032609d823501463f54050816b071a0e6c1b08015019203344f1805f01e2031c59186e7163503c600a836107360e340b580a3027608d406480cd13c6017c23281cf1faa1ed42a686ed15ea13c466140cd846604ec11a8fd501420fdc0d690590eba1c3406689af00be04a4076865b018e143c54640cd846641643ae870d0eb21f443a286eb109e2164323818105a60d04102851f08ee03c2064c8b3110222442e888590fb21d7c61d88b4814705ac1c68361002a067c0d386eb014603243ac87d1110222442e88858819310641e688948147069c0cf816b08ca0e341cb8361002a08cc82c87551d62015c0518a79135e3054094832b0d7e28f40668f1681471974094817d1671015e11990590eb21f443a287910dd6015c100865d10b204a42e489b9105a054c051805508e23d0432689da8147197411990590eba1c343ac8745055a141c07782050192028c1328342840308cc82c87590e4a26bc2e8805f0505069e1c68397002a08040d380151136017c4e1420188ca05f461541a7872e270c1b0819f02d6174414187270ea611ea0cfc38d07360e5c00a8ac113c6067c02f88b2833f0d840cf89e311662a4c55584eb04660f34580841706561d545258b331d62096c14382a8833f278c1b081a7116505ae1c6839b072e0d840b5829b057604ec11a8055002a11940e7819f13c622cc56081a7955608cc1e684170eba1c34779850716020cac525419f827608d402a801508ca073c15987d30402270c54d8a7d0ba21d1c5618285033e069c55e85810c290a1634e83db0cba005444d82830e4e1c8c386874b081203bc1d68f530bf602840548285147e2ad415e8217221d054e16c81530681080609d823500aa005423281cf05661f4c3758015046a04ec23281cf00aa0ad428289e5110242344dc83b9189a3e8c3aa8201019a275c3a583ad133a0a141bd42b588ca073c02a85d1056a135416f83b8856b08cc16f90588567005459b82b305ae174415a82df8faa1d6216bc01516162b045498aab04660f3420b87590eba1d543a2870d0e963fa40798b1b04b2031c100869d0fc2041215dc465027608d400a87b51ff6065459b87ef09260acc02f80a901de1c2c3ad82b5158230ec58d42b58a9e2aec1199058853711941cd813b046a00543da829b1ff606543f7849309e20ace459854f11590a6e1cb8465027608d400a81cf05660b1c2328119002a1b842b682b500562ddc14d42b588ca260a159c38d072e05f20b5c465027608d400a8b4f0c9a1f4c0e7816b02fa2e3a0b5c465169e193402a816b060228dc50b8a0f189a1cc41e8869d0402033c0668755145627b43a587e106f50a8e4c985d11469073e62f81cf1fa90a7e50a89e2853718344a642898c161232026c215009902662f28098827304e425e4203802a080a118c231070d09d607e861e84bf00142a44253800a441a062c0070189069676681a4811708e4045424d8456219a0bdc00702f509162b98244841743dc2b5413d8f6a04f2101c20f0c2507e62378c7683ef0bf41848d1483d70f5417782fb060507862b6802b130607dc4a641d585aa3e3427a9192838f09342d282750b5218e485c418d8f5227320afc7b514aa183c56b836716da167a0acccdb051233b208ec7b5023a01cc5ba83c6826b15d400740cb882201da02bc057019648da091c4490795) (ReplayFast.packedGroup 6 0x2760b48400801b06340038126800702c4145800d002a000c05880811e6e02742718ac70acd02760608ecd01d602740798013014f029c43b80ab0f3d03ce0fc8733058e2864929409da082030476687b5158e41c485e86a11bfa264c033c5870bb1008e7a784e2801b00540408003013a0034075846d09563b340338023073610148f280991ce212dc1ff40eb85560a92033c0b11e6e189c314800d0102000c04e85ef1d9a00543da806706d603cc4ef88a3169e03ac2bf84b70add03ae2368f8d23de3bb425d87330ace03ac3198cc71eb22b82033c0b11e6e0204001846d1d9a0054033810514464792033c6990da2020428b86270c520b1c001846d01620d8400a809901ea09cc0338f8d113a30ac7ce83b90eae1edc3598ae081eb11b47668d9901ea176c5e0861114c503d628b869901320b1c7668361002a0e3444e8c2b1f3a0ee43ab87b70216191c07a410b8d5e2b8207ad0170982135c11140f38132189c31482c70bde3b3411383b51e1a37f413385df0fd902760068ac701623cdc2f78ecd000602043148627013a038c2da814308d5038e0a191e4813b13045638ecd002a1ed4763840107363c6c04e85b5020a277c8f783b706d62c3204ec7b50c0a33245868cbe801b17bc00180b1010200543da8539139a18a43138f37158e159c1ac800d0b6a041402f8401076e0dac289405f9966387c23c809c801b1ed4235860519923b1c1cd8b368007020411a800301c603cc058904102ca017c76682c70c52189c07a82cd23c2114c4d2843b08d6003403a822c81eb0adc57d838880bf41047668235071a017c1c48165059903ce058828a81c702c414582350f6a038c3f7831481c702c479b40038162020400185ef058e189c0798f37046a143c071862a81e70c4c56385b481c7159c18a84bb097e3962001c081058e4104001912d0fe1000e11a84df0bc6398400184d88187405c2c281ed1e4e459205ec50108ee05e2040c081016314a406f408181e60e5c0618e7b012a0b0421086f3073a08f404081951e6e3fec02686270161020611e839d07220e5c2108095018639ec07180bd01020b0437980150dc22da491086cf042e189c17881fd14dd038e4fd86110d0a07d45a78bed016e3fea05ec0c3012a10ea058c1fd01c502061cb80c31cf60254160842107220e7411e80150102212c060883904063fec13783270c22038a040c397018639ec04a842107220e7411e8015016202f45e18741188602047fd8289036a1844537828f1b7902c600a80b11811030e01580c281e70e741cb86f30c4e176a061c0310185038e4d28a6f13bd030e766813f087208f47fd82c107220024137800d0016025421086f3072e0e7400a86271f8213e456390410ae20d9423081fe812b10d407183971d9a0b0421086f307220e7411e8095031e06240e98627052210c4368830d018604cc21a84f92082413c30886730342232405c8588812b10d407183971d9a10843798391073a08f4313824d1f0211fc04a844d217a413c2f84095886e1ed4077809501b61c7204ac435002a03cc0c3852d012a05c2079c43501e341043b240ef88fe10d4294857b0b821d92071c4210de600542858c090c4e10d409d81d304ea1e0423f88370af503360158986818f087c55488dc80eb0c8c13184f880bb085c1078e8d0ae9005e2f282c107261f7c214842100ea1bbc00382a1052e0a6410a8d2d002e156c5478c19232e0f0c369833d132601740ee40a585820a5a02ec9a51262220446680a5024a017463982db05f101d61ae80751311028e4f080390f6a031c1fa8255000e2b1c372807f0146013c23e84350f9a160c1b140c780720e4c614403993c208e438d8a810582021c0638039093614ac37786271eba179448182192099031e3da89e104722a04043862704aa03344f08007018d033612a86ef086a0a54820885d0bce07f44d240c9847212140168ed6818f01fc4c98881038a1402061c0c30aa103162d485e3129d030e17680c50c0502f613a8fbc816704242af87830c8101be0078073001e2a5c03686070f6a2d844a682bd002e083c03740ad8186400a051c02700ee076442d409192423eac0ec862e810b05b42c6835880b3001c0688e5709823c941ee4057a1e23622024c30303ee07aa017c713009208e430e84ab0ae6120c88581af00ae0d84017813b028a04d2017c84d134a08e4255848503da26e4017899302460214160899d201e0a1c02c89f2810b0d8422c8f9280af06bc42689a5221608e42558057090a07bc0f6802f0246108418180598bf2021c27c4057827608e40d781450aea213425580570dca2eca02bc13b005a02f4533404993ca18743da8713095615cc2418881138606bc16880ad028e02cc024809100ae028c466808513861b9c11987a10eb21d743c8874500b102160a681510952276a02cc7790e1a233432a86ef1386101c119882d09721d842978c1913ae3d0c4ff86a109fe276c0678659135e120429d820901e6134c7d08fe91e763dbc2dc8441010a042c02c826481231954377836100ae31140f84057810e407a024c713015a051c024873b154608d42e9404993ca02444e689e301661c4c05681470956120c0d789c30c3a22042b980c9018e033411a804915f6317c02b8992819b27344f189c3021e2332064c0c9138502464f285730e26))) (q (q (ReplayFast.packedGroup 6 0x137c12488370fe2014410b820f1eea11141d24061801a001402c8013003200e476687b50182018482f815b09be04c400f8733015602a443b40618032003423f8059007218a43068ecd000a2b1c827904120e217dc26f89cf0a8204c400f86650a7a0dc44154059886a003201dc5f50fd9006601c8023001a00ec3068ecd106a01cc0c784c1000a06240ef8021017201b43da86290af61b44601904f208200640db81bf017606ea01dc00d08fa3f1c0118435007604c2025c4af096636d201dc0050f6a20d40c7806d032201cc0c480bf0e563b348209071158e06ec85e8e6b0bb21004187811c80730164011c0050582395c26f821e801b008c25b80691d9a0284001803b121a2dc4006899300720e4c7f089de8073003401d84df05d601a43148b710142000c31380231d9a00e44fd8399009500e676680a10076137c175890d000a00344c991e5004601a42f78869100e000c43584c9095600e40aa8ca308e6277a01cca2513d628041eb825b048e3282006c03b09be0bac034862916e2008c2f78869121a028400186270c363b34030804b010e0e6441580390019012e1d1856701ba2f8402587b502920f8c13687ec80c3159c06e8be109be0de41c987ed08ae3b4c36780d904d900ee03480a10006189c31480230bde12ac76680050f6a2e3c0308ae1015e16d404c80b1017a0b1c615867f07ce00ec134823b0ca2167c34c85150c7e3d6c2b980931f1900ee5708c2b07ce19fc3da83a5248a3c3434c803a817b00147668023095601a431486270142000c0308ae1015e026405885b5171e108421482c107160e6402685ab0a2209bc13891d1001216941578c43003502c62da8b8f051e0fb41ff842105d60ff461485ff04d20d4a057c00500d2018457083590142189c3148ecd015e3e74058828f0bb6192446840b1800a02bc011806900c22b841ac8b8f0142000c31386290bde3b34058842123ca0fc43da89df1da6102c2c28147117a21342ef82ae81630d6461583a507ce47941878fd313bd02be002802300d201845708b8f0142000c31485ef0f6a49142aa869901620e64615867f015d02c6002806900c22b841ac8b8f0142000c76687b5051e0fb48f2842105d60ff46148a41016101860028359171e01a40508003004617bc76687b516c6018414783ed12ae494c8f2842105d60ff461483a71e1a0edc058c3b31d923af2030c005004601a45b18359171e028400186290bde1ed403085d11f3a49141cc8555185619fc34c80af87ce00ee01d81c880c30014011806916c60d645c780a10006189c31485ef1d9a018421080b10132327423a89de80c30d643da8361185619fc20386e707ce30ec3ac87550e2e02bc275886f00c20454660893f197222b42668259061e0dac5878ca70d32224419f843c815f1ed41b0891300c2045449f8cb915f20964191836b12061252050c069000a01fc0408b71014201a4002807f01020d84766835918562e3c5b18c3b0eb21c9402a8283016e3e9a050c00500d201fc0408b71171e30ac57083e7000a01a403f808116e20d8401182c70c4e17bc05080a58102063c0c8839b018606ea050cc2b1f3a0ee43ae870d171e0154451823315a2033c07687bf014225948878983062501a60028a551e2212dc0114059800a0b42011d0191d32405c2718005037a2b1c26f8567042e008c175814b001900f60af81d4801b0014766800d007a405c5638059037a138c83885f701021bcc4868541105612644ef4059958e0014766800d202e130402c8b8f1282243447b4059958e0014766800d202e016452a8b6f121a20aa02cc4c1158e0014766800d007a405c2f78059017a21a405280bd08520b0404c82971f820a843998f1b0022331c16a8957192603a422e853f077d01662f7803d0102130456380051d9a003480b805900d2029604c91ee80d33e3478d80a480b312ac41585010b1216d416080ff1f1a0ffc79c887c801b405c0b6800d06b217bc25b886900b100f6002803d001a0d6425b8b70807b001403480af096e3b34071890d0b6a2e3c52a85ef00063b3480b87b50c520264814803d003502be00281bd09c62b1c011856680d32b1c29685271d9a00143da80690956156462b81ff0a42137c2be826d16bd01a67669017000a01a42f280af02da21a41ac40af800a405c76680690132038a034c05916e22e3c615882b017a30842da83fe80b3273405e8992800b01a450d8005002a034400386d7103201641d2834d015e494c267881c815f001c36b8a1b000a034440c82c7002a01641d2826901ae02bc76680eb232225546cd40eb868a1f9436b8ebd0781016602c80d7000e1b5c50d800501a2206412c80af1d9a005441a8361071e39c40758b6d06a203cc4aa846d078a42fc79240f39e32366c0d882c309ca105a075c00701a2240c90f85ba80b3005406b800714361b5c00280d1103202bc3f28ecd106a17e43668e5700b216d44a940d79436001416380d7002a20d42b18a1281a3286c00282c701ae005441a800701a2158c2fc40d19d9a02bc50d8005058e0ae400a883501a2479453d800723c2446447483e50221034650d800514f617ec0578ecd002a20d436b800706c210cc78c85f90162278408887c1131502c626280bd061502be06888531436001400a88350dae001c79280af1032083c11b817f061e) (ReplayFast.packedGroup 6 0x1ec2588015056e0ac415386fb0a4e01bc017809b1f4a2b1c290809f07563b0a017c0150a16023c32b401d80560b24022807700f612c400a82b705620a9c37d877d0d26285453a833b158e007404f850b1c5e023a00ec20d003a17742128310805b00b4004802b005e00e676682eb059100be8018045005e01da016c009000600ac76682c9008a00b403b832f058d00be12082c6805b00ac801804500ee005412082ce804304844ae401b830a07347c2829d05260c1200cc33b066e0fcc80d40178d26285402b8a74802317945f38b6e801b0c5c74688aa8017004400580768013000c007400581c213b412e4003800a00340018ecd002e00241688421013217e414a84c1098a026a004c00500060b442158017001201fc0228391243e1732004c0050f6a005c04c800305a210a480b8e571d9a0034210830b08562d4c2fc84c1180600246de849901be23f200bc0031a5e000c002801700320b442108ecd001a01fc12f8253031e225c4d38dc08033000c2fc8003000a0b4400b843504be129200bc017000617e200bcecd001a47844c98003000a003416884211d9a13140964003801a00147668003002e008400c91e1086a01fa00cc0210c4e18a401c805500322b1c23f816f0b8a00ea00cc00d1d9a00e402a8dbd005e026401085ef0c4e000c31487b500320c2c21082eb096e16d400d9029136e0e9200dc5150ca2449a00cc00d1d9a36f401085ef0036006431380030c521ed404384bf1da616d41b58e3f0c9e112c01683a5082a03243554039801a000c76680050f6a013c64a402f804217bc00d801900063b3400684350c521ed46de80711fc205d458e8087183214342e292510a4a3964518402d85d60adc2108003000a021c0e8834b0749008600b800d0c4e000c3148ecd0042478404c802d005e36f402882c70a2210a42aa804d0a9600e2028c00d1d9a005c010862923c200b4028823b20661732028c00d1d9a005c0108dbd005e18a48f0802d0132189c00186d10072410413b403980e23b4c043890300ea0c2a017c00d0c52008400b8ecd23c200b473885b5069a133a016c1a908fd008600d800d0032000c766800500fe0db441a87c50266040c1608fc1241a036c122401b80323b340068dbe802f0064766800d005a005c00d86290f6a064a00dc00d0032000c7668021086a00b200bc00d00063b340178021000a000c017807f001a189c3148ecd0f6a021c00b803913fe30a41cf82c1003500e62968017810e0014001802f00fe003400c86270c523b343da80390b7617844c98443002e10841758a41224e0ff41d98ec8802f07cc18580170346017c0ee403993fe30a41cf819d03e6005a00dc61b058e0e4c00d8219002e216c1148364805f10d40068ecd003200b6009802f1b7d006631385290031006e1cc80a2803300340028003003601fc766802d23c2006431484c10af619944478dbc805b006c314802d0a823c0a016c34d03d1006e7668019010e000c0068629000a1ed456384c11e06413c2bd90710bc222c4344851b086e006c027816e8037006c016830f185100b6185811b132606948f0401ba2522b94175830b030227ea00cc00d000618a47668005003200b42608f030af641c4209834d0ce20d3c28d843703be2b94175801a805b0064001800d1d9a146c74580239da636f200cc0190bc23c0a00cc00d00060e94160862908b63b3400c91e1049210841d185df0852008c46085c10be20f4c3f68dbd000600143da91df158e113422a84370c321b042284023a3c211fc010d1df1b79006600684210582000c76680050f6a01fc23e87c51dca00ac1488c09003a146c18580430a8e006200dc30b003343b46de4003800610d400c8081000618a400d8021046a06ac5638b7101dd008600d8003000a00640068ecd01821ed414a8ac7208241c418589410382161c14586a08037000c002801300320034040905f16e2006c0609071219a029c2c385771a15006e11a813b01e100663138081058e000c31480050f6a01cc036818f0312064421a80bf003242f42aa8c0300361cac26e8f7920e2146c60b85f715ca414c25182508037000c0368435003242f403980810f6a41c45104019800618a421a8005032201cc0c480bf0102063c03686270f6a04cc360904120e225545a38334800718a400c85ef00061ed4313801b016e181200dc00d0c4e020416380190bde000c0c8818f000a15b437087b5202e041c4c188db03c23dec01580a51df22ddc208824f00d606e474082f70426050c6304019a032000a006c00d086e0164006801b00460084110904f0a4e006401685290026186c76682c708520bac314808b0d8221740fe8f7d16560392016c00520c21cf401881df011a09d42b3847f217a20dc2aa402380b2006c00c8005001a1ed401188391f861cf4018802d1ef2023413a847f0b42041421482eb03dd008e006801b00320a5417581f28043006400282ca8037003421a801905d60014006850b00323b341658627004611f414880410262006c163809508fa1ed401580410262142c14a80210776127c0334023800a3b342858013004600e439984af158e324a01cc00500320b2c00f8e73217a0014009802f003e142c7668ac70ace085c3a4858703cd008e0068ac90033016401c80190046003423f80610c521834002905f217a)) (q (ReplayFast.packedGroup 6 0x1ed4162859706b21fcc2618278806b001c1b98358805b0024002802d08ce11cc7668daa805b00240028003000e33244c18ecd00562cf404240298012138c011c0050c4e13843da8003039a000c25a4009800a00245f084b7000a00243da80c50bed00263da80031d9a008c004808717ce17bc2f180130a4e1f9c671402180ba3b941928104803717bc010400980463b340048005000e000c00d8435209e41c427c802b0a5a149c01490bd1f4a039c04d90a30a16415417a803f18c638fc2b28dbd23a60f9c876401b80362b84001800900363b3401186290c4e176c01a8055000e228c50f8aaf005a2b4201ac0070582165c1358319015a0b244e6402380061a4c50a8022805b08cc7fe8f150fd5008e00e89e2803700d400180070f6a00142328009203217bc5f3802d1d9a006c08388db0056189c31489830456008c3f68e05096a2d642978fa5026600940a140358006001c2328009020e405c3f9859680471ed434a90ab11a5001600180b7001d00067668e5722d634bc5b68a55244617e421c8b490f6a25b40b084c1000a00f41ec8b6f202e00042c4852d1f4a0042002cd2f202e395c3da85f922d6130410f80050eed000672b8b490bf2130400080230872087c08f852e80471ed401a811312da087a000c5f9086a008c00d800100063a6425b803712360a3c09b80cd001d00de00d80230282000c2cb40238036000c0038a1b1d3200b425b8853103a0464007401b800600c419b80010036008c563800908fa2f8400b843500b604c2011c01b004612dc003800300620cdc0008017051e159c74685968047001c0018031066e0004009801714c613c4446401b9cae000c018833700023d9c5a48d2f004614645b5801a804734bc0018031066e008a018c0111a5e00a631486270022286c3da8001000610d4009800f016e149c02085210052021c4b78be71d9e16545d3848f0ff20b84354801f1a1500a600884350006003c05b8521143600ac02e86270c5214543da8ac720e241042fb86570a820cc401482c102b60412014c003001e286c3da82c71e660fe40608849016a19ca008cac7002218a43138515000e1ed42939017000600842f787ed17ce09b4290800f00f2260c70285c70da215a425a87f300522c34170921c805336f46638e351c5a11a47c68ce7067238f2010c0030a69004629080110a4e00a45e282d100060ccc3da8e57169217e421c802109562db45b790170002109c2128b530062018c42486730ba6031a018c4b10b2d00a600886550047000448d801b803a2692008c0150a4e405c00080030a42004419986550ca6395c90f8f670bf205ec2b4802900360b7472c804713e204640114029802a000c007823f21e6019490a80d280372db400a9017013a085479281192116151c01140118a4e1b5c80b8e5700221f945a4809b0a322daa008ce570a4e405c001921f178a3d9c5a480590a32003c15f84270f9a2dac24780391349000600180010022395c00d8f931ece2d2428c807d001d006e3da80030022012417b80011a5e148472b8bc5169200dc52a8f92802314b40088a1b005a10d403440118006397417b8523006a000480b8e99005a12dc004811900622efc26f87b50122006c0cc40018f6a0bdc00186290002019c04385210a4e14b45f380111d9e3e4c2f785e3174e22c4009804b03e600a42bb819b0b21012e0098629000e000c78782c1084a05cc2748583005f012c13c4001800e186c001804900ae14a4291806917f212ac25b84c502b200bc00082fd1ba6371c6dc8631021a157c044804d0a121e0c3c387b10ee6122c24385990b36132c6d68061193e11f403c406184fa175a026cdb90956132424387750dfe418a017c0031cba012429482f70a46001c02b8069096e082c13085ef17f2189c035877710d2085c10e804d0f6a100c017907508ca04dc1f5806080d701ac0018e5d009214a417b8523000e015c03484b704162fe403684050e7e00bc05b8c87167101b6003800300ae0134034406b80063974024852905ee148c003805700d212dc10582610bde2fe43da806b027610d42a28060809b000c0248435009901ae217802e80d3000c024852917f23974009808309660562033c6290c4e0bdc2ed4001800235fa018c853103900066bb806b006200047b38b6d00ce000c6b782ef0cf201a426084b70a462e746be8d751af235ec349855f08e62b6a033c03100cd01ae21a806880cf0bbc0018d6f1a2a0cdc3498182806301a401884c519b100c6018852d1a2900c60348031098212dc0338d7d1aea02cc2908d7880d300042fc4031875200066bb8001006201ac6be40318002001c3da8003002601a466c9061010e149c01890550a360a3407b8fd080d7004c03484ad19b241846ba4001800635bc2628cd9095635dc25b8d750002322c2f787b5016e35cc5f08be71af6132c33e8b00800303a423b827d00d61c1400081771af501ae074861b0efe13f2034cac71aea12bc6bb4067898a130466c81c31af9019601580ca80c33b4c06a405fa15e1e2c27740598bd21012028c5cb0b9e278a026c13b005a165c007803b80ca01f2017c577086a3e32016c01d0a5a000c349829e803b00740018ecd15e600d4164804500f60ec409d852d0a521a4c21a8a151f5e36fa00ececd005a002400182c9003a00ac0228077038e) (q (ReplayFast.packedGroup 5 0x421c0018405080610940088bc50016003400a8021002d00560128001080a10940028b490006002c0068015005a100c0088bc5210e004c78e8035002d002e0128001000a2d242028403084a000c0058027003200cc029818b008a00ba00cc015005a00940008005169210142018011178a109484380030042005c50a90f5087e1044018801a802b00b40128001000a2d24202840300222f142138425210e000c01b8a7517f2007c09790f5076600340cb83151d4e009c01480211b7d0046212800500061f345b785f3001a1c1c10b8a45003900060008025210e000c00a8011142900560129087002a004618c832d0021005684380030d26008c00180130056006400a402b8006002c015401589820052005c0050482002a00cc005210e000c00c800a804b00140058003004a00aa016c4c10025008e4f18af30592008c022802c806f282c17f8e550cf6393a00dc9d503650056843877d1a3e36fc6e18dbb1b8216c485781090f92017c12b855d0abe24bc6d79025003500263da8009002900060048000806b00240ea40338f6a0732018c7b5012d00be3da8b46805b002409e402b8012165a014c7b5120d008e00486e08043002452a401d80120b2a003c00700fd00562c28f2101f63c02005c2d10013000c0078007943608bc00a810101f2286c00580071d9a00ac2ce8211001214b432a89cb0021002634980078012286c00a803b000e007402891df1c890026011802b1d9a286c02a80150042002c2ce80b700ee010c03e80330db200244128b3d0485008e02a803b000e380c0288021803a008c50d822f01fa04040158ecd002a002c90a859d00ee263403284e71b1200841088157081e278c227862080473b3464a4021931a001c00a83771dba0afc1f9899b136a1f1c4e84007800e00744f04001800a000200fc3af07f60ebc08b401b9d9a338a009c0050bf1002630b87bc800b006c21a80130046006c21a8009000a001c3da800300423b342fb8ac7018a11fc293804f0f8a007c74a802e8043008c00d84350a5a002400280070f6a000c2fb9071217a03140988021065e09fc23f84b102660f142c54021800e1ed4011801b086a42f4838852d0c52189c28a80050006056c5e480311f4a0c6421b847f03f604ac01085308047006c21a8009000a001c0018023210e1a4c020828d0435008e00d800508fd006e00480070f6a000c00d8be7005a00a406a80231f3a00d45418597001e0d6434a804500f60e140138241185500a600187b500362f9c3148627000a00a4270821d039a0bcc76940298006003c01484c1202e000c00387b500362f9c0048629000a189c01689831d9a) (ReplayFast.packedGroup 1 0x80051a5d0006001800f000e00940098003000204ec2588008800300040028b49004a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30291 : (runProg 6 (evenMask 217) (s30291,get4 s30291 0) p30291).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h18 h48 h84 h86 h88 h98 h104 h106 h108 h112 h116 h118 h126
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u34 := (R u98 Z1712 98)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u113 (R u98 Z2573 98) 113) 118)
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s30291 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4054 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z732 15),(R Z5342 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1550 u86 86) u126 126),Z6532,(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u63 Z2821 63),(R Z7669 u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z193 u84 84),(R (R (R Z4780 u48 48) u84 84) u112 112),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z995 u24 24),Z5608,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1871,(R Z6743 u108 108),Z1871,Z1871⟩,Z3094⟩,⟨⟨(R u88 Z396 88),(R (R Z5008 u48 48) u112 112),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1295,(R (R Z5833 u48 48) u112 112),Z1295,Z1295⟩,⟨Z2096,(R Z6985 u104 104),Z2096,Z2096⟩,Z3325⟩,⟨⟨Z590,(R (R (R Z5189 u48 48) u112 112) u126 126),Z590,Z590⟩,⟨Z1410,(R Z6152 u108 108),Z1410,Z1410⟩,⟨(R u106 Z2381 106),(R Z7226 u18 18),(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4202 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z753 79),(R Z5379 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u88 Z1643 88),Z6607,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R (R Z2883 u24 24) u54 54),(R Z7718 u108 108),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨Z247,Z4860,Z247,Z247⟩,⟨(R (R (R Z1098 u18 18) u24 24) u54 54),(R Z5671 u126 126),(R (R (R Z1098 u18 18) u24 24) u54 54),(R (R (R Z1098 u18 18) u24 24) u54 54)⟩,⟨(R Z1918 u97 97),Z6771,(R Z1918 u97 97),(R Z1918 u97 97)⟩,(R u127 Z3162 127)⟩,⟨⟨Z455,(R Z5056 u126 126),Z455,Z455⟩,⟨Z1326,Z5959,Z1326,Z1326⟩,⟨(R u106 (R u98 Z2170 98) 106),(R (R Z7048 u18 18) u108 108),(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,Z3500⟩,⟨⟨(R u15 Z622 15),(R Z5224 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1442 u84 84),(R Z6204 u18 18),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2524 49),(R Z7247 u18 18),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4422,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z810 u112 112),Z5464,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1783,(R Z6651 u104 104),Z1783,Z1783⟩,⟨(R u113 Z2956 113),(R (R Z7818 u104 104) u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4925 u84 84),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u88 Z1217 88),(R (R Z5748 u48 48) u112 112),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u118 (R u98 Z1967 98) 118),(R Z6860 u116 116),(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,(R u63 Z3242 63)⟩,⟨⟨(R u106 Z501 106),(R (R (R Z5084 u48 48) u86 86) u112 112),(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1364,Z6031,Z1364,Z1364⟩,⟨Z2231,(R (R Z7164 u108 108) u116 116),Z2231,Z2231⟩,Z3566⟩,⟨⟨Z688,(R Z5262 u84 84),Z688,Z688⟩,⟨Z1495,Z6248,Z1495,Z1495⟩,⟨(R u113 Z2634 113),(R (R (R Z7275 u18 18) u104 104) u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3832⟩⟩,⟨⟨⟨Z161,(R (R Z4634 u48 48) u112 112),Z161,Z161⟩,⟨Z925,(R Z5541 u126 126),Z925,Z925⟩,⟨(R Z1815 u97 97),(R Z6688 u108 108),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u127 Z3045 127)⟩,⟨⟨(R u79 Z344 79),(R (R (R Z4948 u48 48) u86 86) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1264,(R (R (R Z5785 u48 48) u112 112) u126 126),Z1264,Z1264⟩,⟨(R Z2028 u104 104),(R Z6909 u18 18),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z551 79),Z5149,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1394,Z6087,Z1394,Z1394⟩,⟨Z2318,(R Z7193 u18 18),Z2318,Z2318⟩,Z3620⟩,⟨⟨Z713,(R (R (R Z5307 u48 48) u84 84) u112 112),Z713,Z713⟩,⟨Z1512,Z6435,Z1512,Z1512⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z7463 u108 108),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4078,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z741 15),(R Z5352 u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6576 u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2837 127),(R Z7678 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4809 u48 48) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1027,Z5623,Z1027,Z1027⟩,⟨Z1894,(R Z6749 u18 18),Z1894,Z1894⟩,Z3101⟩,⟨⟨(R u1 Z415 1),(R (R Z5017 u48 48) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1304,(R (R Z5857 u48 48) u112 112),Z1304,Z1304⟩,⟨(R Z2108 u42 42),(R (R Z7017 u104 104) u108 108),(R Z2108 u42 42),(R Z2108 u42 42)⟩,Z3394⟩,⟨⟨Z599,(R (R Z5196 u84 84) u86 86),Z599,Z599⟩,⟨Z1414,Z6167,Z1414,Z1414⟩,⟨Z2401,(R (R Z7231 u18 18) u104 104),Z2401,Z2401⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4234 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u15 Z759 15),(R (R Z5389 u86 86) u126 126),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u88 Z1649 88),Z6615,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u118 (R u88 Z2900 88) 118),(R Z7727 u116 116),(R u118 (R u88 Z2900 88) 118),(R u118 (R u88 Z2900 88) 118)⟩⟩,⟨⟨Z263,(R (R Z4872 u48 48) u112 112),Z263,Z263⟩,⟨(R Z1150 u24 24),(R (R Z5698 u48 48) u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z1923 u97 97),Z6818,(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u127 Z3166 127)⟩,⟨⟨(R Z484 u42 42),(R Z5062 u84 84),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1331,Z5995,Z1331,Z1331⟩,⟨(R u106 (R u98 Z2180 98) 106),Z7096,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,Z3524⟩,⟨⟨(R u79 Z645 79),(R (R Z5234 u84 84) u126 126),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1469,(R Z6212 u18 18),Z1469,Z1469⟩,⟨(R u113 Z2534 113),(R (R Z7260 u18 18) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4454 u48 48) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5495 u48 48) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1789,Z6659,Z1789,Z1789⟩,⟨Z2978,(R (R Z7827 u104 104) u116 116),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z302 15),(R Z4929 u84 84),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z5756,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z1977,(R (R Z6875 u108 108) u116 116),Z1977,Z1977⟩,(R u127 Z3249 127)⟩,⟨⟨(R u106 Z505 106),Z5105,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1371,Z6040,Z1371,Z1371⟩,⟨(R Z2238 u108 108),(R Z7177 u18 18),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3579⟩,⟨⟨Z695,(R Z5268 u84 84),Z695,Z695⟩,⟨Z1500,(R Z6268 u104 104),Z1500,Z1500⟩,⟨Z2655,(R (R Z7283 u18 18) u108 108),Z2655,Z2655⟩,Z3848⟩⟩,⟨⟨⟨Z172,(R (R (R Z4718 u48 48) u112 112) u126 126),Z172,Z172⟩,⟨Z961,(R (R Z5555 u48 48) u112 112),Z961,Z961⟩,⟨Z1824,(R Z6707 u116 116),Z1824,Z1824⟩,(R u127 Z3056 127)⟩,⟨⟨Z366,Z4968,Z366,Z366⟩,⟨Z1273,(R (R Z5792 u48 48) u112 112),Z1273,Z1273⟩,⟨Z2036,(R Z6913 u18 18),Z2036,Z2036⟩,(R u63 Z3269 63)⟩,⟨⟨Z562,Z5155,Z562,Z562⟩,⟨Z1398,(R Z6103 u18 18),Z1398,Z1398⟩,⟨Z2342,(R Z7198 u18 18),Z2342,Z2342⟩,Z3647⟩,⟨⟨Z717,(R (R Z5312 u84 84) u126 126),Z717,Z717⟩,⟨Z1516,Z6472,Z1516,Z1516⟩,⟨(R u113 Z2739 113),(R Z7636 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4122 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z745 79),(R (R Z5362 u86 86) u126 126),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6584 u108 108),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z2847 127),(R Z7698 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4834 u48 48) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1065,(R (R Z5647 u48 48) u112 112),Z1065,Z1065⟩,⟨Z1900,(R Z6755 u18 18),Z1900,Z1900⟩,(R Z3120 u108 108)⟩,⟨⟨(R u65 Z437 65),Z5027,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1316,(R (R Z5864 u48 48) u112 112),Z1316,Z1316⟩,⟨(R u106 Z2113 106),(R Z7037 u18 18),(R u106 Z2113 106),(R u106 Z2113 106)⟩,Z3418⟩,⟨⟨Z608,(R (R Z5202 u84 84) u86 86),Z608,Z608⟩,⟨Z1426,(R Z6175 u18 18),Z1426,Z1426⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7235 u18 18) u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3719⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4250 u84 84) u126 126),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u15 Z764 15),(R (R (R Z5408 u48 48) u86 86) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6631 u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2932 49),(R Z7778 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z282,(R (R Z4898 u48 48) u112 112),Z282,Z282⟩,⟨(R u88 Z1156 88),Z5715,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1933,Z6830,Z1933,Z1933⟩,Z3200⟩,⟨⟨Z491,(R (R (R Z5069 u48 48) u84 84) u112 112),Z491,Z491⟩,⟨Z1335,Z6007,Z1335,Z1335⟩,⟨Z2189,(R Z7111 u104 104),Z2189,Z2189⟩,Z3531⟩,⟨⟨(R u79 Z656 79),(R Z5245 u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1479,(R Z6218 u18 18),Z1479,Z1479⟩,⟨(R u49 Z2543 49),(R Z7266 u18 18),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4506,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5517 u48 48) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1798,Z6672,Z1798,Z1798⟩,⟨Z2995,(R Z7845 u108 108),Z2995,Z2995⟩⟩,⟨⟨(R u15 Z320 15),(R Z4935 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5764 u48 48) u112 112),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z1990,(R Z6894 u104 104),Z1990,Z1990⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z519 15),Z5128,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1381,Z6071,Z1381,Z1381⟩,⟨Z2251,(R Z7182 u18 18),Z2251,Z2251⟩,Z3594⟩,⟨⟨Z705,(R (R Z5276 u84 84) u126 126),Z705,Z705⟩,⟨Z1504,(R Z6283 u116 116),Z1504,Z1504⟩,⟨Z2667,(R Z7289 u18 18),Z2667,Z2667⟩,Z3860⟩⟩,⟨⟨⟨Z180,Z4749,Z180,Z180⟩,⟨(R Z965 u84 84),(R (R Z5577 u48 48) u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1828,Z6719,Z1828,Z1828⟩,(R u127 Z3063 127)⟩,⟨⟨(R Z377 u24 24),Z4980,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1285,(R (R Z5807 u48 48) u112 112),Z1285,Z1285⟩,⟨Z2043,(R Z6929 u116 116),Z2043,Z2043⟩,(R u127 Z3297 127)⟩,⟨⟨Z580,(R (R Z5161 u48 48) u112 112),Z580,Z580⟩,⟨Z1402,Z6135,Z1402,Z1402⟩,⟨Z2347,(R Z7216 u18 18),Z2347,Z2347⟩,Z3663⟩,⟨⟨Z721,(R Z5327 u86 86),Z721,Z721⟩,⟨Z1520,(R Z6482 u116 116),Z1520,Z1520⟩,⟨(R (R u118 (R Z2800 u114 114) 118) u126 126),Z7642,(R (R u118 (R Z2800 u114 114) 118) u126 126),(R (R u118 (R Z2800 u114 114) 118) u126 126)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4146,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z749 79),(R Z5371 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1628 u24 24),Z6599,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2855,(R Z7712 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z237 65),Z4849,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1072 u86 86),Z5654,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1911,(R (R Z6759 u18 18) u108 108),Z1911,Z1911⟩,Z3124⟩,⟨⟨(R u65 Z447 65),(R (R Z5051 u48 48) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1321,(R (R (R Z5870 u48 48) u112 112) u126 126),Z1321,Z1321⟩,⟨(R Z2135 u97 97),(R Z7042 u18 18),(R Z2135 u97 97),(R Z2135 u97 97)⟩,Z3437⟩,⟨⟨(R Z615 u108 108),(R (R (R Z5207 u84 84) u86 86) u126 126),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1433,(R Z6190 u18 18),Z1433,Z1433⟩,⟨(R u49 Z2510 49),(R (R Z7241 u18 18) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3727⟩⟩,⟨⟨⟨Z88,(R (R Z4354 u48 48) u112 112),Z88,Z88⟩,⟨(R u79 Z787 79),(R Z5415 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u106 (R u98 Z1756 98) 106),(R Z6639 u104 104),(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨(R u113 Z2947 113),(R (R Z7788 u108 108) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z291,(R (R Z4917 u48 48) u112 112),Z291,Z291⟩,⟨(R u88 Z1162 88),(R (R Z5728 u48 48) u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u98 Z1957 98),(R Z6836 u116 116),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u63 Z3234 63)⟩,⟨⟨Z497,(R Z5074 u86 86),Z497,Z497⟩,⟨Z1339,Z6015,Z1339,Z1339⟩,⟨Z2214,Z7127,Z2214,Z2214⟩,Z3539⟩,⟨⟨(R u79 Z660 79),(R (R (R Z5254 u48 48) u84 84) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1483,(R (R Z6224 u18 18) u116 116),Z1483,Z1483⟩,⟨(R u49 Z2606 49),(R Z7271 u18 18),(R u49 Z2606 49),(R u49 Z2606 49)⟩,Z3826⟩⟩,⟨⟨⟨Z152,(R Z4550 u126 126),Z152,Z152⟩,⟨Z917,(R Z5531 u126 126),Z917,Z917⟩,⟨Z1810,(R (R Z6679 u108 108) u116 116),Z1810,Z1810⟩,Z3018⟩,⟨⟨(R u79 Z335 79),(R Z4939 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1247,(R (R Z5779 u48 48) u112 112),Z1247,Z1247⟩,⟨Z2016,(R Z6904 u18 18),Z2016,Z2016⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z543 79),Z5138,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1389,Z6079,Z1389,Z1389⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z7187 u18 18),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3616⟩,⟨⟨Z709,(R Z5290 u84 84),Z709,Z709⟩,⟨Z1508,(R Z6331 u108 108),Z1508,Z1508⟩,⟨Z2671,(R Z7348 u108 108),Z2671,Z2671⟩,Z3864⟩⟩,⟨⟨⟨Z189,(R (R Z4768 u84 84) u86 86),Z189,Z189⟩,⟨Z979,(R (R Z5594 u48 48) u112 112),Z979,Z979⟩,⟨Z1838,Z6727,Z1838,Z1838⟩,Z3086⟩,⟨⟨(R u88 Z385 88),Z4989,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1289,(R (R Z5824 u48 48) u112 112),Z1289,Z1289⟩,⟨(R Z2052 u48 48),Z6978,(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3318⟩,⟨⟨Z586,(R (R Z5183 u48 48) u112 112),Z586,Z586⟩,⟨Z1406,(R Z6143 u104 104),Z1406,Z1406⟩,⟨Z2358,(R Z7221 u18 18),Z2358,Z2358⟩,Z3686⟩,⟨⟨(R u15 Z727 15),(R Z5331 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1538,(R Z6515 u108 108),Z1538,Z1538⟩,⟨(R (R u118 (R (R Z2805 u86 86) u114 114) 118) u126 126),(R Z7662 u108 108),(R (R u118 (R (R Z2805 u86 86) u114 114) 118) u126 126),(R (R u118 (R (R Z2805 u86 86) u114 114) 118) u126 126)⟩,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4066,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u15 Z734 15),(R (R (R Z5348 u48 48) u86 86) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1551 u86 86) u126 126),Z6571,(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u63 Z2824 63),(R (R Z7670 u104 104) u116 116),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z194,(R Z4782 u84 84),Z194,Z194⟩,⟨(R (R Z996 u18 18) u24 24),(R (R Z5613 u48 48) u112 112),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z1873,Z6744,Z1873,Z1873⟩,Z3095⟩,⟨⟨(R Z401 u104 104),Z5010,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1298,(R (R (R Z5834 u48 48) u112 112) u126 126),Z1298,Z1298⟩,⟨(R Z2104 u42 42),(R Z6987 u108 108),(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3326⟩,⟨⟨Z591,Z5190,Z591,Z591⟩,⟨Z1411,Z6156,Z1411,Z1411⟩,⟨Z2383,(R Z7227 u18 18),Z2383,Z2383⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4210 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z754 79),(R Z5380 u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1645,Z6608,Z1645,Z1645⟩,⟨(R Z2884 u24 24),(R Z7723 u108 108),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z259,(R (R Z4864 u48 48) u112 112),Z259,Z259⟩,⟨(R (R Z1100 u24 24) u54 54),(R (R Z5676 u48 48) u112 112),(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R Z1919 u97 97),(R Z6776 u116 116),(R Z1919 u97 97),(R Z1919 u97 97)⟩,(R u127 Z3163 127)⟩,⟨⟨Z459,(R (R Z5057 u84 84) u86 86),Z459,Z459⟩,⟨Z1327,Z5960,Z1327,Z1327⟩,⟨(R u106 (R u98 Z2171 98) 106),(R (R Z7050 u18 18) u116 116),(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,Z3508⟩,⟨⟨(R u15 Z630 15),(R Z5225 u84 84),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1444 u84 84),(R (R Z6207 u18 18) u104 104),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u113 Z2530 113),(R Z7257 u18 18),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4426,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z811,(R (R Z5469 u48 48) u112 112),Z811,Z811⟩,⟨Z1786,(R Z6652 u104 104),Z1786,Z1786⟩,⟨(R u113 Z2958 113),(R (R Z7823 u104 104) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4926 u84 84),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u88 Z1218 88),(R (R (R Z5749 u48 48) u112 112) u126 126),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u98 Z1968 98),(R (R Z6864 u104 104) u108 108),(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R u63 Z3244 63)⟩,⟨⟨Z502,(R (R Z5087 u86 86) u126 126),Z502,Z502⟩,⟨Z1366,Z6032,Z1366,Z1366⟩,⟨Z2235,(R Z7173 u18 18),Z2235,Z2235⟩,Z3572⟩,⟨⟨Z689,(R (R (R Z5264 u48 48) u84 84) u112 112),Z689,Z689⟩,⟨Z1496,Z6260,Z1496,Z1496⟩,⟨(R u113 Z2635 113),(R (R Z7277 u18 18) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3842⟩⟩,⟨⟨⟨Z165,(R (R Z4678 u48 48) u112 112),Z165,Z165⟩,⟨Z926,(R (R Z5547 u48 48) u112 112),Z926,Z926⟩,⟨(R Z1817 u97 97),Z6699,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R u127 Z3049 127)⟩,⟨⟨(R u79 Z346 79),(R Z4949 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1265,(R Z5788 u126 126),Z1265,Z1265⟩,⟨Z2031,(R (R Z6910 u18 18) u104 104),Z2031,Z2031⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z555 79),Z5151,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1395,Z6088,Z1395,Z1395⟩,⟨Z2319,(R Z7194 u18 18),Z2319,Z2319⟩,Z3642⟩,⟨⟨Z714,(R (R (R Z5308 u48 48) u84 84) u112 112),Z714,Z714⟩,⟨Z1513,Z6447,Z1513,Z1513⟩,⟨(R u118 (R u113 Z2732 113) 118),Z7567,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4102,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z742 79),(R Z5353 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6579,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2840 127),(R (R Z7679 u108 108) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4817,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1048,(R (R Z5628 u48 48) u112 112),Z1048,Z1048⟩,⟨Z1896,(R Z6751 u18 18),Z1896,Z1896⟩,Z3110⟩,⟨⟨(R u1 Z423 1),Z5019,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1307,(R (R Z5858 u48 48) u112 112),Z1307,Z1307⟩,⟨Z2109,(R Z7018 u104 104),Z2109,Z2109⟩,Z3395⟩,⟨⟨Z602,(R (R Z5197 u84 84) u86 86),Z602,Z602⟩,⟨Z1421,Z6168,Z1421,Z1421⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7232 u18 18),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3704⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R (R Z4238 u48 48) u84 84) u112 112),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u15 Z760 15),(R (R (R Z5393 u48 48) u86 86) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u88 Z1650 88),Z6616,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2912,(R Z7731 u116 116),Z2912,Z2912⟩⟩,⟨⟨Z267,(R (R Z4879 u48 48) u112 112),Z267,Z267⟩,⟨(R Z1151 u24 24),(R (R Z5703 u48 48) u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1924,(R Z6822 u104 104),Z1924,Z1924⟩,(R Z3175 u126 126)⟩,⟨⟨Z486,(R Z5063 u84 84),Z486,Z486⟩,⟨Z1332,Z5996,Z1332,Z1332⟩,⟨(R u106 Z2181 106),Z7107,(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3527⟩,⟨⟨(R u79 Z646 79),(R Z5236 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1470,(R (R Z6214 u18 18) u108 108),Z1470,Z1470⟩,⟨(R u113 Z2536 113),(R (R Z7262 u18 18) u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4466 u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5504 u48 48) u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1791,Z6660,Z1791,Z1791⟩,⟨(R Z2989 u42 42),(R (R Z7831 u104 104) u116 116),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4932 u84 84),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5757 u48 48) u112 112),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z1978,(R Z6877 u108 108),Z1978,Z1978⟩,(R u127 Z3250 127)⟩,⟨⟨Z506,(R (R Z5111 u48 48) u112 112),Z506,Z506⟩,⟨Z1375,Z6051,Z1375,Z1375⟩,⟨(R Z2240 u108 108),(R Z7179 u18 18),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3589⟩,⟨⟨Z702,(R Z5269 u84 84),Z702,Z702⟩,⟨Z1501,Z6272,Z1501,Z1501⟩,⟨Z2664,(R (R (R Z7284 u18 18) u108 108) u116 116),Z2664,Z2664⟩,Z3854⟩⟩,⟨⟨⟨Z174,(R Z4735 u86 86),Z174,Z174⟩,⟨Z962,(R Z5558 u126 126),Z962,Z962⟩,⟨Z1825,Z6713,Z1825,Z1825⟩,(R u127 Z3057 127)⟩,⟨⟨Z368,Z4969,Z368,Z368⟩,⟨Z1274,Z5802,Z1274,Z1274⟩,⟨Z2037,(R (R Z6914 u18 18) u116 116),Z2037,Z2037⟩,(R u63 Z3271 63)⟩,⟨⟨Z565,(R Z5156 u126 126),Z565,Z565⟩,⟨Z1399,(R Z6104 u18 18),Z1399,Z1399⟩,⟨Z2343,(R (R Z7199 u18 18) u116 116),Z2343,Z2343⟩,Z3649⟩,⟨⟨Z718,(R Z5317 u86 86),Z718,Z718⟩,⟨Z1517,(R Z6474 u108 108),Z1517,Z1517⟩,⟨(R u113 Z2744 113),(R Z7638 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4134,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z746 79),(R Z5363 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6587,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z2849 127),(R Z7702 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4838,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1069,(R (R Z5648 u48 48) u112 112),Z1069,Z1069⟩,⟨Z1901,(R Z6756 u18 18),Z1901,Z1901⟩,(R (R Z3121 u108 108) u116 116)⟩,⟨⟨(R u65 Z440 65),(R (R Z5032 u48 48) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1317,(R (R (R Z5865 u48 48) u112 112) u126 126),Z1317,Z1317⟩,⟨(R u106 Z2115 106),(R Z7038 u18 18),(R u106 Z2115 106),(R u106 Z2115 106)⟩,Z3420⟩,⟨⟨Z612,(R (R (R (R Z5204 u48 48) u84 84) u86 86) u112 112),Z612,Z612⟩,⟨Z1427,(R Z6184 u18 18),Z1427,Z1427⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7237 u18 18),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4258 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u15 Z766 15),(R (R (R Z5412 u48 48) u86 86) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6632 u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2940 113),(R Z7782 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z284,(R (R Z4899 u48 48) u112 112),Z284,Z284⟩,⟨(R u88 Z1158 88),(R Z5716 u126 126),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1939,(R Z6832 u104 104),Z1939,Z1939⟩,(R Z3201 u54 54)⟩,⟨⟨(R u106 Z492 106),(R Z5070 u84 84),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1336,Z6008,Z1336,Z1336⟩,⟨Z2191,(R Z7113 u108 108),Z2191,Z2191⟩,Z3533⟩,⟨⟨(R u79 Z657 79),(R Z5247 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1480,(R Z6219 u18 18),Z1480,Z1480⟩,⟨Z2594,(R (R Z7267 u18 18) u108 108),Z2594,Z2594⟩,Z3797⟩⟩,⟨⟨⟨Z139,(R Z4510 u126 126),Z139,Z139⟩,⟨(R (R (R Z913 u84 84) u86 86) u114 114),Z5521,(R (R (R Z913 u84 84) u86 86) u114 114),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨Z1799,(R Z6675 u108 108),Z1799,Z1799⟩,⟨(R u106 Z3001 106),(R (R Z7847 u108 108) u116 116),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4936 u84 84) u126 126),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1235,Z5774,Z1235,Z1235⟩,⟨Z2001,(R Z6896 u108 108),Z2001,Z2001⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z524 15),Z5129,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1382,Z6072,Z1382,Z1382⟩,⟨Z2252,(R (R Z7183 u18 18) u108 108),Z2252,Z2252⟩,Z3613⟩,⟨⟨Z706,(R (R (R Z5281 u48 48) u84 84) u112 112),Z706,Z706⟩,⟨Z1505,(R Z6284 u116 116),Z1505,Z1505⟩,⟨Z2668,(R (R Z7291 u18 18) u116 116),Z2668,Z2668⟩,Z3861⟩⟩,⟨⟨⟨Z182,Z4758,Z182,Z182⟩,⟨(R Z966 u84 84),(R (R Z5581 u48 48) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1835,Z6720,Z1835,Z1835⟩,Z3068⟩,⟨⟨(R Z378 u24 24),Z4981,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1286,(R (R Z5811 u48 48) u112 112),Z1286,Z1286⟩,⟨Z2046,Z6971,Z2046,Z2046⟩,(R u127 Z3299 127)⟩,⟨⟨Z581,Z5167,Z581,Z581⟩,⟨Z1403,Z6136,Z1403,Z1403⟩,⟨Z2348,(R Z7218 u18 18),Z2348,Z2348⟩,Z3665⟩,⟨⟨Z722,(R Z5328 u86 86),Z722,Z722⟩,⟨Z1527,Z6490,Z1527,Z1527⟩,⟨(R (R u118 (R (R Z2801 u86 86) u114 114) 118) u126 126),(R Z7655 u108 108),(R (R u118 (R (R Z2801 u86 86) u114 114) 118) u126 126),(R (R u118 (R (R Z2801 u86 86) u114 114) 118) u126 126)⟩,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4174 u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z750 79),(R (R Z5372 u86 86) u126 126),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1629,Z6600,Z1629,Z1629⟩,⟨Z2859,(R (R Z7713 u104 104) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4855 u48 48) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1074 u86 86),(R (R Z5659 u48 48) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1912,(R Z6760 u18 18),Z1912,Z1912⟩,(R u63 Z3127 63)⟩,⟨⟨(R u65 Z449 65),(R (R Z5052 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1323,(R (R (R Z5871 u48 48) u112 112) u126 126),Z1323,Z1323⟩,⟨(R u106 (R u98 Z2167 98) 106),(R Z7044 u18 18),(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,Z3456⟩,⟨⟨(R Z616 u108 108),(R Z5212 u84 84),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1436,(R Z6192 u18 18),Z1436,Z1436⟩,⟨(R u49 Z2514 49),(R (R Z7243 u18 18) u108 108),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4370,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u79 Z789 79),(R (R Z5427 u48 48) u112 112),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u114 114),(R Z6640 u104 104),(R (R u98 (R Z1761 u97 97) 98) u114 114),(R (R u98 (R Z1761 u97 97) 98) u114 114)⟩,⟨(R u113 Z2952 113),(R (R Z7798 u104 104) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4921 u84 84) u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u88 Z1165 88),(R (R Z5739 u48 48) u112 112),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u118 Z1958 118),Z6850,(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u106 Z498 106),(R Z5077 u86 86),(R u106 Z498 106),(R u106 Z498 106)⟩,⟨Z1340,Z6016,Z1340,Z1340⟩,⟨Z2215,(R (R Z7153 u104 104) u108 108),Z2215,Z2215⟩,Z3540⟩,⟨⟨Z669,(R (R Z5257 u84 84) u126 126),Z669,Z669⟩,⟨Z1491,(R Z6231 u18 18),Z1491,Z1491⟩,⟨(R u49 Z2610 49),(R (R Z7272 u18 18) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3828⟩⟩,⟨⟨⟨Z158,(R (R Z4574 u48 48) u112 112),Z158,Z158⟩,⟨Z922,Z5532,Z922,Z922⟩,⟨(R Z1812 u97 97),(R (R Z6680 u108 108) u116 116),(R Z1812 u97 97),(R Z1812 u97 97)⟩,(R u63 Z3024 63)⟩,⟨⟨(R u79 Z340 79),(R Z4941 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1259,Z5781,Z1259,Z1259⟩,⟨(R Z2024 u104 104),(R Z6905 u18 18),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u79 Z544 79),Z5139,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1390,Z6080,Z1390,Z1390⟩,⟨(R Z2266 u42 42),(R Z7189 u18 18),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3617⟩,⟨⟨Z710,(R (R (R Z5299 u48 48) u84 84) u112 112),Z710,Z710⟩,⟨Z1509,Z6415,Z1509,Z1509⟩,⟨Z2700,(R (R Z7389 u108 108) u116 116),Z2700,Z2700⟩,Z3866⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4770 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z980,Z5598,Z980,Z980⟩,⟨(R Z1844 u34 34),(R Z6728 u116 116),(R Z1844 u34 34),(R Z1844 u34 34)⟩,Z3087⟩,⟨⟨Z390,Z4992,Z390,Z390⟩,⟨Z1291,Z5826,Z1291,Z1291⟩,⟨Z2053,(R Z6979 u116 116),Z2053,Z2053⟩,Z3319⟩,⟨⟨Z587,Z5185,Z587,Z587⟩,⟨Z1407,(R Z6144 u104 104),Z1407,Z1407⟩,⟨Z2368,(R (R Z7222 u18 18) u108 108),Z2368,Z2368⟩,Z3689⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5336 u48 48) u86 86) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1547 u86 86),Z6519,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨Z2806,Z7663,Z2806,Z2806⟩,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4070,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u15 Z735 15),(R Z5349 u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1552 u86 86) u126 126),Z6572,(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u63 Z2826 63),(R Z7672 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4789 u86 86),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1023,Z5615,Z1023,Z1023⟩,⟨Z1892,(R Z6745 u116 116),Z1892,Z1892⟩,Z3096⟩,⟨⟨Z406,Z5012,Z406,Z406⟩,⟨Z1300,(R (R Z5853 u48 48) u112 112),Z1300,Z1300⟩,⟨(R Z2105 u42 42),(R Z7004 u108 108),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3353⟩,⟨⟨Z593,(R (R Z5194 u84 84) u86 86),Z593,Z593⟩,⟨Z1412,(R Z6158 u116 116),Z1412,Z1412⟩,⟨(R u106 Z2392 106),(R Z7229 u18 18),(R u106 Z2392 106),(R u106 Z2392 106)⟩,Z3699⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4218 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z755 79),(R (R Z5381 u86 86) u126 126),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u88 Z1646 88),(R Z6611 u108 108),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R (R Z2885 u24 24) u54 54),(R (R Z7724 u108 108) u116 116),(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨Z261,Z4865,Z261,Z261⟩,⟨(R (R (R Z1102 u18 18) u24 24) u54 54),(R Z5679 u126 126),(R (R (R Z1102 u18 18) u24 24) u54 54),(R (R (R Z1102 u18 18) u24 24) u54 54)⟩,⟨(R Z1920 u97 97),Z6781,(R Z1920 u97 97),(R Z1920 u97 97)⟩,(R u127 Z3164 127)⟩,⟨⟨Z471,(R Z5059 u84 84),Z471,Z471⟩,⟨Z1328,(R Z5964 u18 18),Z1328,Z1328⟩,⟨(R u106 Z2172 106),(R Z7052 u18 18),(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3510⟩,⟨⟨(R u15 Z632 15),(R (R (R Z5231 u48 48) u84 84) u112 112),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1445 u84 84),(R (R Z6208 u18 18) u104 104),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u113 Z2531 113),(R (R Z7258 u18 18) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4430,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5477 u48 48) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1787,(R Z6655 u108 108),Z1787,Z1787⟩,⟨Z2961,(R (R (R Z7824 u104 104) u108 108) u116 116),Z2961,Z2961⟩⟩,⟨⟨(R Z299 u86 86),(R Z4927 u84 84),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u88 Z1228 88),Z5753,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u118 (R u98 Z1969 98) 118),(R Z6865 u104 104),(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u106 Z503 106),Z5103,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1369,(R Z6035 u18 18),Z1369,Z1369⟩,⟨(R Z2236 u108 108),(R Z7175 u18 18),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3575⟩,⟨⟨Z690,(R Z5266 u84 84),Z690,Z690⟩,⟨Z1497,Z6264,Z1497,Z1497⟩,⟨(R u113 Z2636 113),(R (R Z7280 u18 18) u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3843⟩⟩,⟨⟨⟨Z166,(R (R Z4694 u48 48) u112 112),Z166,Z166⟩,⟨Z940,Z5548,Z940,Z940⟩,⟨Z1818,Z6700,Z1818,Z1818⟩,(R u127 Z3050 127)⟩,⟨⟨Z349,(R Z4950 u86 86),Z349,Z349⟩,⟨Z1267,Z5790,Z1267,Z1267⟩,⟨Z2033,(R Z6911 u18 18),Z2033,Z2033⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z556 79),(R (R Z5153 u48 48) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1396,(R Z6090 u116 116),Z1396,Z1396⟩,⟨Z2321,(R (R Z7195 u18 18) u104 104),Z2321,Z2321⟩,Z3644⟩,⟨⟨Z715,(R (R (R (R Z5309 u48 48) u84 84) u112 112) u126 126),Z715,Z715⟩,⟨Z1514,Z6460,Z1514,Z1514⟩,⟨(R u118 (R u113 Z2733 113) 118),Z7587,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4106 u48 48) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z743 79),(R Z5354 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6580,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 Z2841 127),(R Z7682 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4822 u48 48) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1063,(R (R Z5639 u48 48) u112 112),Z1063,Z1063⟩,⟨Z1897,(R Z6752 u18 18),Z1897,Z1897⟩,(R (R Z3118 u108 108) u116 116)⟩,⟨⟨(R u1 Z426 1),(R Z5020 u126 126),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1314 u18 18),(R (R (R Z5859 u48 48) u112 112) u126 126),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R u106 Z2110 106),(R Z7027 u108 108),(R u106 Z2110 106),(R u106 Z2110 106)⟩,Z3397⟩,⟨⟨Z603,(R (R Z5198 u84 84) u86 86),Z603,Z603⟩,⟨Z1423,(R Z6170 u18 18),Z1423,Z1423⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7233 u18 18) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3706⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4239 u48 48) u84 84) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u15 Z761 15),(R Z5394 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1655,Z6627,Z1655,Z1655⟩,⟨(R u49 Z2920 49),(R Z7771 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z275,(R (R Z4890 u48 48) u112 112),Z275,Z275⟩,⟨(R Z1153 u24 24),(R (R (R Z5704 u48 48) u112 112) u126 126),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1926,(R Z6824 u108 108),Z1926,Z1926⟩,Z3196⟩,⟨⟨Z488,(R Z5065 u84 84),Z488,Z488⟩,⟨Z1333,Z6000,Z1333,Z1333⟩,⟨(R u106 (R u98 Z2182 98) 106),Z7109,(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,Z3528⟩,⟨⟨(R u79 Z647 79),(R Z5237 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1471,(R (R Z6215 u18 18) u108 108),Z1471,Z1471⟩,⟨(R u113 Z2538 113),(R Z7264 u18 18),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4470,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5511,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1796,(R Z6663 u116 116),Z1796,Z1796⟩,⟨(R Z2990 u42 42),(R (R Z7834 u108 108) u116 116),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4933 u48 48) u84 84) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5762,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z1980,(R Z6878 u116 116),Z1980,Z1980⟩,(R u127 Z3251 127)⟩,⟨⟨Z512,(R Z5114 u126 126),Z512,Z512⟩,⟨Z1376,Z6067,Z1376,Z1376⟩,⟨Z2241,(R Z7180 u18 18),Z2241,Z2241⟩,Z3591⟩,⟨⟨Z703,(R (R (R Z5273 u48 48) u84 84) u112 112),Z703,Z703⟩,⟨Z1502,(R Z6276 u108 108),Z1502,Z1502⟩,⟨Z2665,(R (R Z7286 u18 18) u108 108),Z2665,Z2665⟩,Z3858⟩⟩,⟨⟨⟨Z176,Z4742,Z176,Z176⟩,⟨Z963,(R (R Z5562 u48 48) u112 112),Z963,Z963⟩,⟨Z1826,(R Z6714 u18 18),Z1826,Z1826⟩,(R u127 Z3061 127)⟩,⟨⟨(R Z374 u24 24),Z4973,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1282,(R (R Z5803 u48 48) u112 112),Z1282,Z1282⟩,⟨Z2040,(R Z6916 u18 18),Z2040,Z2040⟩,(R u63 Z3273 63)⟩,⟨⟨Z574,Z5159,Z574,Z574⟩,⟨Z1400,Z6112,Z1400,Z1400⟩,⟨Z2344,(R Z7201 u18 18),Z2344,Z2344⟩,Z3658⟩,⟨⟨Z719,(R (R (R Z5323 u48 48) u86 86) u112 112),Z719,Z719⟩,⟨Z1518,(R Z6475 u108 108),Z1518,Z1518⟩,⟨(R u113 Z2745 113),Z7639,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4138,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z747 79),(R Z5364 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6588,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z2850 127),(R Z7705 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4845 u48 48) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1070 u86 86),(R (R (R Z5649 u48 48) u112 112) u126 126),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1905,(R (R Z6757 u18 18) u104 104),Z1905,Z1905⟩,(R (R Z3122 u108 108) u116 116)⟩,⟨⟨(R u65 Z441 65),(R (R Z5043 u48 48) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1318,(R Z5868 u126 126),Z1318,Z1318⟩,⟨(R u106 Z2116 106),(R Z7040 u18 18),(R u106 Z2116 106),(R u106 Z2116 106)⟩,Z3432⟩,⟨⟨(R Z613 u108 108),(R (R Z5205 u84 84) u86 86),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1430,(R Z6186 u18 18),Z1430,Z1430⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7239 u18 18),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3725⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4270 u86 86),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u79 Z785 79),(R (R (R Z5413 u48 48) u86 86) u112 112),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u106 (R u98 Z1749 98) 106),(R (R Z6635 u104 104) u108 108),(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨(R u113 Z2943 113),(R Z7784 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z286,(R (R (R Z4900 u48 48) u112 112) u126 126),Z286,Z286⟩,⟨(R u88 Z1159 88),(R (R Z5721 u48 48) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u98 Z1955 98),(R Z6834 u108 108),(R u98 Z1955 98),(R u98 Z1955 98)⟩,(R Z3203 u54 54)⟩,⟨⟨(R u106 Z495 106),(R Z5071 u84 84),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1337,(R Z6011 u108 108),Z1337,Z1337⟩,⟨Z2211,(R Z7121 u104 104),Z2211,Z2211⟩,Z3536⟩,⟨⟨(R u79 Z658 79),(R Z5248 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1481,(R Z6220 u18 18),Z1481,Z1481⟩,⟨(R u49 Z2597 49),(R Z7268 u18 18),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3799⟩⟩,⟨⟨⟨Z141,Z4514,Z141,Z141⟩,⟨(R (R Z914 u84 84) u114 114),Z5522,(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z1800,(R Z6676 u108 108),Z1800,Z1800⟩,⟨(R u106 Z3007 106),(R Z7850 u116 116),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4937 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1236,(R (R Z5775 u48 48) u112 112),Z1236,Z1236⟩,⟨Z2002,(R Z6901 u18 18),Z2002,Z2002⟩,(R u127 Z3255 127)⟩,⟨⟨(R u15 Z531 15),(R (R Z5134 u48 48) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1387,(R Z6075 u104 104),Z1387,Z1387⟩,⟨Z2262,(R Z7184 u18 18),Z2262,Z2262⟩,Z3614⟩,⟨⟨Z707,(R (R Z5284 u84 84) u126 126),Z707,Z707⟩,⟨Z1506,Z6292,Z1506,Z1506⟩,⟨Z2669,(R Z7302 u108 108),Z2669,Z2669⟩,Z3862⟩⟩,⟨⟨⟨Z185,Z4762,Z185,Z185⟩,⟨(R Z967 u84 84),(R (R Z5582 u48 48) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1836,Z6722,Z1836,Z1836⟩,Z3071⟩,⟨⟨(R Z379 u24 24),Z4982,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1287,(R (R Z5812 u48 48) u112 112),Z1287,Z1287⟩,⟨Z2049,(R Z6975 u104 104),Z2049,Z2049⟩,(R (R Z3316 u112 112) u126 126)⟩,⟨⟨Z583,(R (R Z5168 u48 48) u112 112),Z583,Z583⟩,⟨Z1404,Z6139,Z1404,Z1404⟩,⟨Z2356,(R Z7219 u18 18),Z2356,Z2356⟩,Z3666⟩,⟨⟨Z723,(R Z5329 u86 86),Z723,Z723⟩,⟨Z1529,Z6491,Z1529,Z1529⟩,⟨(R u118 (R (R Z2802 u86 86) u114 114) 118),(R Z7657 u116 116),(R u118 (R (R Z2802 u86 86) u114 114) 118),(R u118 (R (R Z2802 u86 86) u114 114) 118)⟩,(R (R Z3959 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u97 97),(R Z4186 u126 126),(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u79 Z751 79),(R Z5374 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1630 u24 24),(R Z6603 u104 104),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2881 u24 24) u54 54),(R Z7714 u104 104),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4858 u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1075,(R Z5662 u126 126),Z1075,Z1075⟩,⟨Z1913,(R (R Z6761 u18 18) u116 116),Z1913,Z1913⟩,(R u63 Z3128 63)⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5053 u48 48) u112 112) u126 126),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1324,Z5911,Z1324,Z1324⟩,⟨(R u106 Z2168 106),(R Z7045 u18 18),(R u106 Z2168 106),(R u106 Z2168 106)⟩,Z3463⟩,⟨⟨(R Z617 u108 108),(R (R (R Z5218 u48 48) u84 84) u112 112),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1439,(R Z6200 u18 18),Z1439,Z1439⟩,⟨(R u49 Z2515 49),(R Z7244 u18 18),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3730⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4374,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u79 Z790 79),(R (R Z5439 u48 48) u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1765,(R (R Z6642 u104 104) u116 116),Z1765,Z1765⟩,⟨(R u113 Z2953 113),(R Z7808 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z295,(R Z4923 u84 84),Z295,Z295⟩,⟨Z1181,(R (R Z5743 u48 48) u112 112),Z1181,Z1181⟩,⟨Z1959,(R Z6851 u108 108),Z1959,Z1959⟩,(R u63 Z3239 63)⟩,⟨⟨Z499,(R Z5078 u86 86),Z499,Z499⟩,⟨Z1341,(R Z6019 u116 116),Z1341,Z1341⟩,⟨Z2229,(R Z7154 u104 104),Z2229,Z2229⟩,Z3553⟩,⟨⟨Z671,(R Z5258 u84 84),Z671,Z671⟩,⟨Z1492,(R Z6232 u18 18),Z1492,Z1492⟩,⟨(R u113 Z2632 113),(R (R (R Z7273 u18 18) u104 104) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3829⟩⟩,⟨⟨⟨Z159,(R (R Z4606 u48 48) u112 112),Z159,Z159⟩,⟨Z923,Z5536,Z923,Z923⟩,⟨(R Z1813 u97 97),(R Z6686 u108 108),(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u63 Z3025 63)⟩,⟨⟨(R u79 Z341 79),(R Z4942 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1260,(R (R Z5783 u48 48) u112 112),Z1260,Z1260⟩,⟨(R Z2025 u104 104),(R Z6906 u18 18),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z545 79),(R (R Z5144 u48 48) u112 112),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1392,(R Z6083 u108 108),Z1392,Z1392⟩,⟨Z2295,(R Z7190 u18 18),Z2295,Z2295⟩,Z3618⟩,⟨⟨Z711,(R (R (R Z5303 u48 48) u84 84) u112 112),Z711,Z711⟩,⟨Z1510,Z6416,Z1510,Z1510⟩,⟨(R u49 Z2719 49),(R Z7429 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3868⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4774 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z990,(R (R Z5604 u48 48) u112 112),Z990,Z990⟩,⟨(R u98 Z1848 98),(R Z6731 u18 18),(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z3091⟩,⟨⟨(R u88 Z391 88),(R (R Z4998 u48 48) u112 112),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1292,(R (R Z5828 u48 48) u112 112),Z1292,Z1292⟩,⟨(R Z2056 u48 48),Z6983,(R Z2056 u48 48),(R Z2056 u48 48)⟩,Z3320⟩,⟨⟨Z588,(R (R Z5187 u48 48) u112 112),Z588,Z588⟩,⟨Z1408,Z6148,Z1408,Z1408⟩,⟨(R (R Z2370 u42 42) u48 48),(R Z7223 u18 18),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,Z3690⟩,⟨⟨(R u15 Z730 15),(R (R Z5339 u86 86) u126 126),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1548 u86 86) u126 126),Z6520,(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R u63 Z2814 63),(R Z7667 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R (R Z4034 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4074,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z737 15),(R Z5350 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6575 u104 104),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z2834 127),(R Z7673 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4795 u48 48) u86 86) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1025,(R (R Z5621 u48 48) u112 112),Z1025,Z1025⟩,⟨Z1893,(R Z6748 u18 18),Z1893,Z1893⟩,Z3097⟩,⟨⟨(R u1 Z414 1),Z5015,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1301,Z5855,Z1301,Z1301⟩,⟨(R Z2107 u42 42),(R Z7006 u116 116),(R Z2107 u42 42),(R Z2107 u42 42)⟩,Z3357⟩,⟨⟨Z594,(R (R Z5195 u84 84) u86 86),Z594,Z594⟩,⟨Z1413,(R Z6159 u116 116),Z1413,Z1413⟩,⟨(R (R Z2398 u112 112) u126 126),(R Z7230 u18 18),(R (R Z2398 u112 112) u126 126),(R (R Z2398 u112 112) u126 126)⟩,Z3701⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4230 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z757 79),(R (R (R Z5386 u48 48) u86 86) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u88 Z1647 88),(R Z6612 u108 108),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u118 (R u88 Z2889 88) 118),(R Z7726 u108 108),(R u118 (R u88 Z2889 88) 118),(R u118 (R u88 Z2889 88) 118)⟩⟩,⟨⟨Z262,Z4866,Z262,Z262⟩,⟨Z1129,(R (R Z5694 u48 48) u112 112),Z1129,Z1129⟩,⟨(R Z1922 u97 97),(R Z6815 u116 116),(R Z1922 u97 97),(R Z1922 u97 97)⟩,(R u127 Z3165 127)⟩,⟨⟨(R Z483 u42 42),(R Z5061 u84 84),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1329,Z5968,Z1329,Z1329⟩,⟨(R u106 (R u98 Z2179 98) 106),Z7070,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,Z3514⟩,⟨⟨(R u15 Z634 15),(R Z5232 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1446 u84 84),(R Z6211 u18 18),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u113 Z2533 113),(R Z7259 u18 18),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4450,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5484 u48 48) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1788,(R Z6656 u108 108),Z1788,Z1788⟩,⟨Z2965,(R (R Z7826 u104 104) u108 108),Z2965,Z2965⟩⟩,⟨⟨Z300,(R Z4928 u84 84),Z300,Z300⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z5755,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u118 Z1970 118),(R Z6871 u116 116),(R u118 Z1970 118),(R u118 Z1970 118)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u106 Z504 106),Z5104,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1370,(R Z6036 u18 18),Z1370,Z1370⟩,⟨(R Z2237 u108 108),(R Z7176 u18 18),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3577⟩,⟨⟨Z691,(R (R Z5267 u84 84) u126 126),Z691,Z691⟩,⟨Z1499,(R Z6267 u104 104),Z1499,Z1499⟩,⟨(R Z2645 u116 116),(R Z7282 u18 18),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3847⟩⟩,⟨⟨⟨Z167,(R (R Z4714 u48 48) u112 112),Z167,Z167⟩,⟨Z960,(R Z5550 u126 126),Z960,Z960⟩,⟨Z1823,(R Z6706 u116 116),Z1823,Z1823⟩,(R u127 Z3051 127)⟩,⟨⟨Z353,Z4966,Z353,Z353⟩,⟨Z1268,Z5791,Z1268,Z1268⟩,⟨Z2034,(R (R Z6912 u18 18) u108 108),Z2034,Z2034⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z557 79),Z5154,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1397,Z6099,Z1397,Z1397⟩,⟨Z2326,(R (R Z7197 u18 18) u108 108),Z2326,Z2326⟩,Z3645⟩,⟨⟨Z716,(R (R Z5311 u84 84) u126 126),Z716,Z716⟩,⟨Z1515,Z6464,Z1515,Z1515⟩,⟨(R u113 Z2738 113),Z7634,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4118 u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u79 Z744 79),(R (R (R Z5359 u48 48) u86 86) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6583 u108 108),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 Z2846 127),Z7684,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4828,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1064,(R (R Z5643 u48 48) u112 112),Z1064,Z1064⟩,⟨Z1899,(R Z6753 u18 18),Z1899,Z1899⟩,(R Z3119 u116 116)⟩,⟨⟨(R u65 Z434 65),(R (R Z5025 u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1315,(R (R Z5863 u48 48) u112 112),Z1315,Z1315⟩,⟨(R u106 Z2112 106),(R (R Z7028 u108 108) u116 116),(R u106 Z2112 106),(R u106 Z2112 106)⟩,Z3412⟩,⟨⟨Z605,(R (R Z5199 u84 84) u86 86),Z605,Z605⟩,⟨Z1424,(R Z6172 u18 18),Z1424,Z1424⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7234 u18 18),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4246 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u15 Z763 15),(R (R (R Z5404 u48 48) u86 86) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6628,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2921 49),(R (R Z7777 u104 104) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z277,(R (R Z4894 u48 48) u112 112),Z277,Z277⟩,⟨(R Z1154 u24 24),(R (R Z5713 u48 48) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1928,(R Z6826 u116 116),Z1928,Z1928⟩,(R Z3199 u54 54)⟩,⟨⟨(R u106 Z489 106),(R Z5067 u84 84),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1334,(R Z6003 u104 104),Z1334,Z1334⟩,⟨(R (R u106 Z2185 106) u108 108),Z7110,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,Z3530⟩,⟨⟨(R u79 Z648 79),(R (R (R Z5243 u48 48) u84 84) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1478,(R (R Z6216 u18 18) u108 108),Z1478,Z1478⟩,⟨(R (R u113 (R Z2540 u97 97) 113) u114 114),(R (R Z7265 u18 18) u104 104),(R (R u113 (R Z2540 u97 97) 113) u114 114),(R (R u113 (R Z2540 u97 97) 113) u114 114)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4498 u48 48) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5515,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1797,Z6671,Z1797,Z1797⟩,⟨(R u106 Z2994 106),(R (R Z7843 u108 108) u116 116),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4934 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5763,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z1989,Z6889,Z1989,Z1989⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z518 15),Z5127,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1377,Z6068,Z1377,Z1377⟩,⟨Z2250,(R (R Z7181 u18 18) u104 104),Z2250,Z2250⟩,Z3593⟩,⟨⟨Z704,(R Z5275 u84 84),Z704,Z704⟩,⟨Z1503,Z6280,Z1503,Z1503⟩,⟨Z2666,(R (R Z7287 u18 18) u116 116),Z2666,Z2666⟩,Z3859⟩⟩,⟨⟨⟨Z178,(R (R Z4747 u48 48) u112 112),Z178,Z178⟩,⟨(R Z964 u84 84),(R (R Z5573 u48 48) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1827,Z6715,Z1827,Z1827⟩,(R u127 Z3062 127)⟩,⟨⟨(R Z376 u24 24),(R (R Z4975 u48 48) u112 112),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1283,Z5805,Z1283,Z1283⟩,⟨Z2042,Z6920,Z2042,Z2042⟩,(R u127 Z3295 127)⟩,⟨⟨Z579,Z5160,Z579,Z579⟩,⟨Z1401,Z6128,Z1401,Z1401⟩,⟨Z2345,(R Z7215 u18 18),Z2345,Z2345⟩,Z3661⟩,⟨⟨Z720,(R Z5324 u86 86),Z720,Z720⟩,⟨Z1519,(R Z6476 u108 108),Z1519,Z1519⟩,⟨(R u118 Z2782 118),(R Z7640 u116 116),(R u118 Z2782 118),(R u118 Z2782 118)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4142,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z748 79),(R (R (R Z5369 u48 48) u86 86) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1627 u24 24),(R Z6591 u116 116),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u127 Z2852 127),(R Z7707 u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4848 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1071 u86 86),Z5653,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1906,(R Z6758 u18 18),Z1906,Z1906⟩,(R (R Z3123 u108 108) u116 116)⟩,⟨⟨(R u65 Z446 65),(R (R Z5047 u48 48) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1320,(R (R Z5869 u48 48) u112 112),Z1320,Z1320⟩,⟨Z2121,(R Z7041 u18 18),Z2121,Z2121⟩,Z3434⟩,⟨⟨(R Z614 u108 108),(R (R Z5206 u84 84) u86 86),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1432,(R Z6188 u18 18),Z1432,Z1432⟩,⟨(R u49 Z2509 49),(R Z7240 u18 18),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3726⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R (R Z4298 u48 48) u86 86) u112 112),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u79 Z786 79),(R (R (R (R Z5414 u48 48) u86 86) u112 112) u126 126),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u106 (R u98 Z1753 98) 106),(R (R Z6636 u104 104) u108 108),(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R u113 Z2946 113),(R Z7787 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z288,Z4911,Z288,Z288⟩,⟨(R u88 Z1161 88),(R Z5724 u126 126),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u118 (R u98 Z1956 98) 118),Z6835,(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,(R u63 Z3233 63)⟩,⟨⟨Z496,(R (R Z5072 u84 84) u126 126),Z496,Z496⟩,⟨Z1338,(R Z6012 u108 108),Z1338,Z1338⟩,⟨Z2212,(R Z7123 u108 108),Z2212,Z2212⟩,Z3538⟩,⟨⟨(R u79 Z659 79),(R Z5253 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1482,(R (R Z6222 u18 18) u116 116),Z1482,Z1482⟩,⟨(R u49 Z2598 49),(R (R Z7269 u18 18) u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3823⟩⟩,⟨⟨⟨Z148,(R (R Z4538 u48 48) u112 112),Z148,Z148⟩,⟨(R (R Z915 u86 86) u114 114),(R (R Z5528 u48 48) u112 112),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,⟨Z1808,(R (R Z6678 u108 108) u116 116),Z1808,Z1808⟩,(R (R Z3013 u114 114) u126 126)⟩,⟨⟨(R u79 Z334 79),(R Z4938 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1242,Z5777,Z1242,Z1242⟩,⟨Z2015,(R Z6902 u18 18),Z2015,Z2015⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z539 79),(R Z5137 u126 126),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1388,(R Z6076 u104 104),Z1388,Z1388⟩,⟨(R (R Z2263 u42 42) u48 48),(R (R Z7185 u18 18) u116 116),(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,Z3615⟩,⟨⟨Z708,(R (R (R Z5288 u48 48) u84 84) u112 112),Z708,Z708⟩,⟨Z1507,(R Z6323 u104 104),Z1507,Z1507⟩,⟨Z2670,(R Z7338 u108 108),Z2670,Z2670⟩,Z3863⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4764 u48 48) u112 112),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z978,(R (R (R Z5583 u48 48) u112 112) u126 126),Z978,Z978⟩,⟨Z1837,(R Z6726 u108 108),Z1837,Z1837⟩,Z3085⟩,⟨⟨(R u88 Z382 88),(R (R Z4987 u48 48) u112 112),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1288,(R (R (R Z5813 u48 48) u112 112) u126 126),Z1288,Z1288⟩,⟨(R Z2051 u48 48),(R Z6977 u108 108),(R Z2051 u48 48),(R Z2051 u48 48)⟩,Z3317⟩,⟨⟨Z585,(R (R Z5179 u48 48) u112 112),Z585,Z585⟩,⟨Z1405,Z6140,Z1405,Z1405⟩,⟨Z2357,(R (R Z7220 u18 18) u104 104),Z2357,Z2357⟩,Z3668⟩,⟨⟨(R u15 Z726 15),(R Z5330 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1532,Z6492,Z1532,Z1532⟩,⟨(R (R u118 (R (R Z2804 u86 86) u114 114) 118) u126 126),(R Z7660 u104 104),(R (R u118 (R (R Z2804 u86 86) u114 114) 118) u126 126),(R (R u118 (R (R Z2804 u86 86) u114 114) 118) u126 126)⟩,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4198 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z752 79),(R (R (R Z5378 u48 48) u86 86) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1631 u24 24),(R Z6604 u104 104),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2882 u24 24) u54 54),(R (R Z7715 u104 104) u116 116),(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨Z244,Z4859,Z244,Z244⟩,⟨Z1084,(R (R Z5668 u48 48) u112 112),Z1084,Z1084⟩,⟨Z1917,(R Z6763 u18 18),Z1917,Z1917⟩,(R u63 Z3140 63)⟩,⟨⟨(R u65 Z452 65),Z5054,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1325,Z5955,Z1325,Z1325⟩,⟨(R u106 Z2169 106),(R (R Z7046 u18 18) u104 104),(R u106 Z2169 106),(R u106 Z2169 106)⟩,Z3465⟩,⟨⟨Z618,(R Z5223 u84 84),Z618,Z618⟩,⟨(R Z1441 u84 84),(R Z6203 u18 18),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u49 Z2518 49),(R (R Z7245 u18 18) u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4406 u48 48) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u79 Z792 79),(R (R Z5460 u48 48) u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1770,(R (R Z6643 u104 104) u116 116),Z1770,Z1770⟩,⟨(R u113 Z2955 113),(R (R Z7809 u108 108) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4924 u84 84),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u88 Z1216 88),(R (R Z5747 u48 48) u112 112),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u118 Z1960 118),Z6852,(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u106 Z500 106),(R Z5079 u86 86),(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1356,Z6027,Z1356,Z1356⟩,⟨Z2230,(R Z7163 u108 108),Z2230,Z2230⟩,Z3561⟩,⟨⟨Z681,(R Z5259 u84 84),Z681,Z681⟩,⟨Z1494,Z6244,Z1494,Z1494⟩,⟨(R u113 Z2633 113),(R (R Z7274 u18 18) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3830⟩⟩,⟨⟨⟨Z160,Z4630,Z160,Z160⟩,⟨Z924,(R (R Z5538 u48 48) u112 112),Z924,Z924⟩,⟨(R Z1814 u97 97),(R Z6687 u108 108),(R Z1814 u97 97),(R Z1814 u97 97)⟩,(R u63 Z3037 63)⟩,⟨⟨(R u79 Z343 79),(R Z4944 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1262,(R (R Z5784 u48 48) u112 112),Z1262,Z1262⟩,⟨(R Z2027 u104 104),(R Z6908 u18 18),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z550 79),(R Z5147 u126 126),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1393,(R Z6084 u108 108),Z1393,Z1393⟩,⟨Z2300,(R Z7191 u18 18),Z2300,Z2300⟩,Z3619⟩,⟨⟨Z712,(R Z5305 u84 84),Z712,Z712⟩,⟨Z1511,(R Z6431 u108 108),Z1511,Z1511⟩,⟨(R u118 (R u113 Z2727 113) 118),(R Z7456 u108 108),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩,Z3873⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4775 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R Z991 u18 18) u24 24),Z5606,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),Z6737,(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,Z3093⟩,⟨⟨(R u88 Z393 88),Z5002,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1294,(R (R Z5832 u48 48) u112 112),Z1294,Z1294⟩,⟨Z2083,Z6984,Z2083,Z2083⟩,Z3324⟩,⟨⟨Z589,(R (R Z5188 u48 48) u112 112),Z589,Z589⟩,⟨Z1409,(R Z6151 u108 108),Z1409,Z1409⟩,⟨(R u106 Z2379 106),(R (R Z7224 u18 18) u116 116),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3691⟩,⟨⟨(R u15 Z731 15),(R Z5341 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1549 u126 126),Z6531,(R Z1549 u126 126),(R Z1549 u126 126)⟩,⟨(R u63 Z2815 63),(R (R Z7668 u104 104) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z4050⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30291 ok30291)
