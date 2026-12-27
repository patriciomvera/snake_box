import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s35751 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 9932603412) (lf 57349)) (node (lf 86441664369572614215221262) (lf 16107044899) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630403) (lf 918820093944234012) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 105013293056020) (lf 1892455) (lf 1892455))) (node (node (lf 13745036271621) (lf 3424565) (lf 1098987168514752548) (lf 13745036271621)) (node (lf 12550791339) (lf 109964249989192) (lf 12550791339) (lf 12550791339)) (node (lf 99740291179273090748661770) (lf 117661435084876) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177963) (lf 115455096930364) (lf 16175177963) (lf 16175177963))) (node (node (lf 5301723143) (lf 3514795) (lf 882806686598266936) (lf 5301723143)) (node (lf 31339638579237) (lf 138548129792016) (lf 31339638579237) (lf 31339638579237)) (node (lf 2007251) (lf 8855419039062914973748) (lf 2007251) (lf 2007251)) (node (lf 68727597867123) (lf 666607517547266056) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5838659591) (lf 107212852920344) (lf 7748542345840383574084) (lf 5838659591)) (node (lf 11511308769138242404404) (lf 1008911876090232856) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 2072781) (lf 1135019264605880396) (lf 2072781) (lf 2072781)) (node (lf 68727732084845) (lf 9395535884) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 1335431) (lf 3490065) (lf 9932832788) (lf 1335431)) (node (lf 4362346525) (lf 1008913530592428078) (lf 4362346525) (lf 4362346525)) (node (lf 47834058006599) (lf 131953073193006) (lf 47834058006599) (lf 47834058006599)) (node (lf 15503777959) (lf 107764957872164) (lf 15503777959) (lf 15503777959))) (node (node (lf 1138699) (lf 3375425) (lf 101166210285606) (lf 1138699)) (node (lf 11142328850567594852390) (lf 981902379597906006) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1679437) (lf 14630715482) (lf 1679437) (lf 1679437)) (node (lf 7449927727) (lf 1098986074036666436) (lf 7449927727) (lf 7449927727))) (node (node (lf 1224988445433233416) (lf 3285391) (lf 111063023042616) (lf 1224988445433233416)) (node (lf 64325524299797) (lf 8043744265628499492880) (lf 64325524299797) (lf 64325524299797)) (node (lf 47834326425623) (lf 918836586618650682) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023543) (lf 93467615510536) (lf 2023543) (lf 2023543))) (node (node (lf 48932092846089) (lf 123156241842200) (lf 8707773038774536716358) (lf 48932092846089)) (node (lf 94905178124558541550600218) (lf 1135020364117164056) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12987084341976450662432) (lf 105012756471820) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1153060609606975724) (lf 891789696731414540) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 4630683653) (lf 3522845) (lf 11945787428) (lf 4630683653)) (node (lf 352291) (lf 1008913531129298998) (lf 352291) (lf 352291)) (node (lf 7896134315035445444742) (lf 109963377180726) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131957033582792) (lf 882810541734133802) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 13624500363) (lf 3293511) (lf 7231952432688632627242) (lf 13624500363)) (node (lf 16174669969) (lf 1135039058432458864) (lf 16174669969) (lf 16174669969)) (node (lf 130305886822541) (lf 8265060175009817395246) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577380161132323242088) (lf 15570108511) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5570453523) (lf 3506553) (lf 13153894460) (lf 5570453523)) (node (lf 65424767508519) (lf 11677319192) (lf 65424767508519) (lf 65424767508519)) (node (lf 66526426882073) (lf 9298077853035035983936) (lf 66526426882073) (lf 66526426882073)) (node (lf 66528440393833) (lf 1062924286098374664) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14698127515) (lf 918823944650850332) (lf 9002956974950468698186) (lf 14698127515)) (node (lf 68723839311925) (lf 117658213859356) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925349) (lf 909832137216704520) (lf 1925349) (lf 1925349)) (node (lf 2056383) (lf 909804096448970764) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4764917767) (lf 3260711) (lf 5906071588) (lf 4764917767)) (node (lf 10847144907794593103878) (lf 927848738507571264) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 110514274869385) (lf 113262583201856) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846250187) (lf 1062954527366152242) (lf 16846250187) (lf 16846250187))) (node (node (lf 13758472331) (lf 3359063) (lf 8707691962986127622194) (lf 13758472331)) (node (lf 102816619602099) (lf 7084252365015470014480) (lf 102816619602099) (lf 102816619602099)) (node (lf 8781650092016033906830) (lf 7527136372163099492404) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7852679219) (lf 630578717038575624) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182836931263069331474) (lf 3539327) (lf 720956) (lf 10182836931263069331474)) (node (lf 7010591510958326464662) (lf 864790088797028376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 918844283200045128) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615675) (lf 1044909887320686600) (lf 8389615675) (lf 8389615675))) (node (node (lf 10478020867438799962124) (lf 12886237248) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1564847) (lf 7084387479601361141788) (lf 1564847) (lf 1564847)) (node (lf 7852597349) (lf 105012756185100) (lf 7852597349) (lf 7852597349)) (node (lf 8657838145) (lf 81369766330388) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 155655) (lf 3178761) (lf 7453367392674450538516) (lf 155655)) (node (lf 1564833) (lf 983075) (lf 1564833) (lf 1564833)) (node (lf 11953940561512800755778) (lf 1008892086491807772) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7449927719) (lf 9932890132) (lf 7449927719) (lf 7449927719))) (node (node (lf 9740205138888510980100) (lf 3522871) (lf 14093533220) (lf 9740205138888510980100)) (node (lf 15772115115) (lf 963882483530252364) (lf 15772115115) (lf 15772115115)) (node (lf 129206509478091) (lf 13691191372) (lf 129206509478091) (lf 129206509478091)) (node (lf 16980517101) (lf 134153237332028) (lf 16980517101) (lf 16980517101))) (node (node (lf 11745239183) (lf 3228003) (lf 1044936275599523896) (lf 11745239183)) (node (lf 33538661834773) (lf 9297969740255699828752) (lf 33538661834773) (lf 33538661834773)) (node (lf 16443400341) (lf 7084387493895012302902) (lf 16443400341) (lf 16443400341)) (node (lf 13724936103172250681396) (lf 765686706262540296) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 12282159239) (lf 107214061027352) (lf 127556503011396) (lf 12282159239)) (node (lf 105565532897460) (lf 963880277192015896) (lf 105565532897460) (lf 105565532897460)) (node (lf 1135030266031079580) (lf 9298122896727891165262) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 68727329366077) (lf 1062926485121433612) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1597579) (lf 3195157) (lf 945837291514511380) (lf 1597579)) (node (lf 6509830169) (lf 918841538447507508) (lf 6509830169) (lf 6509830169)) (node (lf 56630687883271) (lf 102266661453876) (lf 56630687883271) (lf 56630687883271)) (node (lf 66528037642341) (lf 778276) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5033271307) (lf 3506497) (lf 11140562982) (lf 5033271307)) (node (lf 11745452175) (lf 117658683899990) (lf 11745452175) (lf 11745452175)) (node (lf 59928551661581) (lf 138553498501216) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194319) (lf 1044943978019749958) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956877) (lf 3482023) (lf 127555697705016) (lf 9731956877)) (node (lf 134702591025331) (lf 981863891657768976) (lf 134702591025331) (lf 134702591025331)) (node (lf 118211661586583) (lf 9298167921729048674362) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 97865662087176) (lf 8121147447) (lf 8121147447))) (node (node (lf 84628054252200188107210760) (lf 10939727896) (lf 129755660517446) (lf 84628054252200188107210760)) (node (lf 855786745484361882) (lf 1080987063388209176) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 843877) (lf 134153237332063) (lf 843877) (lf 843877)) (node (lf 1007735) (lf 1044912086343712780) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13221568645) (lf 3473695) (lf 882806686598234148) (lf 13221568645)) (node (lf 1466531) (lf 1135014320695902262) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 131953610063926) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 105014769680426) (lf 7315742763) (lf 7315742763))) (node (node (lf 42332338626571) (lf 3490125) (lf 11408998442) (lf 42332338626571)) (node (lf 131954281660560) (lf 9663873040) (lf 131954281660560) (lf 131954281660560)) (node (lf 61028197556295) (lf 7084369478396991160372) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657395039200706664) (lf 16375513183) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 12013707411) (lf 3375485) (lf 1062957271447273532) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 12885426200) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426767385) (lf 8265105220901695832128) (lf 66526426767385) (lf 66526426767385)) (node (lf 66528306077753) (lf 108860778528776) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14698111115) (lf 1008895937198424092) (lf 127557442535506) (lf 14698111115)) (node (lf 11658900736126696767540) (lf 10469965852) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1925351) (lf 945830694914506760) (lf 1925351) (lf 1925351)) (node (lf 1958079) (lf 129751768203276) (lf 1958079) (lf 1958079)))) (node (node (node (lf 10134560903) (lf 3195179) (lf 891820483057057828) (lf 10134560903)) (node (lf 127005338427527) (lf 1008911880586788928) (lf 127005338427527) (lf 127005338427527)) (node (lf 110514207752328) (lf 131954281152576) (lf 110514207752328) (lf 110514207752328)) (node (lf 1941613) (lf 909832140437930040) (lf 1941613) (lf 1941613))) (node (node (lf 10537246853) (lf 3277145) (lf 11945869362) (lf 10537246853)) (node (lf 133603213615283) (lf 95667175669776) (lf 133603213615283) (lf 133603213615283)) (node (lf 63228026183699) (lf 864790092555223092) (lf 63228026183699) (lf 63228026183699)) (node (lf 7718199347) (lf 76974940848136) (lf 7718199347) (lf 7718199347))) (node (node (lf 99516339626131) (lf 878300893047848976) (lf 127550328864828) (lf 99516339626131)) (node (lf 9076653868811560468630) (lf 1008905279020367896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101288605) (lf 8855446071655795523656) (lf 15101288605) (lf 15101288605)) (node (lf 8255135803) (lf 6789068428839538032652) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361549) (lf 13422362691) (lf 10537361549) (lf 10537361549)) (node (lf 96718788228421268288241696) (lf 837755300651417628) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693637) (lf 12818939916) (lf 7315693637) (lf 7315693637)) (node (lf 17248952545) (lf 801722101559345172) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326217) (lf 7453376399873705295892) (lf 77978150488493595035746308)) (node (lf 1826971) (lf 16912449571) (lf 1826971) (lf 1826971)) (node (lf 11953940561512599404548) (lf 100067235512366) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040927463) (lf 1044940126843371540) (lf 16040927463) (lf 16040927463))) (node (node (lf 110510650499207) (lf 3506491) (lf 16375513124) (lf 110510650499207)) (node (lf 1941675) (lf 1080976073842098252) (lf 1941675) (lf 1941675)) (node (lf 120410416439435) (lf 13825409102) (lf 120410416439435) (lf 120410416439435)) (node (lf 16980484301) (lf 13154902084) (lf 16980484301) (lf 16980484301))) (node (node (lf 11745222791) (lf 3178857) (lf 107764488110136) (lf 11745222791)) (node (lf 64324987412501) (lf 7896071233846752313360) (lf 64324987412501) (lf 64324987412501)) (node (lf 16443285653) (lf 7379562422871689527354) (lf 16443285653) (lf 16443285653)) (node (lf 16980549875) (lf 882780298319003656) (lf 16980549875) (lf 16980549875))) (node (node (lf 13745439023113) (lf 107215269134360) (lf 8560235113882099269700) (lf 13745439023113)) (node (lf 12886417588) (lf 963882476215304216) (lf 12886417588) (lf 12886417588)) (node (lf 778319) (lf 8855446079352376918102) (lf 778319) (lf 778319)) (node (lf 14020102025498824900668) (lf 6789203536828359393292) (lf 14020102025498824900668) (lf 14020102025498824900668)))) (node (node (node (lf 872488965) (lf 3375385) (lf 11140382756) (lf 872488965)) (node (lf 10805813393) (lf 1008905283517022260) (lf 10805813393) (lf 10805813393)) (node (lf 98531217821732469624815622) (lf 113261777895476) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282160193960349040712) (lf 6376063012) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5033517067) (lf 3195205) (lf 108862791794726) (lf 5033517067)) (node (lf 16040452239) (lf 1080983770423492698) (lf 16040452239) (lf 16040452239)) (node (lf 1495254455082844172) (lf 6862999539014284247086) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 16040911055) (lf 13556768842) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715081) (lf 3277173) (lf 8707809059874974351416) (lf 10805715081)) (node (lf 134152768102578) (lf 810733698323546136) (lf 134152768102578) (lf 134152768102578)) (node (lf 1108007568553951382) (lf 8855337980866691924032) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986667575) (lf 828737104132898824) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946378251) (lf 10940022812) (lf 1044943972181147718) (lf 1946378251)) (node (lf 9224227823600260169882) (lf 95667980976156) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 105012487553032) (lf 876647) (lf 876647)) (node (lf 115457138689183988937637950) (lf 7748515293456293724172) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 882786900221427845) (lf 3195173) (lf 101160975794212) (lf 882786900221427845)) (node (lf 10773348927598900822020) (lf 963877535123947578) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57730333745223) (lf 112162668904506) (lf 57730333745223) (lf 57730333745223)) (node (lf 8255266859) (lf 105015306321970) (lf 8255266859) (lf 8255266859))) (node (node (lf 42333143965709) (lf 3457359) (lf 111062083518506) (lf 42333143965709)) (node (lf 63225878454323) (lf 918813493921251344) (lf 63225878454323) (lf 63225878454323)) (node (lf 12322920488879339945998) (lf 9297978767246163886132) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175177961) (lf 1098993765584617535) (lf 16175177961) (lf 16175177961))) (node (node (lf 14161240211) (lf 3506557) (lf 108857557303356) (lf 14161240211)) (node (lf 135802102669491) (lf 14362001432) (lf 135802102669491) (lf 135802102669491)) (node (lf 12765696389844703002650) (lf 1008911877701107776) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 113643749955258445950943288) (lf 111059801817096) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 15944730714125) (lf 1134996726765027356) (lf 15838576728) (lf 15944730714125)) (node (lf 1564735) (lf 6862999529118679597084) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 1044909887320743944) (lf 1990891) (lf 1990891)) (node (lf 8658067569) (lf 1062926485121859596) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13355835527) (lf 3359023) (lf 107758045659172) (lf 13355835527)) (node (lf 1035927981061849222) (lf 105564055994432) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127556839309448) (lf 113263120072776) (lf 127556839309448) (lf 127556839309448)) (node (lf 68727060930661) (lf 105015709204536) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1171471) (lf 3490139) (lf 107764085456946) (lf 1171471)) (node (lf 133603213598867) (lf 105562780467216) (lf 133603213598867) (lf 133603213598867)) (node (lf 12470512453668770955282) (lf 8265042163909842763828) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16443662515) (lf 6272559592575707807752) (lf 16443662515) (lf 16443662515))) (node (node (lf 12147925125) (lf 878307490117713936) (lf 1099005860212703292) (lf 12147925125)) (node (lf 66524279136309) (lf 864791188308672536) (lf 66524279136309) (lf 66524279136309)) (node (lf 14698520733) (lf 927853681478058060) (lf 14698520733) (lf 14698520733)) (node (lf 16980598971) (lf 7748299120674179547148) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537312397) (lf 13690830915) (lf 10537312397) (lf 10537312397)) (node (lf 17248559289) (lf 8265006121918684200988) (lf 17248559289) (lf 17248559289)) (node (lf 6778560549) (lf 105012756414476) (lf 6778560549) (lf 6778560549)) (node (lf 3187075) (lf 801722103438393364) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335429) (lf 3326221) (lf 111060607123476) (lf 1335429)) (node (lf 8191210140627507527822) (lf 878301994572759086) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13758931077) (lf 112161863598126) (lf 13758931077) (lf 13758931077)) (node (lf 16040911047) (lf 105015306240036) (lf 16040911047) (lf 16040911047))) (node (node (lf 900799099506311300) (lf 3277117) (lf 129749620555812) (lf 900799099506311300)) (node (lf 1433647) (lf 963883583041880142) (lf 1433647) (lf 1433647)) (node (lf 8043708269824413548682) (lf 14362280022) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584211047) (lf 945863680263340100) (lf 7584211047) (lf 7584211047))) (node (node (lf 1187857) (lf 3195245) (lf 8707746009480191049784) (lf 1187857)) (node (lf 64325255864357) (lf 900799098364952592) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426915254355) (lf 864793391090106426) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104664461493) (lf 1044909887320260616) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 31338296188949) (lf 113262784528408) (lf 1062957271447437380) (lf 31338296188949)) (node (lf 67624059232299) (lf 963883575726948376) (lf 67624059232299) (lf 67624059232299)) (node (lf 1827023) (lf 1080987063925211232) (lf 1827023) (lf 1827023)) (node (lf 141304224719085) (lf 101164465455116) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1409392645) (lf 3375389) (lf 93464394285092) (lf 1409392645)) (node (lf 15101075617) (lf 864791194952532022) (lf 15101075617) (lf 15101075617)) (node (lf 127008023060679) (lf 131953475846196) (lf 127008023060679) (lf 127008023060679)) (node (lf 1080992019110461640) (lf 134153237332004) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13624254603) (lf 3342661) (lf 127554489745446) (lf 13624254603)) (node (lf 1433745) (lf 123158389522528) (lf 1433745) (lf 1433745)) (node (lf 15906480331) (lf 7527109347266800336942) (lf 15906480331) (lf 15906480331)) (node (lf 1974385) (lf 1564760) (lf 1974385) (lf 1974385))) (node (node (lf 3422724115) (lf 3277175) (lf 8707908139066776682552) (lf 3422724115)) (node (lf 134152768102548) (lf 927827290380009496) (lf 134152768102548) (lf 134152768102548)) (node (lf 66526963769431) (lf 7896125303430559924288) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781975) (lf 891787497708158984) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107389979) (lf 837759151358033948) (lf 127556905664586) (lf 6107389979)) (node (lf 33539064504349) (lf 105563585773596) (lf 33539064504349) (lf 33539064504349)) (node (lf 876579) (lf 860288693024784392) (lf 876579) (lf 876579)) (node (lf 2105535) (lf 8707754992490189996044) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2617319431) (lf 3326245) (lf 107756703416356) (lf 2617319431)) (node (lf 56628540203047) (lf 107214866939962) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166948361) (lf 12483231802) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726091) (lf 11946156082) (lf 15906726091) (lf 15906726091))) (node (node (lf 9887797112474035109892) (lf 3195219) (lf 134151828045866) (lf 9887797112474035109892)) (node (lf 92484965266054652776169490) (lf 79172890460176) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1071978770998051014) (lf 7896044232040197341236) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1990771) (lf 1062977068226936936) (lf 1990771) (lf 1990771))) (node (node (lf 15944596496403) (lf 3408255) (lf 945866977925742652) (lf 15944596496403)) (node (lf 100617327796375) (lf 983064) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698569883) (lf 7896125307828606435400) (lf 14698569883) (lf 14698569883)) (node (lf 113643749955257345633878072) (lf 129751499767816) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 33537319477269) (lf 12080144436) (lf 134156257230956) (lf 33537319477269)) (node (lf 516143) (lf 7896017197248293535772) (lf 516143) (lf 516143)) (node (lf 1990819) (lf 666609717040283660) (lf 1990819) (lf 1990819)) (node (lf 8658034785) (lf 882786895388770324) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 7305658333200028598407) (lf 3162419) (lf 13288128548) (lf 7305658333200028598407)) (node (lf 10994520702000933650442) (lf 963880284506996808) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 50032947060747) (lf 131954818023496) (lf 50032947060747) (lf 50032947060747)) (node (lf 13429734148749317144652) (lf 108856349286460) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 5301739535) (lf 3408225) (lf 11946098738) (lf 5301739535)) (node (lf 8929061900174174208146) (lf 119856431841296) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14698569875) (lf 8265060178308352278580) (lf 14698569875) (lf 14698569875)) (node (lf 16846315699) (lf 7231790284410349322248) (lf 16846315699) (lf 16846315699))) (node (node (lf 1677910023) (lf 963877532305375248) (lf 891820484265033796) (lf 1677910023)) (node (lf 35737953542169) (lf 1135009369000722456) (lf 35737953542169) (lf 35737953542169)) (node (lf 1843357) (lf 1008918474770874444) (lf 1843357) (lf 1843357)) (node (lf 16846250171) (lf 76969840771084) (lf 16846250171) (lf 16846250171))) (node (node (lf 270351) (lf 15033172003) (lf 270351) (lf 270351)) (node (lf 581699) (lf 8265042150715703230492) (lf 581699) (lf 581699)) (node (lf 16443613413) (lf 105013292859412) (lf 16443613413) (lf 16443613413)) (node (lf 3260675) (lf 828743701202665492) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 90117) (lf 3482023) (lf 81369766526996) (lf 90117)) (node (lf 1319067) (lf 16107462768) (lf 1319067) (lf 1319067)) (node (lf 1663171) (lf 9298077833243826683932) (lf 1663171) (lf 1663171)) (node (lf 7986815079) (lf 882810540257738772) (lf 7986815079) (lf 7986815079))) (node (node (lf 40133852274697) (lf 3359031) (lf 13556596772) (lf 40133852274697)) (node (lf 11745452171) (lf 1135017070347386952) (lf 11745452171) (lf 11745452171)) (node (lf 99740291233316286277107722) (lf 119860458373196) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16980484331) (lf 12818513980) (lf 16980484331) (lf 16980484331))) (node (node (lf 5301985295) (lf 3539297) (lf 909828284765143096) (lf 5301985295)) (node (lf 31339638579221) (lf 7084360451406527102992) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728661) (lf 8855446060660679245876) (lf 1728661) (lf 1728661)) (node (lf 68727597867061) (lf 8559955857719852957704) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5838921751) (lf 286744) (lf 909834882774548548) (lf 5838921751)) (node (lf 11511308765289750364184) (lf 105561169854488) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1679517) (lf 8043744299713359953998) (lf 1679517) (lf 1679517)) (node (lf 68727732084797) (lf 945832893064970252) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1597575) (lf 3522833) (lf 127553281785876) (lf 1597575)) (node (lf 6509830173) (lf 107214061633582) (lf 6509830173) (lf 6509830173)) (node (lf 56630687899719) (lf 11677925422) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870068535266164902) (lf 108864469516324) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1006739467) (lf 3408193) (lf 828753596807315494) (lf 1006739467)) (node (lf 11142328850567594852366) (lf 1008923975214694486) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928551710789) (lf 138553095848026) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449731119) (lf 909835989198389318) (lf 7449731119) (lf 7449731119))) (node (node (lf 1224996691971784716) (lf 3375473) (lf 909828285704781880) (lf 1224996691971784716)) (node (lf 64324987297813) (lf 8265105194513416765456) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151126) (lf 9298077849736501100602) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147507) (lf 765686709349597192) (lf 8121147507) (lf 8121147507))) (node (node (lf 84626873552489231146975240) (lf 123158389325848) (lf 9002920943954426413126) (lf 84626873552489231146975240)) (node (lf 102816351084699) (lf 1008923970718318616) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585337444088922144) (lf 12818571300) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1056891) (lf 9395732492) (lf 1056891) (lf 1056891)))) (node (node (node (lf 4630814725) (lf 3359007) (lf 97862440861732) (lf 4630814725)) (node (lf 417827) (lf 1080963977066709046) (lf 417827) (lf 417827)) (node (lf 8486430125394151096454) (lf 112162400469046) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131957033566408) (lf 891817740988891178) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 7453250302387237781643) (lf 3342663) (lf 101166478721066) (lf 7453250302387237781643)) (node (lf 1581201) (lf 1135039060579942512) (lf 1581201) (lf 1581201)) (node (lf 15906480269) (lf 9298077843139431333934) (lf 15906480269) (lf 15906480269)) (node (lf 1657386792662171752) (lf 15839256684) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 82814444134824463330082835) (lf 3539321) (lf 945863679390810172) (lf 82814444134824463330082835)) (node (lf 30239992635415) (lf 12080021528) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769417) (lf 7896134310629814681664) (lf 66526963769417) (lf 66526963769417)) (node (lf 66528440393785) (lf 7305793433487435923464) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12550627475) (lf 918841536836894748) (lf 1062960569982320714) (lf 12550627475)) (node (lf 68723839311901) (lf 119857237147676) (lf 68723839311901) (lf 68723839311901)) (node (lf 1990885) (lf 12818907144) (lf 1990885) (lf 1990885)) (node (lf 2023663) (lf 115458116829196) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4765048839) (lf 3309863) (lf 127550328635428) (lf 4765048839)) (node (lf 10847144912192639614982) (lf 963875884313002048) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128106595147913) (lf 117660629778496) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846250155) (lf 1098983324385181746) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731940485) (lf 3424599) (lf 9002839868166017318962) (lf 9731940485)) (node (lf 100617462112403) (lf 7895909104260166680592) (lf 100617462112403) (lf 100617462112403)) (node (lf 1728595) (lf 7600923348458071916596) (lf 1728595) (lf 1728595)) (node (lf 7986896979) (lf 6789032397843495747592) (lf 7986896979) (lf 7986896979))) (node (node (lf 10182836929063844724740) (lf 107212047581200) (lf 15570108476) (lf 10182836929063844724740)) (node (lf 9076653869361651925158) (lf 900818886352863256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843419) (lf 9298077857433082495048) (lf 1843419) (lf 1843419)) (node (lf 8255332443) (lf 1062924286098604040) (lf 8255332443) (lf 8255332443))) (node (node (lf 10478020867438799912972) (lf 12885450816) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1581121) (lf 7379535384781250838556) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 76972189777932) (lf 7047258181) (lf 7047258181)) (node (lf 17249050865) (lf 91269397528596) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 155659) (lf 3211529) (lf 107762072190996) (lf 155659)) (node (lf 1269911) (lf 1335416) (lf 1269911) (lf 1269911)) (node (lf 11953832472922519257092) (lf 9298167905236374257692) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7986798663) (lf 945860935041040404) (lf 7986798663) (lf 7986798663))) (node (node (lf 9740205143286557491204) (lf 3277113) (lf 720932) (lf 9740205143286557491204)) (node (lf 15771984011) (lf 981896882039767116) (lf 15771984011) (lf 15771984011)) (node (lf 113813212455051) (lf 138552156323916) (lf 113813212455051) (lf 113813212455051)) (node (lf 16175177933) (lf 891820491177246788) (lf 16175177933) (lf 16175177933))) (node (node (lf 13892722831) (lf 3260771) (lf 1062950674377441336) (lf 13892722831)) (node (lf 64325524299827) (lf 7084369458605781860368) (lf 64325524299827) (lf 64325524299827)) (node (lf 2007237) (lf 7527109351664846848054) (lf 2007237) (lf 2007237)) (node (lf 13724918087124272316468) (lf 801715503818375176) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 14429642887) (lf 107214463729688) (lf 129755526299716) (lf 14429642887)) (node (lf 105565532897460) (lf 1008916274136809496) (lf 105565532897460) (lf 105565532897460)) (node (lf 794719) (lf 981897976518230094) (lf 794719) (lf 794719)) (node (lf 14020102025499227619436) (lf 1098955282677268492) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 1597587) (lf 3277077) (lf 1062930883168370708) (lf 1597587)) (node (lf 4362346513) (lf 927848737702264884) (lf 4362346513) (lf 4362346513)) (node (lf 98531217821735768226848834) (lf 105565196386356) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66528037642313) (lf 115461539381284) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2885804043) (lf 3522881) (lf 91265371176998) (lf 2885804043)) (node (lf 16040452267) (lf 117660831383638) (lf 16040452267) (lf 16040452267)) (node (lf 1495254455082893380) (lf 16107110512) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 16175194287) (lf 1044943972181205062) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956873) (lf 3506545) (lf 129754720993336) (lf 9731956873)) (node (lf 134702322573461) (lf 1008885489422041104) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116066455) (lf 1135009369001230394) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986896951) (lf 828737102253850632) (lf 7986896951) (lf 7986896951))) (node (node (lf 84628054252200188107194376) (lf 13087211544) (lf 134153707094086) (lf 84628054252200188107194376)) (node (lf 1126004372998078634) (lf 123153356161048) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 876645) (lf 860264503768612872) (lf 876645) (lf 876645)) (node (lf 1007727) (lf 7305793435686459179020) (lf 1007727) (lf 1007727)))) (node (node (node (lf 10000375941) (lf 3490079) (lf 891813885987192868) (lf 10000375941)) (node (lf 1315079680977813508) (lf 864793393975787578) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 48933166964805) (lf 12214796342) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449960523) (lf 1044940128319766570) (lf 7449960523) (lf 7449960523))) (node (node (lf 42333143932939) (lf 3359055) (lf 7453367404769078444074) (lf 42333143932939)) (node (lf 1466419) (lf 810727101253746704) (lf 1466419) (lf 1466419)) (node (lf 43435743043599) (lf 7379517383576880857140) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192107241) (lf 115461539430482) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12013723795) (lf 3391869) (lf 1098986069003108412) (lf 12013723795)) (node (lf 93696104730989123407757334) (lf 13422362648) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12691792317210438467608) (lf 963875881427320896) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 66528305946681) (lf 7748524298456525225992) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698373275) (lf 1008913529384468508) (lf 129756465823826) (lf 14698373275)) (node (lf 11658900736126696767516) (lf 138548935098396) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1990887) (lf 74772696784904) (lf 1990887) (lf 1990887)) (node (lf 9445859000902036996286) (lf 134149814779916) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 11208302727) (lf 3244331) (lf 909834881834975268) (lf 11208302727)) (node (lf 819750800901554310) (lf 1008913531800387648) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1044945627757707400) (lf 12885884992) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727060930667) (lf 12819300408) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13758472325) (lf 3359067) (lf 97862440943666) (lf 13758472325)) (node (lf 133602810945683) (lf 98965710602256) (lf 133602810945683) (lf 133602810945683)) (node (lf 12470512453668972421186) (lf 9298023803242437673012) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577896691) (lf 630578720528236552) (lf 16577896691) (lf 16577896691))) (node (node (lf 12147925139) (lf 878301992559493136) (lf 129749620555836) (lf 12147925139)) (node (lf 1515577) (lf 1080962874132037656) (lf 1515577) (lf 1515577)) (node (lf 1794253) (lf 1008916275747618888) (lf 1794253) (lf 1794253)) (node (lf 16980599027) (lf 7231790286609372577804) (lf 16980599027) (lf 16980599027))) (node (node (lf 88521223348365) (lf 13423370312) (lf 88521223348365) (lf 88521223348365)) (node (lf 11806492703664705601568) (lf 9297996768450533867548) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7315693605) (lf 9396019212) (lf 7315693605) (lf 7315693605)) (node (lf 17248821441) (lf 7305712375291212873748) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1106053) (lf 3178765) (lf 108861583835156) (lf 1106053)) (node (lf 1237135) (lf 16912769148) (lf 1237135) (lf 1237135)) (node (lf 13758963909) (lf 102266258800686) (lf 13758963909) (lf 13758963909)) (node (lf 16577798375) (lf 1062954525352886292) (lf 16577798375) (lf 16577798375))) (node (node (lf 110510650499205) (lf 3522875) (lf 115454627168292) (lf 110510650499205)) (node (lf 15906201741) (lf 112163273244748) (lf 15906201741) (lf 15906201741)) (node (lf 129206509461643) (lf 138552290541646) (lf 129206509461643) (lf 129206509461643)) (node (lf 9298240007368016167116) (lf 13154115652) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13892706439) (lf 3211625) (lf 7748515317645549535288) (lf 13892706439)) (node (lf 33538930286629) (lf 864770301345923088) (lf 33538930286629) (lf 33538930286629)) (node (lf 134154513055892) (lf 7527136375461634375738) (lf 134154513055892) (lf 134154513055892)) (node (lf 139104664576181) (lf 891787497707962376) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 31337759301653) (lf 109964249595928) (lf 8707809066472044118084) (lf 31337759301653)) (node (lf 1531963) (lf 1008918473160097816) (lf 1531963) (lf 1531963)) (node (lf 1843423) (lf 1008923972329013334) (lf 1843423) (lf 1843423)) (node (lf 139105067245805) (lf 7231925394598193938444) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1409359877) (lf 3424537) (lf 93462515236900) (lf 1409359877)) (node (lf 12953329821) (lf 1008913530995081268) (lf 12953329821) (lf 12953329821)) (node (lf 118211393167559) (lf 117659824472116) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282196222757368004680) (lf 127556167467044) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 9597722763) (lf 3227973) (lf 111061815083046) (lf 9597722763)) (node (lf 131403384971431) (lf 119859854639194) (lf 131403384971431) (lf 131403384971431)) (node (lf 13758980293) (lf 7084360467899201519662) (lf 13758980293) (lf 13758980293)) (node (lf 16040911023) (lf 1044946177043005514) (lf 16040911023) (lf 16040911023))) (node (node (lf 720655664502898824) (lf 3309941) (lf 1044936275599753272) (lf 720655664502898824)) (node (lf 1098979476296319124) (lf 837755296490422296) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1108007568553853078) (lf 900825486644019264) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113038991888536552793096246) (lf 8560117987306438590472) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 3959660571) (lf 10469531676) (lf 8707908146763358076998) (lf 3959660571)) (node (lf 35738222026805) (lf 98966515908636) (lf 35738222026805) (lf 35738222026805)) (node (lf 942183) (lf 74773166325768) (lf 942183) (lf 942183)) (node (lf 2105595) (lf 882782498684698636) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1105927) (lf 3227941) (lf 1044936275599491108) (lf 1105927)) (node (lf 10773348927598900822020) (lf 1008908582051905594) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48933166964745) (lf 117660227125306) (lf 48933166964745) (lf 48933166964745)) (node (lf 7181262891) (lf 882810542271004722) (lf 7181262891) (lf 7181262891))) (node (node (lf 9887580933094851559428) (lf 3490127) (lf 9002920928561263624234) (lf 9887580933094851559428)) (node (lf 63225878470707) (lf 963849490866044944) (lf 63225878470707) (lf 63225878470707)) (node (lf 12322920488879339913230) (lf 7084387492795500675124) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 17248952557) (lf 1098993770618060882) (lf 17248952557) (lf 17248952557))) (node (node (lf 14161436819) (lf 3539325) (lf 1044943972181000252) (lf 14161436819)) (node (lf 101717107859607) (lf 14630469656) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765696389844702937114) (lf 9298167925027583557696) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 113643749955258445950812216) (lf 115457848393736) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 33537051025429) (lf 11678277678) (lf 16375513176) (lf 33537051025429)) (node (lf 532543) (lf 7084360458003596869660) (lf 532543) (lf 532543)) (node (lf 1925315) (lf 1062954524547579912) (lf 1925315) (lf 1925315)) (node (lf 8658067553) (lf 8707908114877520871436) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11208417415) (lf 3457327) (lf 1044942872669356068) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 107215269593152) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663051) (lf 117661166649416) (lf 1663051) (lf 1663051)) (node (lf 68727060930637) (lf 1044940129259290680) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1140973579) (lf 3539291) (lf 882803389405626418) (lf 1140973579)) (node (lf 6863008549520194945170) (lf 109960827043856) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698602707) (lf 9298059832039456702516) (lf 14698602707) (lf 14698602707)) (node (lf 16577880275) (lf 6567707497755597504520) (lf 16577880275) (lf 16577880275))) (node (node (lf 810733704834072708) (lf 918823943845543952) (lf 7453376426261984362564) (lf 810733704834072708)) (node (lf 35737953558553) (lf 900819985864507416) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980336797) (lf 8265105227498765598796) (lf 16980336797) (lf 16980336797)) (node (lf 16846315739) (lf 666609716570521612) (lf 16846315739) (lf 16846315739))) (node (node (lf 720662262378037388) (lf 13825761358) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1153027620231119008) (lf 864776898415689756) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906709733) (lf 76972190007308) (lf 15906709733) (lf 15906709733)) (node (lf 3195139) (lf 828743699323617300) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1597573) (lf 3375377) (lf 7748542319452104507412) (lf 1597573)) (node (lf 1318945) (lf 878307492130979886) (lf 1318945) (lf 1318945)) (node (lf 15369543813) (lf 113261375242286) (lf 15369543813) (lf 15369543813)) (node (lf 16040911015) (lf 105015708942372) (lf 16040911015) (lf 16040911015))) (node (node (lf 109960357789828) (lf 3309885) (lf 1062977062656868388) (lf 109960357789828)) (node (lf 25841409253391) (lf 1008919579315667022) (lf 25841409253391) (lf 25841409253391)) (node (lf 8634004080183119200394) (lf 138552827412566) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584211023) (lf 107764958036036) (lf 7584211023) (lf 7584211023))) (node (node (lf 9346855575561) (lf 3244397) (lf 9002893914660080746552) (lf 9346855575561)) (node (lf 64325255864341) (lf 7896125277042280857616) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106587159) (lf 9298059835337991585850) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980549813) (lf 1062924286098178056) (lf 16980549813) (lf 16980549813))) (node (node (lf 31337759285257) (lf 117658683621400) (lf 8707908145663846449220) (lf 31337759285257)) (node (lf 32439015923739) (lf 981897974504865816) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843297) (lf 9298240000213807661152) (lf 1843297) (lf 1843297)) (node (lf 17249050869) (lf 828739303156154380) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 2483134469) (lf 3391773) (lf 828760191729549348) (lf 2483134469)) (node (lf 1008911880453062800) (lf 878307492667850806) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 118210990497927) (lf 12080578612) (lf 118210990497927) (lf 118210990497927)) (node (lf 131957033582820) (lf 12819152934) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 13624270987) (lf 3162439) (lf 129753513033766) (lf 13624270987)) (node (lf 1974447) (lf 1135030264486920288) (lf 1974447) (lf 1974447)) (node (lf 13758980237) (lf 7896071250339426730030) (lf 13758980237) (lf 13758980237)) (node (lf 62129856946281) (lf 778328) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5570207763) (lf 3375481) (lf 9003074058645175894072) (lf 5570207763)) (node (lf 1499191) (lf 1008892084880637976) (lf 1499191) (lf 1499191)) (node (lf 53332287348761) (lf 8265060184905422045248) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577781943) (lf 909801896486076424) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361555) (lf 864780749122306076) (lf 129755928952906) (lf 10537361555)) (node (lf 68723570860085) (lf 109961632350236) (lf 68723570860085) (lf 68723570860085)) (node (lf 942115) (lf 105012487749640) (lf 942115) (lf 942115)) (node (lf 2056439) (lf 9002902897670079692812) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4764803079) (lf 3162407) (lf 111055640952868) (lf 4764803079)) (node (lf 56628003266567) (lf 1135009371618508858) (lf 56628003266567) (lf 56628003266567)) (node (lf 57729259970569) (lf 138550948364346) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726059) (lf 945860937054306354) (lf 15906726059) (lf 15906726059))) (node (node (lf 9887797112474236461060) (lf 3277139) (lf 828760191998033970) (lf 9887797112474236461060)) (node (lf 92487031319406406334308386) (lf 1134986279256260624) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 999912930287337614) (lf 8264979113515059462196) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7986913395) (lf 1099005865245966440) (lf 7986913395) (lf 7986913395))) (node (node (lf 29139004497941) (lf 3441023) (lf 111056580591676) (lf 29139004497941)) (node (lf 135801968418983) (lf 16912449560) (lf 135801968418983) (lf 135801968418983)) (node (lf 16846119115) (lf 8043699260418551283784) (lf 16846119115) (lf 16846119115)) (node (lf 2056315) (lf 134149546344456) (lf 2056315) (lf 2056315))) (node (node (lf 33537050976269) (lf 12215148598) (lf 1098993765584666706) (lf 33537050976269)) (node (lf 1581247) (lf 8264952078723155656732) (lf 1581247) (lf 1581247)) (node (lf 8929278100447367282850) (lf 76972189581324) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034753) (lf 891794094777729044) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1122313) (lf 3227955) (lf 945864778902454308) (lf 1122313)) (node (lf 10994736881380318601250) (lf 981894683016511560) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 58829979639883) (lf 13422755912) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429788193594314408012) (lf 108864469516348) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 3154239499) (lf 3440993) (lf 127555295051826) (lf 3154239499)) (node (lf 8929061901273685835922) (lf 123154966773776) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 133605361377491) (lf 8855355988668131672116) (lf 133605361377491) (lf 133605361377491)) (node (lf 16309182643) (lf 7305577260705321746440) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691192343) (lf 1008913528579162128) (lf 8707755023276515573828) (lf 3691192343)) (node (lf 66524816023605) (lf 900825483422728216) (lf 66524816023605) (lf 66524816023605)) (node (lf 16980385997) (lf 9298167931624653324364) (lf 16980385997) (lf 16980385997)) (node (lf 16846119099) (lf 882782497342259212) (lf 16846119099) (lf 16846119099))) (node (node (lf 221207) (lf 15033720928) (lf 221207) (lf 221207)) (node (lf 614467) (lf 900805695434719260) (lf 614467) (lf 614467)) (node (lf 15906676933) (lf 81370236092436) (lf 15906676933) (lf 15906676933)) (node (lf 3285391) (lf 8707691946493453205524) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155653) (lf 3383707) (lf 1098959680723976212) (lf 155653)) (node (lf 1319063) (lf 16107044931) (lf 1319063) (lf 1319063)) (node (lf 1728707) (lf 7896134290838605381660) (lf 1728707) (lf 1728707)) (node (lf 7047274567) (lf 909832138022010900) (lf 7047274567) (lf 7047274567))) (node (node (lf 9739988966106397196292) (lf 3424567) (lf 945866977925742628) (lf 9739988966106397196292)) (node (lf 15772016811) (lf 927853684363739212) (lf 15772016811) (lf 15772016811)) (node (lf 99740291233317385788735498) (lf 123158993305676) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906726093) (lf 6376063036) (lf 15906726093) (lf 15906726093))) (node (node (lf 9731956875) (lf 3162467) (lf 12348522552) (lf 9731956875)) (node (lf 64325255864371) (lf 7527082309176361648144) (lf 64325255864371) (lf 64325255864371)) (node (lf 16443400389) (lf 9298167918430513791028) (lf 16443400389) (lf 16443400389)) (node (lf 13724936103172250681444) (lf 8707529810309797806088) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 12282159251) (lf 1335320) (lf 115461874925636) (lf 12282159251)) (node (lf 106115288719541) (lf 1135012667535654936) (lf 106115288719541) (lf 106115288719541)) (node (lf 2072733) (lf 8265105228598277226574) (lf 2072733) (lf 2072733)) (node (lf 68727732019261) (lf 76971719819276) (lf 68727732019261) (lf 68727732019261)))) (node (node (node (lf 1204363) (lf 3391763) (lf 129752305074196) (lf 1204363)) (node (lf 2214797329) (lf 878304193998700596) (lf 2214797329) (lf 2214797329)) (node (lf 56630687948871) (lf 138550143057966) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 111063492804644) (lf 1908841) (lf 1908841))) (node (node (lf 1812045835) (lf 3440961) (lf 8707691956389057855526) (lf 1812045835)) (node (lf 11142328850567594819598) (lf 1008923977362178134) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 42336231399437) (lf 131956428636256) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194347) (lf 13289119814) (lf 16175194347) (lf 16175194347))) (node (node (lf 1224996691971784712) (lf 3441009) (lf 115461069619256) (lf 1224996691971784712)) (node (lf 93091568007182266614972436) (lf 963849493148254224) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 103367511432038939215052822) (lf 963872582892437562) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147495) (lf 8707628889501600137224) (lf 8121147495) (lf 8121147495))) (node (node (lf 84628054252200188107210772) (lf 131952334995480) (lf 13288276038) (lf 84628054252200188107210772)) (node (lf 138001260109995) (lf 1080981565829988376) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450662432) (lf 107764958093380) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1056887) (lf 945832893065166860) (lf 1056887) (lf 1056887)))) (node (node (node (lf 9463472261) (lf 3408159) (lf 1098976173398310948) (lf 9463472261)) (node (lf 1368227) (lf 1080971125167358006) (lf 1368227) (lf 1368227)) (node (lf 8486466154191170060422) (lf 119858981978166) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925227) (lf 12819185706) (lf 1925227) (lf 1925227))) (node (node (lf 1155085) (lf 3162443) (lf 828755795830571050) (lf 1155085)) (node (lf 1974465) (lf 138551552344184) (lf 1974465) (lf 1974465)) (node (lf 1062962225558880396) (lf 927837188803641390) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1657395039200723052) (lf 15838576735) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10134659219) (lf 3187075) (lf 107758045659196) (lf 10134659219)) (node (lf 65424633258023) (lf 12214255640) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287234073) (lf 927847084408291392) (lf 53332287234073) (lf 53332287234073)) (node (lf 70926621122617) (lf 107761266884616) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 14698111123) (lf 927831143905607708) (lf 1098989367538155594) (lf 14698111123)) (node (lf 68723570810909) (lf 123155772080156) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876163) (lf 9127583752) (lf 1876163) (lf 1876163)) (node (lf 2023615) (lf 9395961868) (lf 2023615) (lf 2023615)))) (node (node (node (lf 79187223900077411688054791) (lf 3326247) (lf 129749620326436) (lf 79187223900077411688054791)) (node (lf 100617059360903) (lf 963877535526600768) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595131529) (lf 119859653066816) (lf 128106595131529) (lf 128106595131529)) (node (lf 15772246187) (lf 105015708975160) (lf 15772246187) (lf 15772246187))) (node (node (lf 10537279629) (lf 3490135) (lf 882803388063383602) (lf 10537279629)) (node (lf 133602945179827) (lf 702640714760290320) (lf 133602945179827) (lf 133602945179827)) (node (lf 63228026216531) (lf 8043645206227906461748) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986896947) (lf 7231754255613330292744) (lf 7986896947) (lf 7986896947))) (node (node (lf 10182836931262867980292) (lf 734172510832263184) (lf 15838576700) (lf 10182836931262867980292)) (node (lf 9076653869361651925142) (lf 918833285130780696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101288653) (lf 8265105225299742343240) (lf 15101288653) (lf 15101288653)) (node (lf 8255332411) (lf 9003056017858387312648) (lf 8255332411) (lf 8255332411))) (node (node (lf 86322065875085) (lf 13087801408) (lf 86322065875085) (lf 86322065875085)) (node (lf 11806208975238779568160) (lf 7527109337371195686940) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047258149) (lf 882810539720867852) (lf 7047258149) (lf 7047258149)) (node (lf 17249050849) (lf 747678907909849108) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 548875) (lf 3227913) (lf 7748515297854340235284) (lf 548875)) (node (lf 1269903) (lf 983107) (lf 1269903) (lf 1269903)) (node (lf 97926681079912863791333380) (lf 1134992876326813724) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798631) (lf 945837291984273428) (lf 7986798631) (lf 7986798631))) (node (node (lf 9740205143287027277830) (lf 3359035) (lf 15570108452) (lf 9740205143287027277830)) (node (lf 8633913991695749628042) (lf 1008918479804039244) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410282221707) (lf 123159127523406) (lf 120410282221707) (lf 120410282221707)) (node (lf 16980484325) (lf 909834889686761540) (lf 16980484325) (lf 16980484325))) (node (node (lf 11745222795) (lf 3309923) (lf 1098979471933276216) (lf 11745222795)) (node (lf 29140480991253) (lf 819734305072136208) (lf 29140480991253) (lf 29140480991253)) (node (lf 1613973) (lf 7379562420672666271798) (lf 1613973) (lf 1613973)) (node (lf 13724936101522781798452) (lf 828737101985251336) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14429905047) (lf 107214597963800) (lf 134153572876356) (lf 14429905047)) (node (lf 12416630964) (lf 109959216431128) (lf 12416630964) (lf 12416630964)) (node (lf 778331) (lf 1008919574282502222) (lf 778331) (lf 778331)) (node (lf 14020102025499227619388) (lf 91268860657676) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 7158066364012550996100) (lf 3293461) (lf 1098959680724205588) (lf 7158066364012550996100)) (node (lf 6509830161) (lf 963877534721294388) (lf 6509830161) (lf 6509830161)) (node (lf 98530627489893313900199942) (lf 109963242962996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751488355205487820872) (lf 115455096930340) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 5033287691) (lf 3547567) (lf 1062940778772791334) (lf 5033287691)) (node (lf 11745419407) (lf 1135024766928781398) (lf 11745419407) (lf 11745419407)) (node (lf 1495237412451287052) (lf 138554572243056) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16040943823) (lf 1062958376529264710) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731940489) (lf 3539313) (lf 134152767569976) (lf 9731940489)) (node (lf 134702591025301) (lf 1134986279257047056) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108007568553951430) (lf 7527172407557188288576) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986798679) (lf 7231952413996934955016) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269787) (lf 138551552344088) (lf 8560235114981610897478) (lf 1269787)) (node (lf 1126004372998078618) (lf 1135030259721961496) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 942181) (lf 666607515869544456) (lf 942181) (lf 942181)) (node (lf 1007679) (lf 7453367388276404027404) (lf 1007679) (lf 1007679)))) (node (node (node (lf 13221601413) (lf 3522847) (lf 12348489764) (lf 13221601413)) (node (lf 1315106070263537698) (lf 878307492936286266) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 57729259987013) (lf 105565599039546) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960491) (lf 1098983323848310826) (lf 7449960491) (lf 7449960491))) (node (node (lf 15944059559941) (lf 3408207) (lf 107763548586026) (lf 15944059559941)) (node (lf 32439284441139) (lf 819734300642705424) (lf 32439284441139) (lf 32439284441139)) (node (lf 12322920488879339946054) (lf 8855256909476329340980) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16175194349) (lf 115455096979538) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161207443) (lf 3416479) (lf 909835981346619452) (lf 14161207443)) (node (lf 101717107957927) (lf 13690830872) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 9298122889031309770816) (lf 1794139) (lf 1794139)) (node (lf 66527500640313) (lf 891787498916200456) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8043618171440365453450) (lf 1080971123422527516) (lf 134154512400466) (lf 8043618171440365453450)) (node (lf 11658900734477227950108) (lf 7527055294175667142684) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1892547) (lf 105012487979016) (lf 1892547) (lf 1892547)) (node (lf 2105473) (lf 8707809035685718540300) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355786375) (lf 3260715) (lf 13153894436) (lf 13355786375)) (node (lf 1035927981531652258) (lf 1080969474624847936) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1044945627757707400) (lf 138551351017536) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129722712141) (lf 12348809272) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13758603405) (lf 3391835) (lf 1098976173398392882) (lf 13758603405)) (node (lf 102816619585683) (lf 100065222246416) (lf 102816619585683) (lf 102816619585683)) (node (lf 12470404365078690807826) (lf 7527172400960118521908) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16846332147) (lf 666607514057605128) (lf 16846332147) (lf 16846332147))) (node (node (lf 99516339626117) (lf 837759150552727568) (lf 134148203937852) (lf 99516339626117)) (node (lf 35737953558581) (lf 98964099989528) (lf 35737953558581) (lf 35737953558581)) (node (lf 2072795) (lf 7896134317226884448332) (lf 2072795) (lf 2072795)) (node (lf 16980599019) (lf 7305577262904345001996) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805813397) (lf 13690830883) (lf 10805813397) (lf 10805813397)) (node (lf 11806492703664705568800) (lf 7379562406379015110684) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852564549) (lf 945860934504169484) (lf 7852564549) (lf 7852564549)) (node (lf 1157563658807279808) (lf 97866467393556) (lf 1157563658807279808) (lf 1157563658807279808))))) (node (node (node (node (lf 1138821) (lf 3244301) (lf 891794095985967124) (lf 1138821)) (node (lf 1564823) (lf 16912449603) (lf 1564823) (lf 1564823)) (node (lf 15369576645) (lf 105564793733166) (lf 15369576645) (lf 15369576645)) (node (lf 15638257863) (lf 1098983322371915796) (lf 15638257863) (lf 15638257863))) (node (node (lf 79174032212100) (lf 3178813) (lf 1098993765584617508) (lf 79174032212100)) (node (lf 1941645) (lf 1135019267223158860) (lf 1941645) (lf 1941645)) (node (lf 129207314768011) (lf 123159664394326) (lf 129207314768011) (lf 129207314768011)) (node (lf 1957999) (lf 945863679390810175) (lf 1957999) (lf 1957999))) (node (node (lf 13892968591) (lf 3309929) (lf 882806687940509752) (lf 13892968591)) (node (lf 64325524332597) (lf 9298023783451228373008) (lf 64325524332597) (lf 64325524332597)) (node (lf 1761367) (lf 7896071256936496496698) (lf 1761367) (lf 1761367)) (node (lf 16443662517) (lf 9127100424) (lf 16443662517) (lf 16443662517))) (node (node (lf 48929945346069) (lf 112161125400600) (lf 9002956971651933814852) (lf 48929945346069)) (node (lf 33539064487979) (lf 1080976068271767576) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827035) (lf 9298167937122211463254) (lf 1827035) (lf 1827035)) (node (lf 16980599029) (lf 828739301277106188) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 2483101701) (lf 3490073) (lf 909820588183601188) (lf 2483101701)) (node (lf 12953329809) (lf 1080962877555081268) (lf 12953329809) (lf 12953329809)) (node (lf 127007486189767) (lf 119858847760436) (lf 127007486189767) (lf 127007486189767)) (node (lf 132506789404873) (lf 129755190755364) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10403029131) (lf 3260741) (lf 115459861659686) (lf 10403029131)) (node (lf 8781505959233624260750) (lf 1080987068958376032) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871749) (lf 7527082325669036064814) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040714415) (lf 1098989372571549770) (lf 16040714415) (lf 16040714415))) (node (node (lf 1204243) (lf 3342709) (lf 1062950674377670712) (lf 1204243)) (node (lf 1098979476296319124) (lf 864776894657298456) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076798001593970114710) (lf 9298059838636526469184) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880279) (lf 9002839845076273135624) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107144219) (lf 878300893853155356) (lf 9003056051943247773766) (lf 6107144219)) (node (lf 35738222026781) (lf 100066027552796) (lf 35738222026781) (lf 35738222026781)) (node (lf 942187) (lf 860280996443275272) (lf 942187) (lf 942187)) (node (lf 2105591) (lf 7453376395475658784780) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1006706695) (lf 3260709) (lf 1062950674377408548) (lf 1006706695)) (node (lf 1368103) (lf 1008913531397734458) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 123157785346106) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 891817741525762098) (lf 16040960235) (lf 16040960235))) (node (node (lf 9887797105876965343236) (lf 3539279) (lf 11409227818) (lf 9887797105876965343236)) (node (lf 63225610002451) (lf 981863889643962384) (lf 63225610002451) (lf 63225610002451)) (node (lf 131405532717255) (lf 7379535397975390371892) (lf 131405532717255) (lf 131405532717255)) (node (lf 17248952553) (lf 127556167467096) (lf 17248952553) (lf 17248952553))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 1098987168514752572) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 15033171992) (lf 135802102669479) (lf 135802102669479)) (node (lf 14698569931) (lf 1135012667536113728) (lf 14698569931) (lf 14698569931)) (node (lf 113643491687329514818043960) (lf 9127526408) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 33537051025421) (lf 12080021539) (lf 129757942218856) (lf 33537051025421)) (node (lf 516155) (lf 7527082315773431414812) (lf 516155) (lf 516155)) (node (lf 1925283) (lf 1098983321566609416) (lf 1925283) (lf 1925283)) (node (lf 8658067521) (lf 747678904554389524) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13355901063) (lf 3506479) (lf 1062957271447273508) (lf 13355901063)) (node (lf 1400875) (lf 1135012670153392192) (lf 1400875) (lf 1400875)) (node (lf 50033081294923) (lf 119860189937736) (lf 50033081294923) (lf 50033081294923)) (node (lf 68726792429645) (lf 1098983324787834936) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1140973575) (lf 3318163) (lf 108863597101106) (lf 1140973575)) (node (lf 8929061901273753084066) (lf 112159850332176) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16309215443) (lf 7600977391653600460852) (lf 16309215443) (lf 16309215443)) (node (lf 16577880243) (lf 6789068426640514777096) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 918841536031588368) (lf 108864805060676) (lf 1237015)) (node (lf 66524816023607) (lf 100063611633688) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843405) (lf 8855401037858544992332) (lf 1843405) (lf 1843405)) (node (lf 16846315707) (lf 747674506507878412) (lf 16846315707) (lf 16846315707))) (node (node (lf 270363) (lf 14362632278) (lf 270363) (lf 270363)) (node (lf 1597507) (lf 9298023790048298139676) (lf 1597507) (lf 1597507)) (node (lf 16443580645) (lf 1044940126306500620) (lf 16443580645) (lf 16443580645)) (node (lf 3219847) (lf 7231952420594004721684) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 3408145) (lf 909808494495481876) (lf 1138823)) (node (lf 2214830105) (lf 918841538044854318) (lf 2214830105) (lf 2214830105)) (node (lf 8412634141899923931268) (lf 119858445107246) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781959) (lf 12818284580) (lf 16577781959) (lf 16577781959))) (node (node (lf 109960827576454) (lf 3326269) (lf 1099005860212703268) (lf 109960827576454)) (node (lf 61026049810471) (lf 1080977171206242382) (lf 61026049810471) (lf 61026049810471)) (node (lf 8634058123378647646346) (lf 123159932829786) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584210991) (lf 1044942878508122180) (lf 7584210991) (lf 7584210991))) (node (node (lf 10035172900632860393480) (lf 3309933) (lf 108863999754296) (lf 10035172900632860393480)) (node (lf 33538661720085) (lf 8265060158517142978576) (lf 33538661720085) (lf 33538661720085)) (node (lf 65426915254343) (lf 8265060181606887161914) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443547829) (lf 91268592222216) (lf 16443547829) (lf 16443547829))) (node (node (lf 48929945329673) (lf 117660831105048) (lf 9003056050843736145988) (lf 48929945329673)) (node (lf 67623924949035) (lf 1008919572671741976) (lf 67623924949035) (lf 67623924949035)) (node (lf 1585337444088922200) (lf 1135030259722158176) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 17249050861) (lf 8707691942095406694412) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 4630618117) (lf 3473693) (lf 97860561813540) (lf 4630618117)) (node (lf 303139) (lf 918841538581725238) (lf 303139) (lf 303139)) (node (lf 118211393151111) (lf 138550545711156) (lf 118211393151111) (lf 118211393151111)) (node (lf 1080992019110461640) (lf 11140849702) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11476885643) (lf 3211591) (lf 134151559610406) (lf 11476885643)) (node (lf 12953444497) (lf 131952335061104) (lf 12953444497) (lf 12953444497)) (node (lf 15906480325) (lf 9298023799943902789678) (lf 15906480325) (lf 15906480325)) (node (lf 70926084186217) (lf 1826904) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5570224147) (lf 3424633) (lf 891820483057057852) (lf 5570224147)) (node (lf 31339772796967) (lf 85769960259608) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882121) (lf 8855355995265201438784) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577650871) (lf 9127297032) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361547) (lf 878307490923020316) (lf 134153975529546) (lf 10537361547)) (node (lf 68723570860061) (lf 112160655638556) (lf 68723570860061) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 882810539452432392) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056431) (lf 111060070252556) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2617368583) (lf 3211559) (lf 491556) (lf 2617368583)) (node (lf 10846928735012479320070) (lf 918839888039215168) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57730333745161) (lf 109964048269376) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040943819) (lf 105015306551346) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731940491) (lf 3293523) (lf 7231952437086679138354) (lf 9731940491)) (node (lf 92487031301390908245950482) (lf 85771570872336) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1071978770998050958) (lf 9297996781644673400884) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8255348851) (lf 1099008064269221996) (lf 8255348851) (lf 8255348851))) (node (node (lf 83417800140907063963435012) (lf 3473791) (lf 1044946171204288572) (lf 83417800140907063963435012)) (node (lf 135801968418967) (lf 810743593928343576) (lf 135801968418967) (lf 135801968418967)) (node (lf 14698504347) (lf 8265060189303468556360) (lf 14698504347) (lf 14698504347)) (node (lf 8389615731) (lf 945830694444744712) (lf 8389615731) (lf 8389615731))) (node (node (lf 10477894764999764770828) (lf 12483584058) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1564859) (lf 8855247889082935050268) (lf 1564859) (lf 1564859)) (node (lf 1876069) (lf 860285394758287372) (lf 1876069) (lf 1876069)) (node (lf 8657969249) (lf 9932406804) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 13745036271623) (lf 3277107) (lf 108857557303332) (lf 13745036271623)) (node (lf 10994736874783047434250) (lf 1008916280780783688) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 50033081278475) (lf 138551887888456) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429788191944845590604) (lf 1564732) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 5301723147) (lf 3473761) (lf 134152364916786) (lf 5301723147)) (node (lf 1482805) (lf 131951059927056) (lf 1482805) (lf 1482805)) (node (lf 8929206034056095482002) (lf 9298077846437966217268) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9224480056519836713138) (lf 7453151213295266594824) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838675991) (lf 1080953530431176720) (lf 9002902928456405270596) (lf 5838675991)) (node (lf 66524279119897) (lf 918839882200645656) (lf 66524279119897) (lf 66524279119897)) (node (lf 15101173917) (lf 1080976068808933452) (lf 15101173917) (lf 15101173917)) (node (lf 9298289549712696230074) (lf 891789696731217932) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 221199) (lf 15033172035) (lf 221199) (lf 221199)) (node (lf 680003) (lf 9298059818845317169180) (lf 680003) (lf 680003)) (node (lf 16443547845) (lf 860280997248581652) (lf 16443547845) (lf 16443547845)) (node (lf 3293443) (lf 882786895388966932) (lf 3293443) (lf 3293443)))))) (node (node (node (node (node (lf 90119) (lf 3457287) (lf 7305793440084505690132) (lf 90119)) (node (lf 1319055) (lf 16107724912) (lf 1319055) (lf 1319055)) (node (lf 1613893) (lf 927827293198991388) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 12819005460) (lf 7047274535) (lf 7047274535))) (node (node (lf 79791760533807327459983364) (lf 3506487) (lf 111056580591652) (lf 79791760533807327459983364)) (node (lf 12550758539) (lf 927853686511222860) (lf 12550758539) (lf 12550758539)) (node (lf 120410416455883) (lf 131955086458956) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175177957) (lf 127556167467068) (lf 16175177957) (lf 16175177957))) (node (node (lf 9731956871) (lf 3195235) (lf 101160975827000) (lf 9731956871)) (node (lf 33538661834789) (lf 8264952072126085890064) (lf 33538661834789) (lf 33538661834789)) (node (lf 14161584277) (lf 9298239976024551850036) (lf 14161584277) (lf 14161584277)) (node (lf 112434676557187077582389300) (lf 747672307484622856) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14429642899) (lf 548888) (lf 13154058308) (lf 14429642899)) (node (lf 105565532897460) (lf 918844280247222296) (lf 105565532897460) (lf 105565532897460)) (node (lf 16980222109) (lf 963883578008715342) (lf 16980222109) (lf 16980222109)) (node (lf 70926889492541) (lf 1044912086343516172) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1335435) (lf 3178773) (lf 134150351650836) (lf 1335435)) (node (lf 4362346521) (lf 878307492533633076) (lf 4362346521) (lf 4362346521)) (node (lf 47834057990151) (lf 100067638165556) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528037642343) (lf 1564708) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2885787659) (lf 3473729) (lf 882796790993616934) (lf 2885787659)) (node (lf 11745452199) (lf 1080981571400237142) (lf 11745452199) (lf 11745452199)) (node (lf 59928551710733) (lf 15033368672) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194343) (lf 13288333382) (lf 16175194343) (lf 16175194343))) (node (node (lf 1224996691971768328) (lf 3457393) (lf 12348751928) (lf 1224996691971768328)) (node (lf 101716973740181) (lf 9298122862643030704144) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116164807) (lf 9298122885732774887482) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147479) (lf 6789203534629336137736) (lf 8121147479) (lf 8121147479))) (node (node (lf 84628054252196339615170568) (lf 131954482479128) (lf 127556637229126) (lf 84628054252196339615170568)) (node (lf 138001260044443) (lf 117655797940248) (lf 138001260044443) (lf 138001260044443)) (node (lf 140752589668512) (lf 127556167467103) (lf 140752589668512) (lf 140752589668512)) (node (lf 1056879) (lf 76971720015884) (lf 1056879) (lf 1056879)))) (node (node (node (lf 10000343173) (lf 3440927) (lf 101159096746020) (lf 10000343173)) (node (lf 1400995) (lf 107214598504502) (lf 1400995) (lf 1400995)) (node (lf 8486466157489704943750) (lf 123157516910646) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742795) (lf 11409285162) (lf 7315742795) (lf 7315742795))) (node (node (lf 15944059559947) (lf 3391821) (lf 882798990016872490) (lf 15944059559947)) (node (lf 1974417) (lf 702640708586242064) (lf 1974417) (lf 1974417)) (node (lf 1695823) (lf 6863008549512073887796) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723048) (lf 16376127604) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10403094675) (lf 3219847) (lf 1044942872669356092) (lf 10403094675)) (node (lf 93694038668630720082395158) (lf 12482723864) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 66526963769369) (lf 8043744292016778559552) (lf 66526963769369) (lf 66526963769369)) (node (lf 66528306077785) (lf 882780299661443080) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12550627467) (lf 963877533110681628) (lf 14093582418) (lf 12550627467)) (node (lf 11658630518499585720348) (lf 131951865233436) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1876131) (lf 945860934235734024) (lf 1876131) (lf 1876131)) (node (lf 1958111) (lf 127552744914956) (lf 1958111) (lf 1958111)))) (node (node (node (lf 9597689991) (lf 3162411) (lf 134148203708452) (lf 9597689991)) (node (lf 127005875364007) (lf 981891934036115520) (lf 127005875364007) (lf 127005875364007)) (node (lf 127556839325892) (lf 123158187999296) (lf 127556839325892) (lf 127556839325892)) (node (lf 9224444023324234301610) (lf 882810542673657912) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13758505101) (lf 3211609) (lf 909824986230259762) (lf 13758505101)) (node (lf 102816485367955) (lf 9297861653864642740240) (lf 102816485367955) (lf 102816485367955)) (node (lf 50033618214931) (lf 8265006135112823734324) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255332403) (lf 7305541231908302716936) (lf 8255332403) (lf 8255332403))) (node (node (lf 10182836931263069331460) (lf 10939924496) (lf 16375513148) (lf 10182836931263069331460)) (node (lf 9076653869361651826838) (lf 963869282075574296) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980386011) (lf 963880279473832008) (lf 16980386011) (lf 16980386011)) (node (lf 8255266907) (lf 666609713080860684) (lf 8255266907) (lf 8255266907))) (node (node (lf 10537361557) (lf 13422362659) (lf 10537361557) (lf 10537361557)) (node (lf 11806492703664705601592) (lf 8264979100320919928860) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852630117) (lf 891817738975625228) (lf 7852630117) (lf 7852630117)) (node (lf 17249050817) (lf 93468420816916) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 286739) (lf 3293449) (lf 882786896731209748) (lf 286739)) (node (lf 1564827) (lf 1597560) (lf 1564827) (lf 1564827)) (node (lf 11953940559313576148996) (lf 98967723868206) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6912794663) (lf 105013293285396) (lf 6912794663) (lf 6912794663))) (node (node (lf 9740205143287027277828) (lf 3391803) (lf 15838576676) (lf 9740205143287027277828)) (node (lf 1400973) (lf 1080976071694614604) (lf 1400973) (lf 1400973)) (node (lf 129207314800843) (lf 131955220676686) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906676941) (lf 13153894463) (lf 15906676941) (lf 15906676941))) (node (node (lf 13892706443) (lf 3342691) (lf 7305793459875714990136) (lf 13892706443)) (node (lf 64324987412517) (lf 7527136352371890192400) (lf 64324987412517) (lf 64324987412517)) (node (lf 2007189) (lf 864791192066850870) (lf 2007189) (lf 2007189)) (node (lf 13724936103172250566708) (lf 74770817515528) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 963870385950048390) (lf 105564055535640) (lf 945863679793578052) (lf 963870385950048390)) (node (lf 12886417590) (lf 927853678659469336) (lf 12886417590) (lf 12886417590)) (node (lf 778327) (lf 1135020364117508174) (lf 778327) (lf 778327)) (node (lf 14020102025499227553852) (lf 6789167508031340363788) (lf 14020102025499227553852) (lf 14020102025499227553852)))) (node (node (node (lf 1089541) (lf 3326229) (lf 828753594659684388) (lf 1089541)) (node (lf 6510092321) (lf 981891933230809140) (lf 6510092321) (lf 6510092321)) (node (lf 98531217785703672605851654) (lf 112162266251316) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196226605860044900) (lf 12818513956) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 2885902347) (lf 3178821) (lf 107763280150566) (lf 2885902347)) (node (lf 16040452263) (lf 1008926176385433690) (lf 16040452263) (lf 16040452263)) (node (lf 1495254455082893324) (lf 16912449656) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 16040943791) (lf 1098987173548294214) (lf 16040943791) (lf 16040943791))) (node (node (lf 10805715085) (lf 3178869) (lf 945857082723811384) (lf 10805715085)) (node (lf 101167217918100) (lf 10469212184) (lf 101167217918100) (lf 101167217918100)) (node (lf 999917328870719638) (lf 8265042170506912530496) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986798647) (lf 101164197019656) (lf 7986798647) (lf 7986798647))) (node (node (lf 1946378259) (lf 10469269532) (lf 9002956972751445442630) (lf 1946378259)) (node (lf 1126004372998013082) (lf 131949449314328) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 827459) (lf 666607518017028104) (lf 827459) (lf 827459)) (node (lf 974959) (lf 107761535320076) (lf 974959) (lf 974959)))) (node (node (node (lf 13221666949) (lf 3178789) (lf 945857082320945188) (lf 13221666949)) (node (lf 1315106069256880132) (lf 918836589504331834) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 40136939708425) (lf 109963645616186) (lf 40136939708425) (lf 40136939708425)) (node (lf 8255266891) (lf 860288695843356722) (lf 8255266891) (lf 8255266891))) (node (node (lf 42332338626565) (lf 3440975) (lf 882798991359115306) (lf 42332338626565)) (node (lf 63225610018867) (lf 864770297587499024) (lf 63225610018867) (lf 63225610018867)) (node (lf 12322848423038629232654) (lf 819754096281436212) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16175194345) (lf 1044950575089516626) (lf 16175194345) (lf 16175194345))) (node (node (lf 12013756563) (lf 3441021) (lf 13288128572) (lf 12013756563)) (node (lf 101717107957911) (lf 13825064984) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765570287405265141786) (lf 8855446067257749012544) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 113643749955258445950943320) (lf 8707754990291166740488) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1286173) (lf 107212853674012) (lf 15570108504) (lf 1286173)) (node (lf 11658900736126696718364) (lf 6715425576528734748700) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1892515) (lf 1044940126038065160) (lf 1892515) (lf 1892515)) (node (lf 8658067577) (lf 9002956940865608237068) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11208351879) (lf 3309867) (lf 945863679390810148) (lf 11208351879)) (node (lf 1035923583015338118) (lf 1080971125838446656) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127556839325832) (lf 112163608428616) (lf 127556839325832) (lf 127556839325832)) (node (lf 68726792478797) (lf 945860937456959544) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 7526974222789667537028) (lf 3473755) (lf 7453367409167124955186) (lf 7526974222789667537028)) (node (lf 133603213631667) (lf 102264245534736) (lf 133603213631667) (lf 133603213631667)) (node (lf 12470512451469747699730) (lf 7896107282434980642868) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16443662547) (lf 6124985639985762959368) (lf 16443662547) (lf 16443662547))) (node (node (lf 12147990677) (lf 864780748316999696) (lf 1062977062656868412) (lf 12147990677)) (node (lf 31339772813337) (lf 1135006070465789976) (lf 31339772813337) (lf 31339772813337)) (node (lf 1794205) (lf 8265069198701746569292) (lf 1794205) (lf 1794205)) (node (lf 16980599003) (lf 81373255860236) (lf 16980599003) (lf 16980599003))) (node (node (lf 10805813389) (lf 13691543628) (lf 10805813389) (lf 10805813389)) (node (lf 12953526433) (lf 7527136358968959959068) (lf 12953526433) (lf 12953526433)) (node (lf 7852564517) (lf 945832893937762316) (lf 7852564517) (lf 7852564517)) (node (lf 3162371) (lf 7748434233061047418900) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204357) (lf 3293453) (lf 8560181044298291658772) (lf 1204357)) (node (lf 1564815) (lf 878300895061114926) (lf 1564815) (lf 1564815)) (node (lf 13490495621) (lf 109962840309806) (lf 13490495621) (lf 13490495621)) (node (lf 15638257831) (lf 105014769303588) (lf 15638257831) (lf 15638257831))) (node (node (lf 900799099506311300) (lf 3244349) (lf 127550328864804) (lf 900799099506311300)) (node (lf 15839084684) (lf 1135019269370642508) (lf 15839084684) (lf 15839084684)) (node (lf 8634058124478226456770) (lf 131955757547606) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584211051) (lf 945863686705791044) (lf 7584211051) (lf 7584211051))) (node (node (lf 7600842263877932630150) (lf 3178861) (lf 8560172056890246201400) (lf 7600842263877932630150)) (node (lf 31339638464533) (lf 7527172381168909221904) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587207) (lf 8265006138411358617658) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980549861) (lf 74772696563720) (lf 16980549861) (lf 16980549861))) (node (node (lf 18143619751945) (lf 112163272884248) (lf 1044942872669519940) (lf 18143619751945)) (node (lf 33539064422427) (lf 112158239719448) (lf 33539064422427) (lf 33539064422427)) (node (lf 1827031) (lf 1080981566367072342) (lf 1827031) (lf 1827031)) (node (lf 16980599021) (lf 7231952416195958210572) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 4630585349) (lf 3522841) (lf 11408850980) (lf 4630585349)) (node (lf 15100813457) (lf 1135014320561684532) (lf 15100813457) (lf 15100813457)) (node (lf 113812943986823) (lf 123157382692916) (lf 113812943986823) (lf 113812943986823)) (node (lf 132506789388489) (lf 129749620613156) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476770955) (lf 3293509) (lf 11140792358) (lf 11476770955)) (node (lf 1581231) (lf 123156242038880) (lf 1581231) (lf 1581231)) (node (lf 112713566560397) (lf 8264952088618760306734) (lf 112713566560397) (lf 112713566560397)) (node (lf 8855513644349823500462) (lf 14093639762) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1543675923) (lf 3252619) (lf 1098979471933505592) (lf 1543675923)) (node (lf 134152566751380) (lf 900805692213133336) (lf 134152566751380) (lf 134152566751380)) (node (lf 53332287348809) (lf 7600977398250670227520) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577880247) (lf 882780298319200264) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959644179) (lf 878301993364799516) (lf 13556711498) (lf 3959644179)) (node (lf 68723839311931) (lf 102265050841116) (lf 68723839311931) (lf 68723839311931)) (node (lf 876611) (lf 860285394489851912) (lf 876611) (lf 876611)) (node (lf 2105583) (lf 108861046964236) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1543577607) (lf 3309861) (lf 1098979471933243428) (lf 1543577607)) (node (lf 30239724199943) (lf 1080966176089964602) (lf 30239724199943) (lf 30239724199943)) (node (lf 57730333745221) (lf 131953878499386) (lf 57730333745221) (lf 57730333745221)) (node (lf 16846266603) (lf 12819251250) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887797112474236461066) (lf 3162451) (lf 127554758180906) (lf 9887797112474236461066)) (node (lf 63225878437907) (lf 1008885487810838544) (lf 63225878437907) (lf 63225878437907)) (node (lf 113813078204559) (lf 7527109350565335220276) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153054011731837160) (lf 134153237332056) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1220629) (lf 3383707) (lf 13556596796) (lf 1220629)) (node (lf 135802102669463) (lf 16107044888) (lf 135802102669463) (lf 135802102669463)) (node (lf 16846119123) (lf 7600977402648716738632) (lf 16846119123) (lf 16846119123)) (node (lf 113643749955258445145505848) (lf 127552476479496) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 18143888187405) (lf 12080930868) (lf 134155988795496) (lf 18143888187405)) (node (lf 516151) (lf 7600869292068403839004) (lf 516151) (lf 516151)) (node (lf 1990851) (lf 860268902083624972) (lf 1990851) (lf 1990851)) (node (lf 8658034801) (lf 828743699055018004) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13356032135) (lf 3522863) (lf 909835981346619428) (lf 13356032135)) (node (lf 58827831894059) (lf 1135014321366990912) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979623499) (lf 123158724870216) (lf 58829979623499) (lf 58829979623499)) (node (lf 13429788193594314408036) (lf 107764957872188) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 3154255887) (lf 3375457) (lf 9002920932959310135346) (lf 3154255887)) (node (lf 8929043885775664726162) (lf 117657408552976) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 7896125296833490157620) (lf 14430134419) (lf 14430134419)) (node (lf 16846315731) (lf 666607515668217864) (lf 16846315731) (lf 16846315731))) (node (node (lf 1677910035) (lf 927831143100301328) (lf 7748524331441874059332) (lf 1677910035)) (node (lf 66524279136281) (lf 864793387331960856) (lf 66524279136281) (lf 66524279136281)) (node (lf 2072801) (lf 963882478497087564) (lf 2072801) (lf 2072801)) (node (lf 16846250203) (lf 828739301008506892) (lf 16846250203) (lf 16846250203))) (node (node (lf 270359) (lf 14631067738) (lf 270359) (lf 270359)) (node (lf 565315) (lf 7527172387765978988572) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 1098983321835044876) (lf 15638241477) (lf 15638241477)) (node (lf 3227907) (lf 101165002326036) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204359) (lf 3457297) (lf 115458653700116) (lf 1204359)) (node (lf 2214830097) (lf 963877534318641198) (lf 2214830097) (lf 2214830097)) (node (lf 1630279) (lf 123156980039726) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 6375833636) (lf 16577781927) (lf 16577781927))) (node (node (lf 109960827576452) (lf 3350935) (lf 7231952430489609371686) (lf 109960827576452)) (node (lf 11142112669538808283150) (lf 113262784872526) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8634058124478159274122) (lf 131956025983066) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960495) (lf 1062957277017636932) (lf 7449960495) (lf 7449960495))) (node (node (lf 10035172900632860393480) (lf 3342701) (lf 8707755016679445807160) (lf 10035172900632860393480)) (node (lf 64325524299813) (lf 918813496874467344) (lf 64325524299813) (lf 64325524299813)) (node (lf 48934106488855) (lf 8855355991966666555450) (lf 48934106488855) (lf 48934106488855)) (node (lf 1135041812513980596) (lf 7305676339897124077576) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 48932092846101) (lf 119859854393368) (lf 111063962566726) (lf 48932092846101)) (node (lf 94905178124558541550665754) (lf 113257751363608) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1585320401457315872) (lf 1135039055815180400) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 16980549869) (lf 882782497342455820) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 2483200005) (lf 3490077) (lf 909824986230177828) (lf 2483200005)) (node (lf 319523) (lf 1008906383028650038) (lf 319523) (lf 319523)) (node (lf 8486466157489772093634) (lf 105565330604086) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 128108541542600) (lf 860288695306485802) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 13624369291) (lf 3260743) (lf 828755793951522858) (lf 13624369291)) (node (lf 16174817455) (lf 131954482544752) (lf 16174817455) (lf 16174817455)) (node (lf 13758931085) (lf 7527172397661583638574) (lf 13758931085) (lf 13758931085)) (node (lf 13577380161132323242088) (lf 15570821224) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5570256915) (lf 3449251) (lf 909834881834975292) (lf 5570256915)) (node (lf 65424767508531) (lf 1134992876326060056) (lf 65424767508531) (lf 65424767508531)) (node (lf 48934106505241) (lf 918839885153534016) (lf 48934106505241) (lf 48934106505241)) (node (lf 1112522164304265398) (lf 1044909887320457224) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12550643867) (lf 900827138327379996) (lf 8707809069770579001418) (lf 12550643867)) (node (lf 35738221977629) (lf 113260167282716) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892581) (lf 891817738707189768) (lf 1892581) (lf 1892581)) (node (lf 2056415) (lf 7748542315054057996300) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4764852231) (lf 3227943) (lf 115454224334884) (lf 4764852231)) (node (lf 10847144912193109418018) (lf 918841539252813888) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 128106595147973) (lf 112163071557696) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943787) (lf 1044940128856637490) (lf 16040943787) (lf 16040943787))) (node (node (lf 10537246859) (lf 3342675) (lf 101167015591986) (lf 10537246859)) (node (lf 92487031319405306755432466) (lf 6641530507245635469328) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1071978770998018190) (lf 7379562419573154644020) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852679251) (lf 5460866824533992112136) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182728842672787832836) (lf 3506559) (lf 14093533244) (lf 10182728842672787832836)) (node (lf 135801968320663) (lf 819754091852234776) (lf 135801968320663) (lf 135801968320663)) (node (lf 120410684874907) (lf 8855355999663247949896) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615707) (lf 8560235080896750436360) (lf 8389615707) (lf 8389615707))) (node (node (lf 10478020867438799962132) (lf 12885426211) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1564855) (lf 9297969746852769595420) (lf 1564855) (lf 1564855)) (node (lf 7315726437) (lf 860288693293219852) (lf 7315726437) (lf 7315726437)) (node (lf 8657969217) (lf 945837291111481364) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 40133315338247) (lf 3326259) (lf 1044943972181000228) (lf 40133315338247)) (node (lf 10994736881380117200906) (lf 1080973874818842696) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 99739700883462732043010058) (lf 113263388508236) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13429788193594314358860) (lf 778300) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 3154239495) (lf 3490145) (lf 1098976173398622258) (lf 3154239495)) (node (lf 33538930286643) (lf 9664659472) (lf 33538930286643) (lf 33538930286643)) (node (lf 1728709) (lf 8265105214304626065460) (lf 1728709) (lf 1728709)) (node (lf 2007157) (lf 81372987424776) (lf 2007157) (lf 2007157))) (node (node (lf 3691175955) (lf 107212048367632) (lf 111063828348996) (lf 3691175955)) (node (lf 66524816023577) (lf 927847081589604376) (lf 66524816023577) (lf 66524816023577)) (node (lf 16980385949) (lf 9298239989218691383372) (lf 16980385949) (lf 16980385949)) (node (lf 2072701) (lf 909804095509135372) (lf 2072701) (lf 2072701))) (node (node (lf 188431) (lf 15033983072) (lf 188431) (lf 188431)) (node (lf 1614019) (lf 8855355975473992138780) (lf 1614019) (lf 1614019)) (node (lf 1099008067021611204) (lf 860285395295158292) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3326211) (lf 891794094777925652) (lf 3326211) (lf 3326211)))))))
set_option maxRecDepth 524288 in
private def p35751 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1682822c1c720894c0662e8b4b06e6310297fc221076a4bf60d981dea5f707240828218a5f317cc31f52f78446240c0ef8841915a2102970c22f25c14bd63b883aa8b4b162c2d246a78c2e18fa352c6a70d4a176a979c8fb127b24fc49e52f1a5e22d241ba8b44a5e30dfc1bb8c3ea5df185c31d52ed80d64bae0238094a5d321e445752e787ee01040b192b7081d4b7696e8b58a5cb10141ff8512a5c71f8c34487a09a97165c39c84390a6534966a583b51a494b862c587e10b4249841f552df880619942ed43ad87ba0eb296ecc6b06e6312a96dc01b0046025296cc01f01294b5e0e383aea5ab01ac13852d38c3e186c3e552d185020eaa16ec24305b94b3e3b883ac9a4334fc60083b51a410fce3f383f2a59b022c965c915101f23d440752c986ce062404d51f9848a185c1364871a3f221c2400c0f70549183630686e5068a16f41318801121d0ebe1ee83aea58f0f743b883aea3631f3c381878c9ee7178c31942798482029c13c4f698d661abc2ed4d658482029c13f45a78fd2169a674cce9232e11548bc4ce988b6113c8d84ccf8a9235925b8c5410a7614fc6b54b6d96da06840ce8f6896db3e6c0cd8f7296c3116c2f1840e96bf2dc45af8b6119920dfc6674b6186e60ddc6744b5f96e22db45af837516c14b163e8878ca58700f420852c187ba1bb437883aaa57f0904058827e882317a420848b791ea22da95ec13b007e0c8c91192bba42e058a416c8f510594ae636a86cf0f954ade45c882f913e20ba95ac5c90b961df2435c5c10b861df2402c62110091efe3de87bf0866136242fc7c10f7a1eec133836904260ad226ec5930216137240fc3db0fd608e41f9417f845a1f742c5869d07b203dc1c988f711fa255c494884310e2255440f892725660a9409181250d8a1b1c13a860700b2029c01886490bbe09fc437886b11ea24dc3fe890910be00442de826302fe1cac10087b1035a1d6c1d752b38d3a0f6407b82a2a5631f541f452af8b161f742d152ad8bce00d491d52438bce490a955c5eb0c920904053923f04fa4aa68fb884ea54f1fac95052a5833a058a951c0b104f921e64a28878a543164c11c85a6a53f042c099529da53a462c2f691d8a53b179c2f4918ca537054c27e434987ae0d2294cc80b1161497e1e9925ea52f00dc2065295880201c408a844684df091403b82af04dd4a4e8c384a91f894a4605c8498a51f07040de8498a51b2284945c95710e1085e104821702654a262c585a303ba4a1e47c9285929a20ea941d1f911954a063b6876b0bb549fe32e86b6a4fb0914137527b8172126a402c245100949e693b918b24d245fa93bd277094a128c7e45277a37612a47de52758cc2126c24b80270ee6176a939cf451eb2128c7a8527187b60fca937c5f50c7549b60fe8122a4d706d42a95269894e128c7d752038b320454901526781721272932cf451eb212a477452638b1608bc92f85a324c322a447fc90111fd497e11783eca4bb1da40dc839ea4b70f743bc86a50f954966027841ca4af1bec0a982f6a48316f4920867ca4ab0c4409c816484a3179412852538c1e018c2185251817a173c2e685c9051a070c016524f849e4936044924b90a2202e4a3880aa49322bc20752478ee21f2a922c91b10a510261fb8408a4871e2433e5241922e2514482424d847a093291fc23d0076094a91ec6470cf148ee11e9239863e094a91bc3f7082148d63248678a4671e2433d5231881a19f4917c8b3123724dc48d522d863e48a63c4870c90cf48a443347fb8ff624c4386522b8e7a06341b25229928a22ba913c5ed00821042912c13b02c9488e2f7832304a5488639e818d0a61487e111921d84021684421895711ed486e1fe86df027613c290cc165242f2154415c92110552316462894510254856026841ca42705f439381a90eae484641a89011281027e44189571275027604f80130139483e2c985a6a417100c905467f8c2e0d4c03982708cf719fc2d5867aa41b051c0b9520b8cca030424d52098ef20eaa903c5b10c61051e0a3814504314816295873ea4071ad426e52018b321ad427051ff80ea00b28f2c24906564792432c59909b920064008864a3fb218c460c8f5118147ee3d886c712aa47e64ab89229177251446247f18fe222ea81ac6490c8e40d28fbc94510cd236e3fd88da9227181421747f58fea244a43ec7fb10f922f63fa88bca3eb1f44363485d928e21728f9c85d128e21a28f8c7d70ea5216e4a2885a90f721ec8f7c93710d547b63038632a3d7049c8f4c8fd23cf24a440f4d0f830e062c0164b7583120614016480580ee09c21f5c3d307d5200e34e87dd0b1a03dc11685a311ee23f4402880311d6207c49385530246129c3624b7196ea343c1be837116e1343e5ba8d0f06de2e0a5bac37b06da0de45ba51e582921bc417b4d77972e35e429d8d76a3c706f40e0849ca0cf113422d84571e99093e11e824ea07740ec83390e2a3bf477c8f182ff062641028f1d0e906024172833d1e320ce0c0487650458f721ecc14383aea07740ec18a82ff062641128f1c305063240f2871d1e32077438c185831f2075438e82b830721c5478e82390db061e44328f0c37906f626aa8efd0df209a0c1c882440b87ee102a770cee123be00c401a8f66a3bf3b84776803b1dbd3b860198039007e3b828eec22f07d1) (ReplayFast.packedGroup 6 0x4dd620984c4a6e701ac93e5371a656168a936d26d03c14dbe30b927ca6db05f40d4536b8faa0faa950c7e925414da634d84d0a6cf18842225365841a04ca9b1c89f12a14d862f5923f26bf491433e528784464a1a9aec48b0185121e2439202906f10cc26f87a78f8614ca364c83711e51b0e36487a70d854d6e11185a2a6b308849abc7df07d54d5611b920ea6a7208445453518fc20faa943d323250e07829a7c8ff10e94c5e3f09316a69b03e4268534b8bea18fa9a4c9270d8d4d1e0f092870b454d16455892ca6874cf42d25341906a22a299fc5a3267b23fc495533b9046049299cc8cb10354cde161809ca66b1a8c1525333a3ce20f2998c8db11694cbe252906ca65b059400580d8a6571e3c994c92111f14c9e9919325a3d20492987d30f07d14c5e1f5930f915223fc2d1530b920e23da97dc06700d20862978c7fd108d4b7630a92d18be618ea8f5d1eb26454b26100890aa587048c3628823904624b295ec6a909bd4ac600e8094a54b17b498552a38a06488294bc5f325dd4a2635486d6a4eb10cc299526b8ebe24a2931c0f9024949563e985a49127224c481524f82a61bec17c524992421e4291dc78d0bce1e3a0bfc3dd02fd48c62f69248a43f162c90f522d87ee48c2911c245262d484e1ef92c88c1b08fc30651dd84464a225b0c035249d25862a0921292bf00cc952495d8bde48b24adc3d324c525661ee930e92af165497d495589524b0a4a6c03716c120061ec880092970f849684947a5e24b724a2c3d3256124fe11e92bc88230fdc208493987ee4a5a49bc653254524a62c6926a92270fe44894901807e488a47ac5ef2475094611e825091e3100c93a44858082495216cc24305b1092e11e824a87db0f4c1f642a387b20a8a13dc24104f509fe120827e84fb090413e43fb87f612122d1c58b0b4510ae1fc842a88630fe4218434b87ae0d2a131c23f04c5097e11f825e84c308fc130425d847e0972152c3d905490a7e1ec829e89030fec240434787ae0d1a150c3d90541094e11e825285bf090c16f42db84860b6a456c3d323b90fa61e983e887cf0f4c1f343e587a60f92206c3f7081913be1fe84ee885b0fe4216442f87f210ba275c3fd09d513b61fe84ec8a9f16342a745538b1a154a268c59109a120964568824915722b44554893915a224a444c8ad111121de4568876906f22b441b4823915a208a100c901040120fe480883e9193240446448d39202234a44fc90111e120864808820906b240441a4011913e004244ec89f1139216644f88589033227c40c4811913e204243fc89f10fd1ff647a87fc902f23d440b48dd91ea2372032c92900c9249e494892691a324a44684873925221ca440c93f1101238e49f88e2828725340a14921929a252a476c94d11d9231e4a688c6911f2534447490792ae241a3ffc9570ffd23ae4ab88ea91c3255c47048cb92ae232a446c9571119220e4ab88828e6724843994931924224c2474c92111d122664908898911724844454897926e225a40ac9371029239e4a388e69097251442547ef928a1fba46bc94511ad1ec64ae87b0921f25843d8490d92b21ec2485c95f0f6124264ad87b0920f25543d8473392721cca2dec90b0b79241648485bc909b241c2de484b920a16f2424c90f0b79211e48685bc8403212c100484390920802412c84d0401201e42382008fff210c1004143904a050a032c80700c900463ff80108ffb1ff400847f98ff200423fbc7f700211fce3f980108fdf1fbc008483b8446162c2d188f9129a20ec0d981df12961d843c688f712ae2234188839ea47308f42f39238873f0f541cf43a187aa0e822a8c58d0aa1148e2c785228a4b163c29244cf8b22133a266c5910999134e2c884d288ff0fec23f448387f6120a278c3fd09e116762c5859c8b3f162c2cf45a1845e168297ac3dd25e9169e2c985a687e70f6c1f952d5848a4b5296fc24725bd4b3e1ee92cea64708b4957525f8fc2497a95fc653257d4a3e201928ea523100c948529b8df64a6a933c40324cd489e1fb9226a47f17ac91f525d87aa497293dc40324f5494e1fc9252a4b30ffc92c521587fe4852904c3dd24110ad61f082b489c31664270441d87fe107224fc403093d12662018498892f100c24b44db8b32136a26cc59909b1137e2cc84de86c70f7c1b1436787be0d9a1b4c3df06d10ec61ee83b087570f741d543a987ba0ea2138c24504e109b6122826c84e7091413942f384920bca17bc24905ed13f620284fc84d7091413544458802111229ac5970a6914ce2cb85328a63165c298436187be0d821b2c3df06c90bee12482fa85eb092417a42f984920be2146c2470519111e200844688871004221443f880210fa220c4010881126e201849a893b100c24e452d8b2e14b2297c5970a5d15862ca8560a3c7100c8f1530388024c0a910c5972441495e1249256a4570f7c915467f848a19fa990c04725b205ca98fc5f50e3d4c76037927ca637069498cc8fb106724fc4195317900a09c430b846c84df18841374845908a080298ac165256f4adc20753138bea18ec988c5cb0e3d239648088e4910b24fc442530f85020ea2986c1bf03e54c2e3859309881e22dc4995307905a24ca982c06b00ee11b2981c0770c42111a3b5c2490ee21dac17d410d82220434016440f87ee103a2d0c58b0fc2)) (q (ReplayFast.packedGroup 6 0x2caea7183df07c247e42374b238a82151c5914b25964a2b6429d8b2aa9eb0f7c1ed838ea9e716440818200959b2b341ba8acea9e3022ca77c80b10a2093aa76c857049d528609c830d294153ae1ef83e1002609aa065c84f10ae1fbc41680cb02c953a642787f11225539e46e8856a9cb1ff442b54e387be0f8476bc62100ee09ca738ce7129c63b5c3a48ed4a9c71d343a58eda9ce339c473987471ce953861ef83e123f1537e32c9266a9bb025ca6dc01d01dd522691b9489117153660d0808aa9af1794021845729ab4fac12954d38aaa499aa68c06d0889533e17e8252a99b1d1c38554cb897603baa64c85512621c1aa63c3dd07be53160a986fb05f5530e32c8692a9831194a5fc049083952f648d8676a977092ca5cd4a501a952de001800504fe21ec16f54b58efe1a4aa59c9230d8d52c643b890ea95f058c983870aa95b1bc417a54ab876a3372a54c0a701b1529e3248d64a94b205442954a38cca0a325efc459081d2f465e98bd1076e2f7aa50c163242e0942a4fc4550c0a016c218549d807e058c90b82529ee711343028f72a937010ca2d54998c2a1112a4bc6e9028213baa4ac19f02c5332e6658b6306e6337aa49c70b292324c442a548f8bde1b84a46c70b291724d4a44c85904a54fb608c93ec870f0f7c1ed8386a90f0f7c1f0948580d609aaa41c69d0d89517e2a0945ea9030f543b08906a8ff51fc66f83b719a951fe1dd83c11a2151f644188a0a8f71f7c9c0c22b270151e6021840928ef4e6412753c98df24f22a3ac7610f1d51ce7fb912d06464132a38c03f049551be068821f03c151b62fe9214a8d71c4438b8f68a79b040c9e641f591fe227c2d181f50aa54ca63af87d304464ec41e29328a3ff00d42f7831911c3022c9258252906b08640a691fe90631c9c0be87d904520694418883511c225042928757083e189423554238fa6508a98cc22901064c62a34c105020e00b29a9d35307d9519e0d98761073d519639d8368a8c708b49f85461845a1692a2fc17d0e4e148aa2ec2cb0dfe0cdaa2dc5f1081d254e1de8952a38723ec47e893d124e1d5c3d786be9b2722244814ccf96ea00b4171836497570b9c1d64ba786ee470a1a5c37702f61ca41a54ba38c5632925b8cb7117562e2c29e8ba296e32dc46678d9297132e9c5c44b3d8a8a150c59e4ba78a8a2e9aa2cc18d0a69359e3af9370971b08a40d44b89971a359c2a38b88971b14e429d8b8c974f150c29b8ba6a8af1c9c3a951c382f64e728ccc5471aed05360a8814d04313f468e18fd1094a4662a2ac4f30a59514e0b781f2a73b1f6411485472739514611383c10faa0de41f453a98faa1d7c9d453f982261aa49fc544f837e0ebaa26c6b5022a137a9aec10f26b950860c19420a8970bf4a13903aa893223c4515351845e4d429bbc76926ed511e94588a107d94f7610f87d101a24fa2321c90727b9190632085bf0c8549b610f8821107e49b2a22c0d1043e510e9d89441a3d2048a9f2c1bf27c94f869f08122a87f13cc298521d8b1614ec0be921ca87b20cc0d1543b8bf21c7aa1cc05904c550de1098368a86b020c0d4543382b608740ef543184464ec2a17c75f0f1d5056a0a81dea85b011c04b542b830a0d82a14c8d111f9509e0a482f2a84b063429954238b4a4ca6994878c998b03e407b8cc4a6e31f4c9b854218e620d22a0fc8f70b45507600f817291ab209446a541b85f20d92a0cc1c504314cce092933303bd505e42081e0a82b20fc448495383661d844a981e0a8271fd4426541189e64882a07c1b7073d503601e840d2817035440c88b8a81309fc02c87fd10dd501e3fa88b0a80b1de414483aea7970f749e55403808e4bec0165401808e4ffe97d8094a7fb08dc2d353fb913e06d43af82010a36154299cd33909a14fe621b84dea7ef23b447c53f587d607849f9c83f11514fc607c8122a7df0a0414b53ed8d720b229f5d399081d4fa633993b6a7cf03447d142ed84ca0bb401653e585024b1a9d6c1b327594f8e0dd81bd00594eb61de93aca7c3479c42153df91da23329eec9230d894f6e0df92c6a7b3107c312807b08d94c662d293190355200e0dc876910054f5e40c891ea7ab0a3414b53d38faa0edc9c053d18e6a1f2a9e7c475279b1a8c26853cb8eea0eb49e4c6f50f954f1e35182a2a78b18cc9e1c7f510a14f0645493bf91fe16929dec66305194eee3bc83aea773213c12953b781ee1a74961536b87864daa99cd33902451cbe1de872ea76b03dc09153b38f860ad29d8c7d30b454e3e1e1938ea75f09d495953ad8ec20e829d5c7d527530fac3c793a79242228a9d2c41308e14e8e0418124a74308bc98b5343a6861b129cfc22d010615149cec5a5263206a2995c7dd26564c8a9bec7df26f94e6e0fe9380a733216445c5397a3d216929cac76908ea154a9c9c3e9268206a29c8cb7506cd4e3e1109316a71b1dec2b0538b8d0e176a9c4c0e301ba00b29c3c73103061492397c76103660f543e982230b1623dc47c888d250a24841d0839f03be07843c7878d2476029c32486e10272034433c891723ee21e4425827d05ba1cbc3508906a69b1a6c9a6538581ee4e029c1c04b01dd4e061f5935302454dfe34e937da6b24dee9a286c4a6c719cc3e881b50ebe11d43c793630aa5254e3c788419082254a9bcc1e12666048a9bbc1b90aa5) (q (ReplayFast.packedGroup 6 0x172434942939c762cac16882d505260b3c1fb804304a6215c45b894d05aa0b44a43804304a6215c45b94e31b7e113420742cf9c762cac1678db704a50b3e42887f51c76538c5958e8b0c0a0b3ca8b863290e30ce46d88330859f0f7c1ed8749071e399a149ce3b1656538ca8a8e3b16560b4414982cf05aa53545958ea10bf21c6c71d94e316563a2c302823d0cd20f7c1f0824d109e215c42891f7101e1fd431986310d721f5c34985c90cb2196c1398e8d1c82014c03589371b7a1a7401a8871011136de01a95109b630f741ef8da382920bea677c17d28ae48440d24871a90621c440042d187be0f6c4a3838f1c350a4e14982d51c420b44a718e231c661134a438da31b6237e4717846d033a2d8a168ce331c7230ec3a38e2e85270b54a71829305a23aa474583f70086521c6778dbe85a336dc16883df07b62d7c1c58e7285a30e1c1684db98086385c129438980b6022a168c04307f230eca438cef1baa1d246dc42939b6e0a4c01f82d529c60fdc1c48ea905a233be1298857116e2532168d4e305a10e261c4844d089e37021c4c6ff071233bc99c8dc099df04e4a8192e7033a3b5266ac03f03362382149c2cf05aa538c6db8dbb00f60a4c22795031c2208543e2853308da3b5467785170a123b3a149c07b0dfe0e2402182d529c63aa422d825310ae22dc20682931c86538c73d83dd072a11b466a42938526528c6f384a51d4536eea718dc11b760b426e0d4871b9d36ee99c8db787be0f6c5af838b1ccd0bfe2e8871e85ab0bf4a8c82d51c42394c1838e7685ab0bf4a8c82d51c320bfc1c38e1a9b4738bca718e23290e36c402d80371c6611343028db7115e14243f88e2b0a2e10c217fc2ff1c390b5617e82d507120c1c6d14db7a9c6103c22c8ce89b47010ca718e871cf6113420795051a17521c6dd4389aa32538c7578e5f0086368a16ac2fd2a320c3c18c83871c9d0b3e16782d505fa546468583891c660c3c72f438985fa54641ef83db1b6e386418283891c3536de17e951929c60f7c1f0830f1b6e3952685ce21061e394a16ad4e307c20f6c16a8e8b1d3a388430294871b7a016c22a803504a6215c428880f0fea02249f6863085ab0b3ca718e610dc237d416a8e232a16538c7568d0b2a1a370432494a31c850b566fa82d51c6a540c6e94e1790a21fd47b942d59bea113430286e104860fdc1ee83df07c24ce4a438db100b600dc135826d003a17241468e170c920b544238e251182466424d4df5a9c63aa47198ed9290e373c22795131bea12a491f939912713986730951b1cbd3986a8d8e60a9ab010ca6a551b87ba0f7c1f0951b04d54ce6021844d29a90b3e1ee83df07c20b3c75f8e612672546e00f82fb0b9609b299cc3df07c209aa730d4e307be0f847298e551c3236de730826b008601ac6db9339049d54661ee83df07c20bd417985cb003e09caa56c3dd07be3a84a568e529d5f0f741ef8e55295a3abaa8ad5151d16545e22a9510aa2b538c372c44d08b60b42167d4e307ba0f7c1f082430dca3a747548e331db20fdca438dcf089e544c6fa84a9127222bc45c8859247e0b3c135826d003a1724300828d109619247255513a9c63aa4227805b00860f7c1f095131d6609b41ee83e10b92180416a8e4b016f02dc1465513a9c63aa4227805b0086538c75483df07c209b4a8988c310b2094c1838e86aa271724300927b2333131c2174db5814e0352372c6e5233236d4a88d4871b7936d66da8dd3a90e374a6dacd0b1b82528ca8886491b6954466858dc12a1a1ba4a884dc1a90e3702a88c3df07c209ac1369487003a17246e3950f8aaa12726d1c44d1b45543668583f72a1a090c42688bd29c60f7c1f0826b04da521c029801d0b9236fc6e0849b089a131c4894d0b80860fdca8682430946191c68582cf10922164127550da9c60f7c1f086010c0a09cc0358dbe9a17128c02194e304a6215c45b840d089a0b46a438dbe859f0f741ef82d1059e342a6dad4871b69466637294871b610b5632483f704860f741ef84a301621034457884b0fde0b5c16a8d0a8dcb538c8cc86e51d16388ca85c45b2a13010c6d1d3eb049d1b961e895091c42368c71a86e52a163892372c0370c0a115402d83f90486128c323840d115e22e445887f110962044372550b8c0a0fe412194a31c2e1924a8588470dd21404715550b806e115445b840ea67300dc22a8857116e24e425484a326715426302845500b600d4a819507849e213c42b88510fe2203c3fa8431011618cc2a08e9aaa0b00d4a3b5503806a0fe4a3b894ca673181422a805b109e215c42887f1101e1fd4489808b011218c411280f90d764ce2a51c3dd07c2504e33280c1051946661ee83d107c23a847578da91c723b741fb804308b6016c30291991c9a504c49c84a9094637dc75a80b92945504e1ef83db117222c440888590fea022c128863305fa0df41c58e74a333181402d82430c92093c427885710a21fc4425880f0dcb1fd448984310dd21b9c372808b0c6218cc34d945f0fae23944854b2b9c762cac1f083df0b7e09b26bbd4130c6535ce324884a972335dc6b9919917215406a708e3aa9ff194c24054fd8716393aa7dc7ef277135de28a8d770a7215045c954eb8b92126a9dfd3bf110d2cae71d94eb083a521c59554f9a60e257aa7bc8db117d4f162f293c504a1) (ReplayFast.packedGroup 6 0x216c1304085859602142f885ef295a3a8417e83290656399c701803f026a51c442b882d02c6067c74d4085a98e0f741ef825108ee250402180851b4e37b46eb813b015a37dc378896105f6377c6d28017003e094c42b882d116e058c207819b0892025c6d540ad928211dc12880851b4e375ca638ded0276368402183dd07be0f6c19186df04a602b442b8855105a24c40b181650e161c3410e86dc9b4f531c7038dc31d9e3734191813b1b4e010c12980ad10ae20b445b816302ca489c207819b039e12842248dbb1b9d3736a638ecf0276010c1ee83df1db61bc44b082fb1ce6369400b801f04a6215c41688b702c6103c0cd8449012e373a6e3c8591201370e02194c707be0f6ca7a8dc30dfe0c8c1298857105a22dc9138dc7039e4894737833916bd371e25086ff07ba0f7c6db833905e5370e02183dd07be04d46d2825310ae20b445b8165246e103c0e784a1089236dc17d8dbd8b96170c31f4dbb808a53726dbc017004a03ba6d2c3dd07be0bf418b82f50de239d2684c4490139066642b88b7246d021623b8e070526369408c894100860c5c129885710aa20b44078931010a36dc0cc81350526010c08c831704a6215c4078085105a34240b14135826a36ea684c12d033e37320ccd4c707ba0f7c1ed812d1b8e04ec36f922502c61c2c38681990dbb0ddc1bf86dd077a342236ec2cb07ba0f7c1ed837706fe34240d981e1107222341cf94670dba1c326dbc043062e094c42b882d298e37b409d8163033e37c26d2c4771b4936c62c784ee9b4b39aca6389610a2502b619180ac92c30f741ef86f106520bd24a0c47704a2531c1658da51bca3a5c701803f1b6e36c46e18dbd015b094c36f813b07fa0a4c11f83d1109e215c42a88d7105a24c427784f1244a058c385870d0a821c9c0be875f036a08743e7875712c2250402c889f04021fbc05685529b7b046401f8de51b7a0a4a6e1c119059636dc01f8293295a3a841948e671b7b094c42b880f010a04b46de408580b2066c0424db785fa0c8ca564db1852a3a7c73b803f298e3a5c1ee83df04a6213c42b885510a647dc416893112361b2475086f105f6005c0129225039e03bc25084bb1d1a36c41478e409b63192433e83bd257d1b2636f92288cdb149420f84de88ef09441ee83df23ca36c4a1386d905fa11dc6f2824d10aa24c473b8ea1052a257474f44c1858e18f223bc3df07ba509c17e804329160f7c1ee9427064e0bf46d886d923ca11dc6fb8ddf0e161d2c6f8447787be0f74a13832705fa36c42e185cb23ca130423b866d1cca1d2c741466d8db2010c47a895d10ae22dc20784490b86172c14a863f1db111de0218edb04a6215c45b8477081d13061ef91e507ba509c17e8db10db21c2c7634477889218fa128c293047e0f741ef86071d220fdc021847723ca36c4a1386d905fa0c9c128884f10ae2154428884b116e24c43fa866d1bee13046ef466d8c4a0a5473882930c0e18bc91b870b0cda3b72260c7490e1511de74884771bae010c1ee83df0982385437882f505fa1b22260d4c71c16010c1fb82930c0e08fc1ee83df07c21b7c6db82fd05e60bd401285d1051a37f426092311096192414a8e129b6f010c364c25110ae22dc20784c188ae383a23bce9100860fdc1498607298e08fc6f38251109e215c42a882d116e24c42609227129a103c22b8ecb11ae04ec36f922502c6212c27784f10e161c3410e817d08ee1d7c49487490d9206a2260cde909820a3c72244c18086094442b88b7105a13046db813507ee059491b894d039e12846e144c190ae22dc41683f70526181c1ee83df0276059491b894d039e128426082fb1b87005c01280ef025a370a260c6d90de213026f3ce9100860a4c30394c707ba0f7c1f082fd06460bcc17a8135004a1b642e886f1051a37dc7268ed3049e13061fb8293047e213c42b88d7109622dc27886490ca648dc2a68edd1d6a1284a6f40b787ba0f8432d80b68527379c2608e271c32179414984a11c76538c7528ec31cae546417e824d10ae22dc71184bd1d2211342064df590b209326f3c6690f921ee4a8086d7052638eca438df51bcd342e12686e5a48a19e2260c2930dca342c26087c90f72540436b8df587c20f6c70e4d0b9a1637d26dfc3e107b60b22685c2931c76521c10b83e107b61a2c16446e59c4238ec37295111c3238eca718e8b0c0a389c2f2845500b6541a372ce211c4e38642f286e528ee36fa372ce211c4e38642f28e3b0dca094c1838d0a8dcb389c70c85e50526128471d94e310ae22dc372840c9c43388471d4e239c4e010c7488e2700760a4c2608de89c43521c71380351b85387607382c89c33540475f4dbf9c4e00d414984a11b7e103270bc395296d384648886309bf318143184df59c765404a438de78f921ee41f083db042e1b5c1644dd590de205ca544dd387c237061ed8217059136fea808e3b29c6116c2278ea8852738eca7082929b7704ec6dbc3dd07be531c17d86f11da52cae01b840f2532022216ac7f1115e103a168c3df07b6251a149cb2b05260b442f285e31c410b4674e85f11c650a4e5958e3b05aa0b4414994871b6d201e44288069b6f538c7548e9d1b9e113c02d804307be0f84135826d2a3600742e486011cbe0f741f0828d1c96094c743884f072a47dc3f892bf085e3acc263849a859f)))) (q (q (ReplayFast.packedGroup 6 0x1d1c31787050d7252d207fc04f0092019409d8de70302013c024813b0bde1b7c20c841b005e094c2f7885512621c34385877f01963c143498f010e8e1b4478140cb92ba3bda032cde70dbe105c20d8049009e00bc2e4806502763bb42f780cb10aa24c478081810e161d1c6f440cb8bde108a032cde700ca1b7c20b8049009e00bc00980cb1dda3bf411e85ef015203fc427842384a6060618f8ef681ff172432283fd11ae212c3f784ef0a2a10a46ee40cb9bce012407f818104b6371c12d85ef0646012407f818100ca172432286df0832105c017801307fa237c49a884909de1c2c28a84450b7a10a421284231202032c6ab86ad09b116f620b80130b92145422280491e9a150449f4273854e49f212dc0491e29060611e82411e36196c78440ff809200bc2f3893301fe08f478740ff8bce191436f83fd01fe212c01785e7126601942e486df082e012400983fd11ae13bc28a844503021fbc2148f38830302a479d40ff805e179c4998049109e240478740658092013c017865900ca3bb478d85e712663c3a032c0ff0596004c00b802f009e012420d84171bda199432c86450dbe0ff411e85ef00ca094c09d813f109e21546d78dad1e0a3bc48fb884b126225749558d650e1a1c2c35087610f9e1c94486888f073d03fe024804f04e601940a0813b1de501962f78013002e00bc02780490836105c6f686df0cb21994129885512621c2c38687cf047a19141fe884f1096235c2e484f109de163428a875f088a16f40328f1f0a2e3c8a032c72d047a029c95587ef07b21a840c080ff04b610a403287b08b7b3c947a780a708521fba139c013002e00bc02780490836105c6f686650cb2172432286df07fa3bb478d8f091e1604ec2f38241014e21bc13e82991e2e241427788df11b621fc00885bd05ba096c19d82731e0d241628a85171be121be2e4864507fa21bc8f788dd0ffa24142778515085237c26f6cded1bee0c3c1888eec9bef3bcc1918f0a9bdb0bf433286590ba2172436f83fd05f20bdc1c98ded1dda3c6c784813b0636090405394a71e1a21bc1a688dd0ffa3c1c27780630a2a37c62228f129bdb199432c85c90c8a08f419185ef06323c147788ef5294e0d348f78eef120a181c6f4c63f1e05379e0248f5a9bc318542214827a44a13c446b88269bbb111477d4dd78f861b5a6e6c31d03b636ae90c82529b53196424d4da58e0a19cc3164d4d8cca1272693d3c3049d349605484a701a91206054864709013376302845500b610ba499c3210d92076c499882d244933661a6827099a31dc43d04cc98c0e50e2663c60508aa18ca65ec85d0fe51206253848099630d3417b4c0991be20bc0b14bd3a57648fa5e7c4a90819225e3dd87b510db1c643d044858e7a516223bc43f088e01b4238438b84a60f3444b885285a700ec01a8ee484b30a1c0e383a884af050418382df1b56094a0e9c03f072a04e413f886d23ee21f442782df0b5a094a07dc85d10a102de71380851b9a02dc0e980fb060e0c3470040fb9cfa074c14983df07b6095c07d833d071639aa12bc0430be2094c42b88b7081e20b4427885903a6381c1fb813902ca058c38d8879042a1f141f083db0a0214c412b8ecb0dd20b7c16e8395077a0ed472482591979095e1ee83db0a9214fc69241d38be2010c10a87c507b637fc728831d04a6215c41688b7081e074c38d825705a60ef41da8d550a0214c472e853d1a990b4e1698dfe87a3152460442579ca237fc12b82d382ca04ec2808e5a84af08541ee87c507b614046268e5b0a6239741e1813b05a6349a0e9c21507ba1f141ed81d30a02396c2988e5d0276095c66c82d38a7e058a12bc3bd076a33ac2bb8ce70a8630ea0e9c3df07b6379ca7e40fb87ba0f7c1ed81d2816f17c402183dd07be0f6c19b8da51bae02dc7288e6304a6215c42a882d116e24c420780fb03a711dc6638cc90b0a0edc66840fb83a639441ed80fb077a0ed43878ceb0aee39742a18ce681f737fc1ed816701f62f4c2bc8ce70a8a397207dc3df07b603ea0e9c3dd185103ee1b994fc816f17c402183f705260f741e883e107b602dc70a8e891b5204e4129884f10ae21644168165039e07640e9847706860b4c6698cb10786095c66e80fb0aee209466d89030fc2168a169c1cf08ee0e541698e4c816f0f742428e01016e2f3c6fe44858dc217c4021829307be0f6c09c848504a6213c43c82dd067a0e2c732448582721b842f88043090a094a6ebcda50be2010c6ee8dd71bc237dc09c82530dc21216427885710aa21e4416893105be12141de870c9bcf059c0cf8e5c9bcb17c402182529b9f1f6c1f489430ea536966d28dff0646398a6e6ce27010a379472982931c06373419e94f51ccd373609c830d007e0a5474f828f0bd639dc7208253072a213c43c82d89b8717bc370825305ba36ae43c884e9b4f08849fa4da5861e0c3470a42578be2010c1fb823f04ae53ea659c4a30c8e19f212cc293047e0f741f0825885a70a4c11f83dd07c20f6c16983b51966096612c825710921fbc32280a1051936860ce808a8333002c16f40b78be2010ca5180b71c0a384c12984a30331250e4558942979f0e5461449618976534a4a0c7db0ea6250c45583ec8dbb1f6c1f6447787ba0f7c1ed8cc719920ed45e7425184564f4a042c0851c4d04d614a87a0815b) (ReplayFast.packedGroup 6 0x16948f4811e8197183c0655425840a14caa0cc205241d505e22991a6928b08841e18944a7eb23b445153ed807638d46da53d3807638d406b53cf836a505ca17459983861662436c03f049d07de3de87b710d906ae2809220834f06ac0fb81a69b2f07ec0ef483b8fa620ea5d7cd99175e14ec6cb539b80e609c29c9c22727254e5e92783689c031f64700539589ee00b29c2d08b20da116478a537f80ee49f2833c05925511a8638186a09e8f3d848338f46a6d708a42a3872902f61f649b552e7994a4b9c634536b8b4a23ec4198885127a3b740d283110ea54d9e280852ca6cb005400e809aa6931ca40bd92c8a67301ac0348368a6671f6411493198a8e169298bd22f082147ce8f982609183218c4609252a617112c83c5309894e1342983c54126d948b600a922c9e2300cc788526182920bda456c5a124c222b2973c7e1278222b295dc1b3243d4aae3b4930a9c03150c70085a481b71ca43ab40d781b6000c06b52a9806e022494c8938921324243ab46bf8d7e1d5c94dc93d1249491e47e89270d7d48c683684a91f0148b600e8096a45308c40f9522780da110a90ec6e102720b7a20dc41b0819486609c8e76927724ec3a952118b8616fc1a68cd9003e0bea685c5eb1a15095e374825697a700ec5e941d38612074a677c54119dd47ae114921c85db092417651998bd248b2711c03d1c4506a629e81a88d930c843644dc3861e370a7a7c03f29413d362a293189b73178c6dc4cd5862e33527a1c7df26fd3b4e115938490770eec41d4eaf8c223b4a756ceaf1d593aa60a78ea89e77088c2d24e9f845a3a7a792c03b049d39ce01f8e729be300f46f8442387ba108a12dc60704b532ce2f48cb29e470f64a794f1f82064f3a78dc1b927293c2e11593b49e1308b498b4a5b8be2296a169c04305a53c1e1de946694eb08849b5495587ee25524a6c3f7129924de1208936920308f448048ad8fc222b252dc043081927463028607216126e653a89b914b60ed44e849b9876e0f0c4dc4a75949629d41de89ba9d2f17c474b4f01814e192413e4efb8bda2f7a77bc48b021e136a779c73d28493bc630886130f9509ce30b82729ddf17dca604ee58bee485276ec72906913b6e140884889a7168ca1484d29db317342e286389dab01d42204ed38caa17cc2ed4ecf8c32110a765c0710431133e07c84ce9d8f3b1c7f883071fc13b1e18e830920853b0e118810704313afe75f8ec31d5e11548c44ec39d5a3d1275fcebf1d5a3d0a75fceaf22e93ad622690789d673acc186832321f93ace813830f1fd93abe22d844f234d3ab67ab844d1e913aa6108820f1d4b4f2417c45998b32042c10c499d844e06924cdc99b133a176a741c2210456089c5634ab78a723a0a554caa90a762ada751c3b3076a2f6a750c6ad0bb53a7e07b94412645256e3f0895a9d3b03e434d84d29d3702fc2ae849c9d2f010ca4445958b2a5062746c77105c20eb410583609d1708cc9384e898d3633fa743c1b504460782741c7d928ad39ee01f83231b9539de37082dc8f5b15443d687fe9ceb1bc438f4dab807e36aa739c31704a539c6022806b1cdf04b404a4e678002103a731c23d12024aa449b4e61806a38926e6c03f1b99397e09d94949cbb14442334e5b89fa144a72bc34d05ee007c66c4e55901620a20b1c03f02c5394e022809a9ca30164a784e4f8e1a010c98448e180b22382499cb6712662da25b3c5390a8e2d9a726c34d05e9392e3f892529c9308b48f54d738482177c6b94e45834a4d041f4462d8cd618b2721c6df0e15390601281729c7701645b04e39818a0a5a71ac81729d938ce0a481729c5f501c2074e2b843e4cca713c60700b20982712c5e5049d388e25284570819388611787e107da49842d044e98fde13a442548d591aa134270cc0f9045a4e5c0924e15808e384e035809a9c1f052417c4e0ba67a1b12703c6f102920cac17c4909927a2422702c5b50905380e031860f085d372e36f8dcb2449361e2a38d868ff3236c3fc4e01a5e61d5a6ffc17d045214ec3e98dfda63616926fbc7d9243d1fee3fd88b49be3129491b4ded8ba213f26f4c0c10cca127a6f3c6f105f1132626584c9259137760219477246d372e983870c9b8f040c9e34daf8446239e5bb85a29163152c47388b09b5b1f7c34d822b1aaf2c8c1f64cff8fba4c8c5bbd33d0d8d2c963ef83e696474d24453494fa9de023a499c54119fd2416202929a91bb0b0c1c8488f8cb2125a43fc06d088121be068821f0fa20f0c9cd93f483531c9c0be87db06fe0fb4452883311c624f40d4852508aa1d5a424c77b03960eba3c7c3c3077a2dda396c5470d431d4c2ded2f30b4910a603b936688471f8c923441ba80e18c212dc4570bc61d3431941d784064d9202fc05f04b503fe5918b2480cb1784a66405f9bce03fc032805f064617bc36f8049005e48fc42b885512621c2c0c08f5480bf00bc07f8de70bde01946e68323047a1b7c02483fd120224fc427885710aa235c416893109e213bc912870d0e1616340be81d703a21f3c3af81810e4e1e3c4a7895111c6227c292855301521ff402f8dcb0401060641688dd02c6150427740cb80c60982032c04f0092019407f8de70bde1b7c20c8417083600bc009824f109e215442888d712621fd427785151e02145c77d84450c0218540658f031e0a)) (q (ReplayFast.packedGroup 6 0x2cda606d541181957062f293ecaa871ef43e19542921b290454d8a8d14aa2abc394890cab7f1f7c1f64d499a9215045c055838be251e2aa0d58306fe5502adec7df0d8956ee9df933da67a1b0aadcc61b0bb556de3ee9342ab6b151c2a48d2eab671f7c36055b1833a3fcaad7c7df0d8256b69a29356ab5708141098132ab53151c5c34bf997f2151c59b55a788020ffc23455a5aace089c1108b3a9817302c1db83c317cd302e69483b51815568e07384c4aaff054c289543f85020ba497a53ad8ebe06d42a84893a862224c9d64d2ba87e162227cc1c509f13036abf89aa97d330341db83c317d1303660683b51a5556862fc8e74a8ef12948904ab78c3251da350c7d90d4116f63ec85390b7a2ada9a3c22d268d514638195a128a14d1e0689346ab43250c3aa41a78a92069a58acb15078a2c0aacfc06304c5069e04181a69c8b1504722553786fa151ca9b559d8ce651d2389c713066d36463de87130f860ba437ecd910df92fd61dc83bb17e956063ed9580ab371d645b85599808a03ba420c3c51081078e0ad81e2ab2f0c748135595844e08745705593a2521d1c8965591a24e474c3a491ceaa9f195434950db9fe6436c1869046a8cf1954a12c68d0bb54e7e490878aa61f519c0164b0d8fc24c3a585c2e12a9e0eb2584d425241d2b9e0228096959b2b9c566837f06ee2c2a573cb1315b20dcc5864adf95ce0f041e18ade95cf2b9c1df8b08823f1f64041939f03fe047aac7c7bd0f6e1e82ac6c56b1cb5562e8c391d1094646da013c019004e03baa6dc01329b555867aa9561224d56260b481f2ab0f0f0c9e75585a7860932ac1d54106ea2632ac0c7cf1aa5546e01d951aaaff29cc1b98a46aafb0b8412c557b8e260b9419854678f921f1c0a59466aaf30a1c06155779bce55d69278512aae7173c2ea86b687d31f6c1f4556f880255ba7d3cbf11a2e0ef46a94d239a46300c1db8be49a4722b41da8d229e774174874830f22cd36463cf8503066d2f8e1ea8f3a975f3e9c8ad84a522890d1e0bd834697530edc5f14ba5975e36445d28ba89b23151c2a08d90974b14e45d255718c32111a6b3c6731acd13e627c8560aadf100ca9a8d4f8216136a083c7d90fb6353a03cc10700f155b602d8b60aad700d4926824aaad33d548d28455239d559e117822304522cd28a3d14708ae117479b5147a28e116479f465f8cbe0a32ab2cf55230e113c8d255639eaa461c22d91ceaac3066c810555f9de62dc2a93c5f72a4d478630c843e9af3041c0c48078972744347f9831121b52e266bc8b9296e32e245b847598e621d62513ca2723c230ec1bf898a944f289c539837d13212fae1d983bf07822faaaabc7db2aad55765c0821d17e1556e00e828c9c8b05f4722554d8de25532a9ec5eb129d4fcea9e955b27e614e453c553daaba2ae29f9c5432ab5078e1df953d27e6078aaaecaab0a6e2a02aadcaa50a7a29f2aacc5f32a4d555e3ea8d9caa6b1734a9a55558cba126aaa9c0b501660862aa8c07108854b3e17092cf2a9f082c1b2554d8df6144a9cac40527294c660c686fb06d14aae3e793189e77162c9558f3a90831d7c0da8840a43f06d490f554b840a0d9294dd29b0ea9552647288a8aa8f14f45a8554580d2063aaa1c7130df955064c88377147554fe38d87a088ef11dc233553d84420efc1f451b18b96174435b490d8b223c6c3b4890c9083077c42091b0aa770de461d553986ca0d8c0c4927caa6f1f4c6cbc15b1b2d13d627a8530aa6b174c35b5533809605caa98c1bf2a5f0b841d6552d848a09241b152f3a5e61d526cbc21d0b4a23ec47c8833250a365c0d2490d91da2432a95c6110c7554a63e487c703ce05b4a348218a82b3c1c1de81b32829549e3088638aa4b00d49268e609d431ac47505523a26a44542548f9a9c8b089c0ad83bf1c895486298852d0316110a398c405080214b237dc249080a1bec2ed452385ca0d920c1c73103061ef43e188e3110a148aa8fc44700ea0da2a8ec76903721542a8dc5eb049d1e9637d85128eb3343c29945238a46508427182cb0df91d563ac87a50ea9546627a852caa2f13d49105515822e0862987c22f077e4c3aa89d1cf230e11348d24d799aba15246bc55119e3654369ef8f1ea63708a40bd931aaa171d7c0da878d1082077a9c9c17d272549263e7945107821c0c92455078f9e151c11494230f521cb2a82c7d90b494c6e98d859e83f7056c1be85470fb207ec6fe550385c248aaa80d0d708b64332a7ec18d06d14bde97b85a2a9f708a41128afaa9e71f646554eb39d6642447ee8311208153be29d8c98a9db3ba47e3845b1f5d538e03684daa9c302d40e654df9182032aa6ec2e1066d534ea69908c915b0f0c45646bf8fae1afaa69ceb520d907ee0fd91dca99b0b84967820b06d13b760bd8edc8fe7202c3f954898c5608bca4454c18fc24c3a7a3c7d91e8d149639385249e8f08a47a354bd8fba1692a5bc17b03494efe3ee859c9e8f0d2c2a393be99d333a47a354b59e2a41b422d908ca913150ca4454ad8c0a4f12a50c043246d34ce2a285471a65525639483770ead52263ee92470b49105620a871d0bfd253e01a894ea8ef10cc35b5467829e0862a2cc45122f5492692488a28f031e044835457806a398422a805b249950a60c68366815b02b44275427a97a214a08fc22d0a86) (q (ReplayFast.packedGroup 6 0x581e12282b4a53718ac94d95c4a7674ecc1b456058d3a5712b01c22b07d5580669a83b31a3557163eb95c487cf1a8c9e683e7054952c62c883d90d4652c415255ffa6a6048a90bc03f04a6485c0ae55fd8d364d5aafdc43f00e311140388864abf301b404c55e98cc2125aae6c6350c6e4a02ae3c7d72b8d4e5e0c68ef32442281c9cb55bd87c60b229e0c7db045e497c2a193c0ab37007424e537b9b8e4f341f3c8d310e9059e3ef937b07cd05860b3800502c156562f985c90c755396a72824a9b5f1f746d75581876e2edaab7c5fb097a1a4aa33c40128cd54666278bbb076a31725d5c0c128262eac0164fa7977231b41de8c4c9817302c7d342b3856653baa14d11108ae44a25efc03317bd39ee2f78e7a9c47178c71146c98bce1b2296bc28725ad4fee2f895e8a6ff1f64ac0530f844a565227ac73509e9041e3eb81068a471cdc2914edd86ee3b72909c7352a313bee01b8efa9ad31cf4a144a078c424dfa274c3fd09d120d6200883491ab16349fd48318b222352396c7cf0e59060609d81808dfb14e441841099ad2042437e95f3140e1a243db935500424d943e1812b02620ae4a77956f0e360ce41988047261e484c03689472b36449aaacc71b067154feae694bca9771b2caac4a078f7a1edc503953ea8cf18642ed50c5a2563e642549110955348bc2044a078e361a2408486fd0d1a54ac32a86692be60bf408c87b7025a0ae41488331067255bc124850d26aa119c30c8ab70d6e519c26a957b128e281c8918aa91f36129488a4aa9a0a23e6c8628aa3807652ea37ec2c70df926a600b801f013526864d08aa913512686ade89a10a822a8aadec5470a72266a37ec6fd1ad12e2e5c58bbc97ff34f468f83b517fd2e2e62883b518bd27fe38d83368dfb1bf45c586b505860424a7786b10d1a1a443e1865526ca0e3c98c89ff2b794c6698c922097171edc9aa8b8a9d9f570c8ba845123112e2e5c586fd02123b3c161955f071d2e2e08486fd1d9e1a3434894bf2ab2544c2bb86fd058619a41b58695171550fea1f8f6880430064010809aabaf45149cc90609d9f01b476755c38896115c8d346fd85861bf2aa1cca7192a15045aa52e79f8a46dc25291869a93422c7e290d52b82473a37ec68d2a561bf24ffc56d09391bf61b5838f13fe1bf25d2c4331de527fe3cf87b726aa19543348ba50d6a1ac4ab78d4908ce143427f833713fe0924a334d498cd210cc5034ba58f6e4d546a48ef3140f281c5d24d8d8a82363237ec38f0f3e1edc9aa866906d61a5437e84670a1a161419b955d05c24b9a37ec5850df927fe17295428dfb1f0c32a868d0f3e352420087b726aa1ef44ff8ea105ca1bf24ffc24713fd352630c8d48ab7b1ac4a688d4eab73524438754ef80d6186a725ce4b115d4efe02080431fb9382eaea95d682130b1c2bb81089a6308dc94f4d2f8fba382c9df4b8b971634c499f8d2f2b86364299fc2290c2135a63de87b72a7d352615c86b6941f57e4adf4a078d2a1614aae8d910c2235246a846118fba4cfc36241098f7a1edc084953e826b317463d837f1695042638d8611140e1a3432a866906620a4412486950586283c09a87bd0f8656ac0eb8109075e35a44a383670a4656e26b4c6951ad15226a448b590a722d42a44c54729dd281e38d8a069b2356f4adf4a078c221a34a9583390a1a11c2308c7bd0f6e1844a9f49ff8cd21a54aae92e725ea36441248ea1140e56dc4ff4a0f93d6283c50389e5291227fa9a1c2e125e9184609a869505860dac308866902121ef414881d7075e35a6aae93432baa4b9a308c36b058604d43de87b70d2a57ec312861124de1e84334829103ae04241d7955d1ad2256c9238c689ad3319c6528d692b5d491e3ee92470b45060e6248183192d57ee3de87b72a7e0ae4ab7868d0caa0b0c09a95fb2bfa1adc30c846eabfb56ac3e186b1071e0da417282490bb54b9e9738d692b6e388463455fb84de11baab9cc5d12b631daa9ac32906d154a662f895b1909042611895ab03ae04cc94f9229021254d4ab99528a68731dc63c8b4b2bae4d0aafcd3452b6557d60848132a6af56f49ab52e7abea4b9a0d4c227035156f69a295bca9ff02c4a7f55f7a0b2129482d55f5abea56dc5e255f5ab6e4df463355f3846a0fca9f5cde50be2010c9f555edabda0e3a7afc93f1ebd42762f6909cabe32d34644837f18bd04d638d8134a73337949cc8a5a826b1ef43db8134abdf0ce4af6c34d066d57ae28587a0abd317a42f1909aabcf17942f585f12335186e30d927cabcb423c2519082abc7186c157927cabc3181c9e241f78d1a07daaefc6df0e192e2e5c5895b16f557762f9863cab970ed4ae54d6998ce2f141da8c5491cf1f744734d319a62256c6b455db8d5a499c6a755d9a2223cbc22d9128ab5356a46b055d798f631dc2a38b4aabab57542a1854516b157565aa8549194d5406a808f20aba73cf48b1845b2281493602c924caba33f840cd9050a49b00d49268252a4ff135493f530f84924c3aa5dc0a729753be601f8ef8ab9f17ac12955a58be24fb2858c05b00b242c238cc7190bfd5576ad2955cab9b1f745bb4b238fbe2c8c9ac55cb8366369aa94c1692a514d0e3ee822926855726113837f2b7d5576ab3955cab8f52f43158b76ab8b18ac36355c3845e089c5c555418c56473a59bc2270442) (ReplayFast.packedGroup 6 0x39260688e48adaf0ffc200967f08cd5b4e35a96d2adab29343af938d14cd5b4e2008403022a1382b68c6a909b1480608a9200a95719cc3084d9384524aac6c98edc97a30f0c5e84beb97a22faca5556cfa25a42441899166ad9b1e743cb87ca96c72d8c2a4854316d12d8e678854716c522b64568bbaad970b841c856c98c3a1cf4a685579838e55e2835c3b728e93dfeb648f7f007a41aab64c03b00863eb2b63c6550cae1f2a5c6c54702f60ddc5c656c5915a2b72a8ad5532a295b0e1be8c2aaa6f0f14a9b55098be25422b60c43926331cf498c56bf8d1e1a142ed56bd98d631641db8caead7731946268f1b18c15ae61968390ad6f474c81091b72116398c86a56b5897252bab59d203105d0bfe2e082feabcf05a419b507589464482249c10f092541ceaf393fb20ea177c83956b199560df461c5543978a2f242a38b2ea9135224aa156af990a2d342a38c88ad5b061c2984cd18fce3342b55c7f52ccd5aa6b478fc6ad4f13e42c456a581520352a8bc4010872545c2ed567780821032082c10b020a126a829d0530e8e415a0ccc395033209fa249c49310c9541625c94c2a9fb1e7cb2954d98d5255c25f0c1b517c14fde1169504a56f4adc0b04dd58e7a53f26d2cdd5294d24462199646908b0164a6c482facee4c0a316c6610ab612722ddc3ad282513be2e585c30c71057e2ad95e88287050c422400f8a2e18141fc87470dbe057c0078009086222fc3f888bd12622444426862d0e09074636f948c82bf1b7c30285e70a2e1d1c27788d911ae1fd44978da4810f067409d83fd0072016c229851703a216ec2d98431118620bc408801102be031c04341d1833a04ec01c805b0a2e13bc0e888de97a70c8c5e941d1905e20440af80d1010d047607c8591114a22a441988210402068c0e8811c900f05ec4038edca76f087c06893b68f230f143818790a6b30ed49ac4bf583660ef40f04be184464abc9fb855097a32f445f58bf517c14f462cb93d0ad474f2417d543f8b861a4a0fbc1f7287d52bea878512904f1b7c09d94ae8eaf0ab493e41f989ba1edc9aa41278276373418e85ad104d048609081f9024d14a63eb88a5114e24f449385290ead5a861eb817b10495a7e10583acad3b1f540da8da6ad3711d4a03559d8e6e0d9c1b482e50721501e2d193f70aa52536a03894c96571f44ace492d80b2178c22d8b2a91132224496533da67a4c8ab4cc3851ad11f1e3de87c70f6e3bc493756978a8a16925bbc69d0fba2ddca305691ad223f2ab4ac3270721265e52f8a5d005926564cb899500590b760a082dcad271794126532fa65e420ab48d18d09524762b47d18909524752b46c7c329de0d9ab45c659093951de7cc947722215a261238296a13b178c84e56878952423a069c03b04a6529406956858be65a043495683a3a246dc2538fc4ad0317242e0863aacff17342e2863aacfb173c2e3863aacf717542e38692acf3174c2e28692ac0f091cb035677a4422012b3acef3140e35a2b39c2e306c159c63de83acacdf17dc30a845f0c7d59b69f181f2997b32f4130566b8072076c06c56698bd61b94a8d56678c0e18c2b32c22704562b5ab31d4250f415986324867cacbf090405387eeacbb502c49c548b8bde522caef565b8bf6530aa3cc4b7009a03ba9e1c5f108b251e28f9d3c30b5616a48f9827ca787093c056884f0b6247dc13e4cc78bca39849e18cc6815b02b4127565996ae2f1c0ad8c38acaf03dc9f05655840a169a359c3e10d661f2a9d3c615087d07160e481c4a663011499843e98f1a4e9c1f444d789b2135c43256538bf21a4ab28c385103d593e0e5877b0759078e1bc81e2ac7f17e42fa86d6ab5f100c2fc963e8ddf586c37786eb042a14c293ac3c32b5d484e3db87b524e907160e2802c892b13cc90994550a5e1eec39c820b1a1e176c24a856089af083426b8560ac9b14bc29682130f86137ab25c4350d62137a9c6c1cb2719027ea4a809f1db91dde33484c48ee71dcc3bb85daac931aa443254e7a9ce094ab23c10b09bd591630987350bb5590e1538a06ac830ae4503563f8cb2176a6edc2951bb558f601d88f4816316442c680b10ca60fea230c06d08c2026ab1dc04908c257e2aa8c4d72aa158be2c8858d2c5d58e60368466ac6f140c76656358dbe16342c784eaac67237c42c8900a66302e401644118b1a163c36f8411266213aab18c0b301722192b17c0a908fd58b62c6858f027613b2a4fc7f1293d4a263f49288ac570bf49f540afa3ee02bc13f81b70fdd0b7637482dcac531e242f3867687cf040c1f354c1845e53029c5c681271535360608d4cac4b01dcb12562795d6020c5a156258c42110ab11c7390a6558862e485c10c7d52362f7948c8de71bdc37987ca8a6b1cd43e586f70a6936ae1918daaac3f17ec20e561d8c2e09c2b0dc6ed0dd61f2ab0cc7790cca0ebab0bc16902da043299ac103266958561f681ff114a20cca1a54258d065092b09c41f2899584634d86c4a6a708ac9a9560f8e4e15043ab5275886649d410984de890334944628480a6a74d4c092452582fa15042925435844a50d29a0d3412b7d51863ee9460ac1b10cca26474f8fae518447d88fd127a249c3a785298f5e1b1a047c37f24bd023629480750889000604780010119478621f91e12c1718743e55601a8fe5802b04c62b1871))))) (q (q (q (ReplayFast.packedGroup 6 0x2b142c0857715262ae423a8996947b1004202852f0e6226ac390817512d60d2444388ff040a1ed450c920f15712866114858527622b124c5c401080a121439887b50a5e0814514821308061f0c270820b0f7615842eb802b004600a400d8a3d0a8e267c4cc8a411302160c0f99453132a143c17b8a19131529062a38401080a14bc10984030e621f0c270899904161eec2b0899f0e4205d44b58349110622844438223036a3c8c4c68988947b26dc39887210802101424287b50a5e0814514817512d60d2444188a1110e084c20187c309c2082c3dd856113462abc54d8a3d139608740da898d1e46288251ec5d70056100c2c181f328a62a3428782f71466286623a90f721ce0c7c81f49c38aea15e44e149b78e621ed42008405283214ba4c6c6dd13c925ae20084050a5e081439887b5090a263452385471482169c9aa85790aea15dc522896b136e28f4524886f27ba279450c4a2986d628a24cbc8ff113e265a5f5c403080a4bfc5f58a51271a2a825f5c221036a077a5e8c75f0faa1e3253bc0a90ca609fa537c401080a3fbc28b8fea94b700ec0e847ad91d6163c28b851f0f5928dea248f06842308443e54a2f90b6264243dc141072a0b7c43d92be93d706fc1d445218a420ffc20089eb2a25289e2f88df093d7148422489eb004617142e6801b144d28ae1898de4945349c46064a278982026250bc5f11bb9148650b852101ca3f02290ca270a41285e53b802b07fe006c2028a1702e6144a513c3ff08064b9a512c31f063a40b250bc521094229dc014801b142e03bc1618a270722449a50bc5d707fe100c307879f287526d616284ae92d32f445f5460f9fa229bc8c184a71f6514868458a770bae17141ff8521228a296c45c88b310b2246c4b4860f0e3e100c8ad83ff228a1dfc659869122d5183e8b685830c1d25a61ff914514b622e442c8de51166246c45787f10802454401580230052173400d89b512d245b418c8901061e441c8758cd90b0a42ac4ca8579152e494c6ff8a8c92d3175c2e28968936b175c2e2860f22da25a638f840322b60ffc8a2877f19661e7c8b5460f8056006c4808173200514868458a7713d6183c29089690b02270c1df84af05864b6a4b4c02b003605cc2e28ec71cea4b92290ca290b0226d41ff84010806101451b83bd078628944f284af271a285c51783d912d24a9c5198a2b1d2e45e4290918e94571f4c90f496981ee040c4b48a1b14551486200840502ea14842978a2c9f834b6c4f5460fa1160ffc2018fc10c1e460c52d88b910b2379418f831d238a143c80e4fc187fe10148c78a5b117221646f2831f063a476c28790288c1f422c53b860f0b0628a2307c23d0bae00ac1fa83ff0802100c2028313063e0c1c18e85831f82403c7638ff9202a17c452d82f905ee22bc45b938d090a0d343f88a8b15123f94272860f1c0611ec4234fc18b06175c01580230052006c2008405132a16142878579152e43fc54682f71bfe12145444a7794ee0bf45fad3eb211529be2518a6e94ef0ffc8c34a73806a17ac372824e94df12a47e04a6b8c8e128c33c49eb87fe1004ab289ea94cf0b841b183610f765a7a4f5d5a713d5298618c93ea949b17c41274a1d8d3a1a6c50e96d3150d26f634e869b153e5b4c51149918c1e567a4b8c7bb0f4112be4b884af14ee00ac01180290036286c4de8990943710042018d4e937b12bc53b89bd0ada299a4deca6f14c229ac2578a7713ca286c23a8f1f2a2223344658a4d11da23dc4cb89bd27b609d49bd499792521e8c9ad497193ca0b242578a770046006c015802912e226462c0899692e326444b88a6f14d608b44f28a1b17ea299c78f88cb11ee168c3ec8a7297eb12bcb6c4a6f895e15dc53b4a5f81ee28ee116812293235ba453044af895e19a451d89bd07fe100c2c18a5f132225c40729278932312bc51d89bd0b06297c3398a6f0ade299c5fa8a6b0fa6279450d8401080608b42d188f711963c7cb688a60895f4cfc52f899114de279450d96112a1a0314b748a611e3e11d446688c7095d54365fa8a6b07fe100c973950d14e5510611694410b45584651d89bd0ade299a99fca3b2c2126465fa8a6b13ca286c34e933f13212fd651d8579137928ee5fa8a3b0aea29aa51dd6e714e61f3c51d89e514360f6420184050b16088ca8685a511ee23fc48594812da95b9e4f28a1b0802100c34a86a309b22982a86c54713212fd63bf96e72cf22fd4b748a610ac654325fac77f2dce59e420084032da229ac11187d314be279450d8403080a29842d188f711f2232c94289211e3e4f34533938d149a2fd42539474adcf297c4f28a1b0802100c20296e7077a29349c6950d14c25ba453793dd1a9e25c2a86ca6714be279450d84752a1a49aab73ca5f039e00a41ff801b08065b9c5379279058e03bab74c40108065b42b73c9e51436100420193dd12e25b9c6a78a60adcf279450d869d0fa2100c202859126c6299c9c68a4d16562524a408a3b14e55b968f388fd0b455b8e1aa8270adc308b430856df8b222662b6ec20324e15b6eb6d8ab90fba2afab6dc7d70fb22ad29efc22d2b6d1bf61be86fc93cb0adc4f253698a762602532d36927be24a251dc401080a1ca43938a3b090a2992b6cc56d14ed58462c189bca50703e425284a926d24a0cb0855c78a86571aa3ac3bd28e9) (ReplayFast.packedGroup 6 0x138410587bb0ac225ac1eb817507ea0ffc1ba821d01fa2ae45598a9f08ea3dfc00888ef11d6234447b93cd0b46288c3f089e481fb05d41ff84030a8e2abc54d84751efe06d42c6821d07ae0fd400888ef11e6234441293cd01f22884160897a802306d412189290a9e1eac0a094971062237c07e810100210dd612183f507fe100c4d189ab133e2664b6f87d9044606d423a935b1efe23dc47587ff0a9e03f408081410ff2525a166c5b903eb100439887c308061014297821309c2082c3dd856112d60f5c39082cd134626044d5899f13325b7c3ec858508ea26b43af81f51152242c351898913ca08bc1ba83ec859b1004202852f04161cc43dd896b059625e42a389cb12fe28cc16683ad14a925fe102820b28a525e620087310f86100c202852f0426138410587bb0ac22ae44e78ab3153e286447b88eb1e360eb452c4945928a15142a48ab8928b268c2a189aa8b73100420296550a5d147e2bc89be8a33146428ec4af1556175c2e285d30b9a266c2a385b88a33147454485750a324fca28ec51d138e2aac28f8aad11060f0c03089451542158c9d08aa4928b0f0c11087db059625e44a2836b0e960deca858a2d02ae0cba4bcc75f036a0f0c11083ff080622a4451883f12422fac0f0942f0f1a04e45e995f691070f0c11087db0a8e0dfc55289450aea158c45488a315122a8441f889f124206d40f0926b094e50ba28fcaab0bae17142e985cd0aee147a2dcd2a7154914762bc8aa50bae17142e985cd0a3901862eb85c50ba6173444180610b72271c2bc8aa50a3b1474555464b8056008c014801b0c96160c476ca8d0a7626522dcc0610b7223362d58ab90a7626aa399c5850c974da44e544838802100c20284828b7315e44c08541139d120e8df85172341018632580610906146c2dc87058a821c12325c5b900c2120c29e85410c96050c38280d10aee26b44b183c326aa1fac25747058056008c014801b0c9f15d44ca464b877e182e95384ae8b73018424185ab8a7215044d1451b8a362334252860a8907018444185d70b8a174c2e684830a3f2a9428ec547133514661ff84010806119c262868b2cfd120e24185771559120e1ff84030efe15d4544848312f24ff4264d67924f1120e2418aa727ba21bc4f28a1e8907120c9f385751511120e1e189b480c3220c555848300c215d42bb84c913ca12bc5628a9314460b141618abf27ba25fa264c3c31589120e030851b119a182c25283498aea2a4a09fd47d069101864418403080a018409f8aa51542088c9c6856d14a22ab43b08f070fa60ef4a0a888d02ae252497286ff0f1904fe0308401080a1ccc29b813f119a050c24185171efa0c7c18e8fbb0a1e3db2241cf83063e0c747e7850f1ee1050e1ff84050286145c7c193eb1f61050e1ff84011f564fac7be413f8a6e0ffc2008403080a04fc0ed8143090613249f584cba302145c8b944c98802100c20290770a2e4212241c403080a120c28b908520360c7c28791c089071004201907720220c7c28791a28287076c29b85d700560ffc2008403080a050c28b84830a1e29bc7ed8519200d120e28b83ff08021014289848320d245f418f8a5a890702a40e7802b0036100401e84a5081622bc45a88bb1262120c2d585b509924204a6a82fd02e5132695283c50e09050e29b83ff08021014325850f028646bc83d917708ff0c7c9f541438152076c0ea85370446163c202851d0a3e050c3e983c508fe00f425293eb0816425445792a51176381223fc0a907fe10148378e95232a00ec3c188f5291a213c2da88bb09920fea0a1c3ff080a050c8379195063e00ec2f795b911e9050e054858f07ea101401e84a5081622bc45a88bb1262120c23f85ab0b6a16e421384cb0e0a1fbc76881428c97076c2eb802b07fe100c2028a6f201a3f7c28cd3eb05fa0be49c68ab2827f14dc20084050a3602a4305803d094a102c45788b51176235c49884830b5616d4325864f22be088c2c785170a3213c473c813b027e077c7ff88390a1e241c8aa87d30e09182e1ff8401080a182a399c3ff0802100c2028aaf271a15ac2b68a55151a2aec1de851b119a1294305d1430a2e44f2030c88300c21ccc5528a9b134614fc3058a7c8e67220c0308732919b10042028fa10a2e3e9245fc3d311aa2332399c7330a7614dc443c9990c16264a399c5d70b8a174c2e68a991336151453c860b9436182a371c0d11d3d182e1ff84010aa34b6c2344061836a163444185d70b8a174c2e688870b022ae411188ed13ca12bc3d68aad143e1d7c3e993b107b21a8c081899b11ee240c269854511d61ffc48396a10aa2018430586e30e6622fc21847ad8a76088c0da82c312c603e44d689890fa61a8c3d684d291db23b4556898b87861f8411181b525ee168c0ab88f925ca248437f8bd091db14ec47693a08f5b1eb4a0f48ed878626b2466c8a914e9221e44184cd1571146e2008403080a453428b9158899b06d411188870bae00ac01185c50052174c2e6801b1336265423a851b131227943f085a3280e23dc3d588cb11d6133428b854e8a3711d41ec8f1f0d46040c466883111da146c2a748878a762aaa441c4010806101424287310a5e1c843da87bb0f8605d41058205042615842708a2912d60d2444388831142262c4d58ab3153e28f44e7821d036a3c8c51189e5128a)) (q (ReplayFast.packedGroup 6 0x17362b2849e84a3274c32582bb056e0ae430582490b8e175412382510cd21a4c97a857f0b9a1aac4d880d112fa25bc4b6869b076a4df2355c97701a227122e6c6690492091c2e385d50d264bd4501896713c226c44ee83b50d55094615b82b90c165a2406280270b9a15fc398897d153a29b452b8ac101f20942398c0c50c16284c398869b13e51cc633987d113e6259c4f080f904564b0a382c21305691abe11595fc8d5708aca3d80f126ae1a54b0346a3876e580a325c9d3057225cc4e98245048e15e4013864b151e1aac15a82070b4d192e4e0864b152a274c3058a850d36087c12382b70b72297452783b526ae193e33482968c971ae4123877f2cf60a5a305c1150d6a581a2ebc47514c9174e076868b2d111736124824713d5171610292708993072c26445b98492091c97a45ab8d5e0ad22a8c3851d15153e3dd87b52dba0eb20fbc01103ed036e3ec80da834b1ca40bd8833110a24f40d28edd0a7f1d4c29bc15728b9148635a955485b7098c2d982da8a3f07c428ec0b92705146e30385e50c6514664f78a030ce6284a266ccf112b6337a04cc0490131132eab284cd0996112c7a444e787521df2270c3c1180513367a284cb88a611648ba44c98492091c3bd83b0824f076c09344af8fbe355a210c5f30d25101611393411339100e2f6840e81f7264407d8de488031dc497143ff8fe6022a1fac2272b7d0dd63149240869306e4b4d42cd884a139c97842c1845237f20fac22925550406116932481fb0b8419740298d3a571a011c3bd25f9006e9cf88f88023148400880fd119a008a008c01102024ff4014801b0aea0dd2080c0fd004610040fa84a12dae3b642bb9679059a14f455f8ac50ce60b04080844b23650b360fa96d70aee00441a480c514fe2a0c28f8673059a182a1a4d6d706910dd62bc80ee869303f40118563156614f453d42cd84421f7cac341f5869203f4382802282870f0cb4e40fd81fa15e407e8143080200441ff846901ca4b6a07ec401080a14bc10287310f6a00441ff80fd241e050c23480e725b503f6200801100520ffc00d80ef136e03f40a1c94507ea264a011c0230a3903f609684688047174c2e685c50bae266c5558547154a15dc2bc802315590186374887a8047175c2e285d30b9a266c4e388831555004607e8023002216ac55c402b8faa4d4a011c0110a7614dc4c98011004607d425080fd0b8a174c01586930e66008c00881f50b8a174c250802b0d26146c3cf85370a7614e428a80610ada0b344b180d102860c1c1858f8a859b286c4cc84cd133d00ae1ff840108ce004401186d103e9008e015802307fe100c26286d1059a12bc01142cd8056008c07e801106ea29f416696e9153610841ff84012b8645d2166c3ff08060b321bac02b06ea008a015c02301fa00441ff8401099200ac257846714fa14fc4d144af802214dc1ff840108ce16042c1856b150626fc2578a7a899303f40088ab50b02160c2b58ac3139a2ac4257c5370a76262c4f284af0f5a221a241c275052d090e3ef86c6805703f4015848314420f64312802300220ffc2008403098a13246a78a9b0206132c49582428997268c32585810ad6087455d88d5155d090e33482430d821f442c08aba899319a41ec862512f603dc36185810b0615ac4958abb13962abc10f88d4890703f4015802300220ffc20189e5098a19a4121862513461604325822724ea2aea121c69b0d3a2a6cb698a2080571894011801107fe100c01582430eee4cf2121c53b12c500ae31280110a76008c07e83ff0806286c26286691332192c1118242804703f4008802b004600a400d88ec81fb03f400841f587fe1004202848303ea132425384cb1f61120e20084050582120c2528fcd0a2e3ee2265c5171f5513261ff84010806101426541f58952128c0fa42c187fe100420291930a2e45ea080c3ff0802115ca2c40fd820203f20fac401080610147da85171f7d0406015802300520ffc00d84030a8214f44c985770aea265426483ff0802040207ec3ff080226ac29f8a810aee15d407e8101a7fa154207eca9307fe100c26440118a32004408089c30056008c014801b03ea03f44ca41f583ea0b042c189808583151c2c189ca83eb160c4e7410188021cc43e18403080a14bc10984e104161eec2b0896b07ae1c840e7810103ea25142c482c107ea0dd4b6d854f15722acc5628abf137a162c3af890b11fe4d6a2a7c21d0802100c27083d70a8e0ddc5578a9b156a2aec2c681b50d361d7c9a48907020622844c68a2087eb29f42a38a8086eb10041ff840308ce0b3636884c485830ffc2008403134626644c9822308ce1314312866904861b444d342438d36491a0fac02b004600a400d864f12d615d410e84010e621f0c20184050a5e084c270820b0f7615841eb82050f6a2a4c5458a87152e16340da87cf0ebe169c9aa8a9112ea287407c9348820315dc01580230052006c0808581132904062c080fd951a151c54940118802146439887c308061014297821309c2082c3dd856112d60f5c0ba848500c20fd41ff80fd02025b6c0fa8375043a090c55c8ab3153e4d6c23a88f71efe23ac00842438942100c20285610596151c54d8ab50d360eb44864101936e146207ec4010a321cc4202852f040a1ed490780610a320b3420087310f86100c202852f0426) (q (ReplayFast.packedGroup 6 0x281c77949c99392272c5cf85391731272e29d8d86939336146c68b9c938f1b842f387890c921c3449791f710f20662413c31b0336209a4e2c5f11c9d270e42482fa932b26540c3852e938317d473a49bf8faa572a4dec69d295526ee3e88673290526e640994a8936f06d4a1949b58a824e4a4d8c7dd0d8d26b607b89969357437c826830d1fed269e103920e934b13cc29748c182f605f446049a380ea3b2a4d0c7dd26b51dee068926c8397072c3bd952e811f240c455808e933f044c016499d930a0a2444b85da9337281c9019624933306d41119406932f08b499349958a5a3bcc39a82f693270aeca09498f847a53924c6c22501064cecae248c1918226424c5c0331b41186630c960a802300445d5498980225afa4c2c01128492606008933092fb0044b31477380221dca24ac011092925ee0089644838b00440e24979802259b24bbc01127c525d6008961692e700449c8496f802257324b6c011271525ae0088ea092d300447574967802251aa4b2c01128d1258e0088cce928b00447b442ed80220bb2494c0112805243600893888d4b004435248f380224a02477c01116e923b60088d0e805b004401645db8022176a46fc9331875235625c888e8def1bdc2ab84fc89a300fc26848cd807a102a108c20f042114662e18518910f1f449f4488384560fb243dc3c317a1090e34e824290630f8c4b4480784525a5a3e3c7c90f8d1bbe2cb86ee868b1f6c1a2472d80862932351c5f1213918362f28e728bab08bcb3245d3817251e22e7c1852ce5124e25a965a84a31ab4249410d80220a64128810c8b8f0f5c9a4457f84464bda28cc5cb2a9907ee11481fa874308a43964397abb6591a1a2c37f1c89078e11381e2868706ecac4416786fa4daa013c167004e0d141a1416782ce0b1428c85d482cf173c1cb83a10686009c12883d904920914123816701ca0a5c2b9866913c2280c4ed89f70d3a1f7c6ea858d0ed227d42e38a0a82cf0d0c1cb80e5048e0a5c33485cf0a3209444f08a030d3a059c1b6857f13ad173e16183968b8f1c9c32145878216219228cc3430a3203940138247052e19a416382c304924bd41288a0313ba278434e83b313ae15fc6c88227130915fe013824906d61e7c1984519804e09441ec8247072e0e844b380f70a3208ac2bf858d03721a2414b80c527c22614124824502f605f44ed8dd513e915fe01383430ae627da28cc9e1058a0e5a1cec2c5071d0e5e1d08a0312ce0d0c01385730b0e0944013834313ee27bc40183458afe27ea0d2c54726660ddc0d288fa8687009c2bb89fb0a321a8c2c585c705860e741a283430b9e0924123802725ea09441ec8a5712fa0e5c1ca80f7157a201c4d245198b8e0b0c12382510a320a5c0628e9f12cd1466128869d0d4619a4308439d86860924123802725ea20c42e989b0868b0924123802725ea09441ec82450a320e7443d82c5058e28e44dd860d12de375407b8a63068a263c538817d1bed0e7628c83430492091c01392f514a6272451f8a6907720e74518487b8a320d0c1248247004e4bd44d8887b14ae290c53683b9146a0e761c2839c90f714644f083430b9e0924123802725ea0b0c4ed8249048a37544b387dd04a20f6407b89dd13ea26141cb91ea8ba70ed44ee43438ba6276c1248247004e4bd44ee82452152173c12889fb053a0a6c2ea86a30b160b1450187dd068520c616289e08d4708bc116822313760b0c4b245d38ba627ea306ca4b036626ea2e9c5d30ba9182e38d83908bb31a749ab45d5a74227822e9c249048a3754123802725ea09441ec82c3058a27744d889fb140627d44c2896703661f7407b91ea873b009c124839c8b9f171c16285c704a227ec50182c312ce4acc43a88ff2645171e4f08519874214641da89b08a334e844fd44d1861e523a1d0c249048e009c97a89dc873b1c6c1984277873e09dc1d04027873a009c128851909a2278450989dd0bb20b1c2e78761140619a47a18a13004e278430589fb045e4eaa268c519073a009c12882990592174c01389b913c2284c4ee84d11361146601389e1073a009c12882990b8e1754123860d05921a4c14b80e5137214648b2460d873a0b1c1238a1313ba17644b387d50d46228c490860d052e19a4835460d92ce09440628ed28c17171c2ea8247058e26c407282970afa1a4a2ecca13076e27722e7c2510532091c70e829689a329d445189210faa06cc123906b0736369a264c5cd09350e765098249048e0ea40df8027073a27841e189b0873b009c1248247075206fc1d5875b099227844fb89b104425a741cd93aa804f0b0c162802713f609441238967140608b434e8e9f0c220e6e3348e3884ef09dc3064027858a15e42ba85c70baa091c3498027052d0d1612482451baa17642e385d50b9e2682128c9d304a20ae44b3434387ae0924122824721d243241a190a884a309444e982b713c1094612893a113a60e6c07c834513a609441ce83b5076e1a6c50989b10c161344325c8cb11ee4c8a305c57313ee11d42c389ee873b0aec5014345868a274a1cdc60b13e50d1632589dc84a309444fd434387360e741a1834525911fe607c93528fe7410418590908f5b104c2334777a08241341818fdc8e6756cc9a28b248e6308bc30846ab845656fa128c57504a1192e124824707520eac10687bd2c0d) (ReplayFast.packedGroup 6 0x3da284ac53918cd063e545818ea10b319c6538c55178a42063ed95ca9f9f00742234c31985e30a46188c0f2a2230d229ac5352c46176a7b3c0411ecd11860248460830f061c7e74edf8e723b7a83dd32f1f0141de2fd94bea0df322c62f8c89169a32043e789b4a0d732245a68c43174e3212834cb2f16b62d240a18b52a07f1f8c36b87bd2bd5375e3da8dd6a06b00b4816c147029a144a815c3672d960da2814c353071d4076477838e904f00cc413501ba0f2422c2298f14a02b104c5c842dda5d20b72808c0b90976157424c500da15e128c85946618cc21df2803d30b20d93ffe3709090939b0f7c39e89cd0cc61f2a7fccc5d1c4231da7f7c0bd00593fb664292e118bd3fae5a18b4906f62d627f2cb4d190a32240478c5e9fbf1bdc2894fd78c261cfa59fc5c5167d3f4e3f187a09da32a6c54883369aa31be41984b81970256d46a84e4598762d949ce8cf89707150c5c14d879c8a361c18c902696db2db47684fd18cce176a7e7c4f70a5d3f3620985129f832a549374fbf98aa1d846544d9b8fb21f3c6cd4fbb8bea2a6c38f4fb995361bcc2894fb58c2a588a778c3dd0f962a1e5438ef09f631f1410a85329f57199c4bd4fa582d600b27d0d1d11eb211648c54f8b9e5e3e2622c91109f071eec7c14f87a2221d248c64f838cce290a7bfcaa70ef93dc631185da8763070c10c814b07613db654d943a9ed3164c223484182b621027b1cabf04d53d0e2f292169e57290c3e54f1faa16320a76bc3e10f961cf476b48ad96e2317463e88ad18ed3c6e11d838f06a608624cad25713293c1632b8ef18eea176a776d3d10e72176a771c72906e21a8276fc4390c453b663be87ca9daf0f8430c92949cdf39bc782819f1ec52db65b68edf033e3baa769c5551bd13b465b68ee29d9f18642214ecb9e5e44a422a911c94871cec39b85da81ff03fc5214ec38cc21f2a435c86b0f953a867508ec322e21d2c8b44ec38e921d348b64ebd807a106a757d14122c611348a74ea59e7a458c22a914e9d4344348848747220d3a5690592789cf3009c4b7c7e312de1e82739c61f2dc539be0d0819b2055394679595b1220d393e12a829315220d6c55385da8a7331ac29c8c629c9707bc0f482189c8b361c7ee4e39abda0e4271ac2e70059387611d82189c0b0c5ca4e418f831e08626d5c13b1b5537fe0a48c0c85e30bc42ed4ccf999e459a4a6c5e5129a37e220dc5e3083537f61a68ed692d346c44b44df7825e04a410c4df180ce538a6f6cded1f12177c7c34ded8bca17ac7e94ddd841a084c0aa4b6396c630ea6d3c0c30059368614486669b1b00e441688172659361e18b831b2121361631f8391071e184ca9a4d0fa94a343a6abc03b1c6a343a6a7c8ed0a5d343e01d96a499e31b7ca494cdf858e19021d1c3a3052d333e191900097a3474c81091c71f8a47445e8908a981b2a4417b4bfd88ca2ff43204c038152034a5fec2c708ca02725f6d1c721f243548b08061236d2fae1d3828c97a702a45384bd182762f4a5d5c1c5091a030a5d4cba9062e0c047f64ba99fee0c3486f4b9fa042422c18690f8973b071c5ccc1c300592dd62d987010c5d2cce05f849c964b17cca824b0ba222067c8054ad99d9e544a047c08f26652b5e4bd87588a9f0b842a74ad3a5be196c26247838f9e1ea43c18750958b17c4a504ac3928a2b0608682b4957f01cc0378218957b083494791e30d5a137a55dc5e123d92ae61889218956b011c5424ab384664c32558c32327d52abe5578ab1034206747eb4ab19e1a067c7764aafaba23c5a4d1c5eb0499164e2c989a2955b164c9ff49cf8b26273a30cc5930c312aae2c99514954f164cb634aa58b265b32550c5932d451ace2c986b28a6b164c29a4a9f8b263a9254ec5932aa51bce2c986f29537164cb0d4a998b26478254bc5931d852a562c98ef09527164c95c44238b26108a548c593279120d62c98834829b164c0a649298b2624a2547c59328012a362c993ca9517164c97d4a898b264b4a543c59324b52a162c9920c828f164c0a347cb8b261f2a10cc59304312a0e0228e6e9503164c0f2920c81ab002c00280d494ff178c2074a7d858e4bba53dc06b26dd29e60ed80d294e348fc01d94b8938b1b7c4e245938b263af2537c85114db1fd46fc4a698c2a11a2532c4690c2a18ea531c2a7052d29762e1863a897f12fc77248e1806a238252dc44927d5296636f8d7294af4bbc1b44a55a6de0aec9774a53858a1902528c0351ca1293e01a945b2532291a526c4a92b05292e69386328b2f115ca8445938b26165ca444a4988b25422523c03500b2022a522d0350f124662521cad715a614e456c4a418026507251fc4492b0528f618c8e96947318542234a358a2e284ca7b949694671904518c2c7013928be517884e945b1b443204a2996960de462e4173808e05ca511c6170c7928866f6849e943f1b449684a1d80824ada50dc2b50591286620984689427145c9294a0b8a2e392a501c03b291927ee18f824d10aa214c498891b13ef1c342da924293eb18ac5e4478f8f1e2ff24f9c5e3008248da4f7c05707fd279601f93c493c323f48f38a3a858305f416049dd84520df42de49db81f24f1a4ebc37d28a11e3e5d48bec8b8b1e3c59983b71669153e1c2854f16160d943d985c493a7005495849cf808a4ffa4e6d3191397)))) (q (q (ReplayFast.packedGroup 6 0x25fca4492e683830aec1c8838f0382454414b95311983504c93c8fe483830e441c786cd0da61a2434086871da24a04906832903811bde2d382050fd201b416392eb25b2009c1c8838f08c21b3415d86810d0e281c9408a431e560da437b83290a252c76105920492ff2e44a0341c192fe009c369868112da290ca3281c12815276e1f68e2111424a2c58e8cc113b635ba4bfcdd712fe0da2a05c20528a5501e62d95d68d5b136cb2386ad1d3535f66be8512a80740ac5f85401863a37929ffd6b3140d4ff61ef91b328554fce3e18f82a62316fc9884c279876309c1bb8b42a62b010498a53e9a56a1f2a9f1c02d2367052c8d94edf9dbe23ca9f0c3290bfd06ee01281ba9497179452545959856388461b41bb87be23bc2ca8219037616229edcc3b2c1230b29ebcc6f190e18ac6444d7d8ab213f26bac36f18952e565ca8d750a8235f217fd4fd0f3e0bfa9e8c57716364b6a3fcc7df0ff14f2e83696871f0146c61338988a2d31f9c8b44ec3a3622a6a32ec65d1d8523c6aaa88f0a79325acb2353ab85fe594a986c2312619349e28d85e51a4d4e568c49395237121fe43f94d10d62161a7f5cfeb27564f1e1bf953aa7575b0c635539fa816388a3d3c1492afd0b3e2df82ce8a6b1e9c29a4e7ba38e474c845932f1cf640827b5c0431ed54e7699f8420a5d34ba463453978f564eaa88dcfb11dd93cae1ef8f2a9b4f0d0c4bb8da6a0a7414c9f591170e8e446a9cac4a51f8d23c647887caa7270424aa7539194864e2a9c6d0af1f1a1294859538b82122a929c4ca0708cd4dae3eb93b6856739cc15987caa6d3314462f83b719154d264e98758a5e32d5c9788c68a68331bc644854916994cfe2e485c10c791e963d2958c89131cec39e8a430912111a99dd63901293d9e01e8f669f273e4c5e990ee9ed700ec01f8f6aa65b4cb4a0953319a9a593ca09532fa0423f140ed91609b1b076c6c6449fad02127a996d64f1bd126d63e789b49da73b4c2624a5d8b962972993c3b718a94c965a383b716b54c6611881f3041e2a940e0530b8a26563427e856d08414bfe2f293d29a230f0c68852fd848e054ca628287005927d64fa8bc6a5f7461c9cc908aa5ef25ac26f52f186fe32aa974c62b18d54b9617083ad0f7640aa6c0d2b50cc130066448b4d0a82320258fcd811a7e0f0c6004b1b8ba250fa568cad1163e150458d52d9802e4b6296dc5130ac613f2969cbf122c14b0e19b82e32b192d9e5b38c3aa5734bb49524cb9869a2a4465c4e459c8a33dc0be8b64a56f144c19b8153138613f211fc139047d4ac617083aaa5570c7c9cc52a593a6011c04a89732d2a4ce2902c20503e52dd62f08b7494f30c7453c42c18a760b024dac37f1369271e18589c6801f11440074979804e25e24b4c61d24091b2e3658968a3471bc44e141f78b7207da28cc5d10a31132633284c88eeb1dd48d14d9b8fae366a94fc22324a9270619489c08a3f12ec28f4cbd804e176a330c2550cc10476112811c847f08fc65e5299806e59728e1c7d723854a3e32c96b4801f178400740af848202ba398c69b0e614a06b608ef2824f00fc09347918f9e1e4293ac73d272d258ea968962a4b7480c50349e58c0e2792661c1ef03d2273a65cc687004e25b43528622979b330c5e683bd1971491e91582670df53a562508e94a4834a4c8e85075a0ea44aa178c1c305e148fe85f910b0c922aa2008c6651666004290fc849120917362e684c49a67009c69952199a164122264c0c109914836289856f09f947b68038b909b0f361ca395007898a15ac24f4d5b9d2e461a676d00721150d165a68c5f191232045de8345185d21066768d631ac22fdc5c38d5b043a21028f1d33921fd47869bf87d31aa9476e1bf8bb88933125c24c85c9003a49f28e2cc67194e0dfc5aa4a29945230b28e0c5890ab2144a1f4c7cf07d12dce1b083670492290a4b9d52d12e5158627f856086db332c1b6837916e50bc601382f1075d46fea4487590a6210ec9ca51b3829e08628d7cc772982317262dcc5b1815468e17483aaa32734949eb923c9f4f4444225911c92cb009c4b24ea3977631f41e18c5c9a4730bc1e08c8a98b7348c8c94bf198b6468a5f3cbe717e2339c1dc8d1697e33a8c1df8cda97cf2fc47518be698b73e9c1e183b518b5468e5e595811771468661b8ca9078a2f128cac0b71da10bc614482f107593f4647685309a370ed468d4d338d4a3f425e9c4a717a52e0e6998b8316f5464e6898bef077a350264dcbc10786326a418c8311f4d46063e9801b0b453bb677687caa2fb41048449083206e018482e517b817e12628bcc6370bb545de3c48f5a9eff418474b9144838307047bf517384420fb28b8ca0708d53f4e3b88fd2a2d31dbc3e5515b82d205b40164f7f841e08440df8f7e9e1f3c3c9cc8f369f571eec7d54f3f8ac6125a79ccf3f08a23ce28accf3d22c2114c8a74aa98bd22aa433c4a89a2323a5c82a46f3a84e094a330c2931511156e3e586f30ab619828aac9cb1ba945463d987bd0dad453611b8132a27b290c81546f98416030c47741c98416072437c8368a21314946314c0d875e070c60683aa839307240e3877ca1ff0f7c477802d0432053c1b4488f9092223a87bc337069e0862599c1c51665439e08194b0a13b0cdc98682fa9ed32d546338373188d085e0eb8217253e) (q (ReplayFast.packedGroup 6 0x79c55645219a722df42a08d3e817b02f41c843ad84160da4153925126e502f64bf802701260244098812b025a0eb401680bd28a614822ddcfff20811486098812b12fe024c0488027075a00b405e821900220bf4290838f0b76063419b812d02560304abc937509b6028408c8a030aee143474a8b9123a2422c5388fc4940714345014aa3a9125a0a501c12d26ea04ac26d8e9518024b4a4bfc52110cf04b414b47f38b924b542d545218522024c0488027026204ac096852112f2051c016850d12ee00440618467097219641638585084114861488011071e3bcc29041c983924172290c093004e04ac0988391075a0e3c09682c70a42287c232968114ba17cca9586130c2e4c2c19383690df212e455284208a43024c0488027025604c41c883ad005a0bf41c780110892119c29085770a1a57bcabe8bf125a6459c8b1900120ba42a43a389e48e2735c46b68541171d148600882c70722119c20985fb2726024c048838f0a42143419b8351154916668e390d5236e018487c452182560e440138131075a00b41c7957d09c3522496941c1838233845ea83c319f91376049850f12f10eb60a391b3066d0ac63f9831f060e43f213ec6e1140507269cc827c838307046a083c517dd07061df84e0837743cc8c7918300c2433a008c1bb0aea06ec0e093550fca1edc3d987b50572281c2bc8093026204ac096846108c607241c882fd071e0cec036844906d601ec013829721fe16ec00880252afa0a2c8aa84dd24f211dc2e5856309fa0ac419685210e250ac60138599066d07060e481bb038201b41648095008a0a5c14282810aee15d415842dda0ca40f47bc905f20b20b744aa42b188c2118c1c7839105920a9c158806d012a011497592d9004e0dac03d83ad0b3315e420a87150bb610d474a85988e272e2c82e459997e241ba1d6c33705ca4b6a0e4c1bb03820e441c7846308c201b422482950522009c0e4812b0262024c15c857926aa281c3da87e521fe55f42ba812b02620e3c1c882fd06760eb4193832d0a0614845f8905c8a434fac5f8914321ca452c7cf81410076370a1d6c02721fe0eb432c8b332ca643da1d6c0a102320bf41d6907b27d612265f89140875b0eb45c595d71ef2416c8319059007a4e7a1d6d39917e209f68638aa31f3d07260138291052a06ec0e08391071e118c230806d0592274c97581c90d061a341558a43128a2a920e4c575039109be5f48bf283930a641c882fd071e11240e4857904fa0ad42d587b70a4234acb29920f031a09bc10192e484fb0b3c14c839105fa0e3c1068213022a4a549728da91baa0ca4137c27d20f62fc49f5826e84fb0eb45c595d720663de482d906320b2029c329827d10ce388a1d6d39917e209be8a58ffd218e398c89f41c9859e009caf787152b5e14049ff41bb83820e441c7846308c201b4224826f039206ec38c8027075a04b4095813101260ae414b85bb22aa16642629413091253322ccc02712fe27fa1d6c39108c2118c1c7806d0592274c04a92eb008a0a5c14282b1075a0aae1728712837707241c7846100da1124155812d025604c404982b9004e0a5c2dd81bb098a4cb4a0980c111de166401641bb871e009c14b85bb22aa0e441b581bb12ff051c01680c124f22e4437b4481807a12020ddc979052e009c17e81bb0b1200b40e5897e855707043f6846108c607241378391071e01b416489d3012a4bac0228297050a0aac76882b10759369e20a85da875b009c22484150bb610d474a91ed0ded0ac66ea93e1250107260e0826f07220e3c03682950522009c158812b0262024c1d6868f0d221a1452192810fda43fcabe81c904161be49ae848d088e21ae95a861883930e3c521959d06d2519c0e443ad8562009c1c8838f075a1956341868d27211356a44918689231e643c98f2a875b0ac415c8093026204ac0138291052a118c0e0826f07220e3c230806d0fda0b3c1d687c30caa43fc35b84d50df2369c4ab8588875b0b3c04980270392455423b85870cb2530cb298b33066e08641d4814712520d5c248886a83930d3c8d98351043200b455381c90f950ac614881c104de0e3c03682c905621a3c34292811ce6009c1c78a4300da4bac96c839108c2084c1b483290f490ac603692eb03820b24013829104de0e441c78449075a1a0c3468a4325020ac4739c2b51a571ad4ab842b185920ac455243ad85920a644e98291052a0bf42308d2b056a16ac29096531fca0eb483d4d2b859e1fb4164820d040e084c1588ed7252a07cc3dd8d2a84df0e441c7806d1ce239cc503834d2c86188413782b925d60a5c12295ef1fde1fb46b78ed113113fbe38989849adf594c3f68aa692ff03044bf4cc19a9a480a2ddc34f23663fbc10c41c1838201b41638095008a0e441c7846308c20aec3458a07098a375c8a882970b76264a37bcfc5230e422c52691d08b770b84b4f902a838301b41638095008a274c1c8838f08c607042d387e90406081415d8a070dee4b9414b865f0dad0eb69f5918d22fe4334731900a838301b41638095008a4bac96c89d307220bf41c7846308c211241b582bb140e07046b78dd722a20a5c660832922aa0da4a6c820b0dae0eb42dd87e312ff49e44bf4cc1866e0b846604d6f8576281c01382fd08921b3436986890d021a1c76892810bb610d46d485890396) (ReplayFast.packedGroup 6 0x132443584fd0566534c74b8f9304ae4642159cd631a5a0f0c5fb40bd802202740968391039206a42bc871b0e3a0ca437f82fd071e0b1c32082b902320dac3348291056637542ba9653059e530c90494d1017a122483d8ad927d502f632093d7017a2ffc6908bcd0fae1a743608925127a1d542908ad9166e283a159c71b058e0ae49b98575059d06a61c881c90e360ca417e838f002202741638641057204c4095812d26ca0dac3f6865f052e0acc6ea8b7124823dfc1d193d70b0622b497489f5078638845d68d9d03523652159c06b20524dcc15982190b922faa32fc39103921c6c194838f002202741638641025a04641b5829113b637545b88ad31ade5b2432f4ad38c8212846a449db8722072438d8011013a0b1c17e838f0c820ae41aa8a071ade557c2508ad925f507261c8838f00220274098812b13524d94010836b0392011c1938e15005a478c6ea806d0f6a4d54286809d058e19045b8865f95b23fe20e4c39103920cda1d1d1971d2e425a0e4c391071e5374008809d057204c4095812d058e26a49b283510392156414b865f051a170433194bf0f9616042c187ed0aca0e8a2acc4bd20ed07261b58011071e0e441a8834f013a04ac098821905ca537417e82c70c820ae409689a926ca072414b94130cbe0a34ad192790c8a198c9eb87cb0ab215e42b183a290d7466c74b909a8ab31fb48ea8fc7211a1dfc9b041c9a9ba027409689a926ca15642bc81cd282207222acd38b0cd20bf416381190fda144c9478559039a073c98c85830d2a4e4c2ee886b13b6382c5d749db9c16276a435c64127ae21ac8ae8fa91806418a435d3d710d62c3c5c48b83045e283a4edc64110d61f349ca92e91c422e8c653486ba7ae2c3cadd89da8f9b31f462e83b7189d1736435844487470d3c10c83a30399137663e83c317750eb622b908c85bb345c1dd8d52855351fcb008cf283930cdc28c8d7c817b3abc0e4401185520b1c05e801106d60e3c1c8833b06520eb41488ef305ba2ff40248dd72672025216ec291051e09d417e82bb058e009c22484670c6a18dc36a86cf1536176c96f8ad3051213646b892790e2614845c885770af23a0c58f850105b90eb605e801105520e44194838f058e009c1d68297008a025499c87b50f8658fc3e68f8289232fd48c343ad858e009c2fc86d10d02290c99c80950092119a154c0bd05520e3c1c88491052204ac098809106520bf4049801105720eb46ea84dd0a1604b422495a324f230046b844c9899245ba26ec027265a0304b2387c323c50eb6098812b06aa40a41d6821889230aa40968297017a17e4248802707220ca41c782a9012604ac096801105724d542e685770f6a541437c836889230aa4096829700220aa4096812b02620244049838f072202f401385f909ba0ca415c8ef30b9a2e3cb408a1f2a561244a32968509721be25c7c5f908ce104c38d8693241213822e6c5f90122578c53d937308ce172424884130d2513268ae8fa917a6418a154c0bd0022009c4e992d9059251341c7839106522e3c5f98291050a0aa415384c917fa01242fe8d2b203a5672264c38f1de60e4417e844906d6119c74a8625197217342648dac99733bcc22490071ad92fce01389d325b20b241c88329171e0e3c14b85f917e6119c0248095203a043403593b297e7287c977952b0e0a51925c7c38f008a39c4147901d171d2c3e68f8d3d076e35fa05ec0bd07212a8e18f9596944b333c82e45d58baa422a4b7d2eb12fe29022eaca2522c102f600880bd1de60e3a20ac0451ce22b0205ec0bd25b20e3c5f9841508ca1b4431b86cf12de0a3c2ea8e71004e4a9428f8f8292df2fcc20a86d50da211941c7833b05fa02f4013801108920dac67e8a7b12de2a8c90785790436080c1028207257a2c3c1938503052e4b942ba82751d2a13246b887130a422c7c16ec2dd2732450258fcb1f179a1f6ca238dc6961f0e3cace92d925b52a8e05e8bf3082a1b4467e8a7b0c6e18d4232838f25b2175422492eb15464fe474a829695470e3c17e8027254a0a5c39b8a430cca2b4c5c88d708bab3f7c5498351066d10565f9838f017a274c0138011197233f42ea80451ce223bcace828f0f9a39c48a88dd7004e105435286231a65276e69d8d1d076e35ea3e6c04513a6330ca6545d5871e375c95c89d3004e0dac2338049012a23bc035902b052e1f3432f86d70fd22a8c6eb8049012a01ac4e9802711de40ac14b865f0dae1fa414685c125721f3403d901526ea17523e6c297066e0b844c945d5804e0a5c19b827505ca0b8435294130dae13643e685d5161e34ec70c8d368bab17544ed4cfd85762fca65ccbf3017a004436986cd071e009c340868714864ae465c833697e70e3c17e80bd25b2274c008844906d60b2467e862508ca5a0452e8d391a8201141478bf3258648340774d41859251344e98d41093649e46d6cd7115a21c4c5ca8dad0a4135c693c92fa9adb2e4497d4d4193a6401a69cccfd14ba5a0423280bd05920e3c96c829117e64c2a67ec011017a0b241c792d913a6009c67e8049012a23bc086806b2b3a34e420a8d2a9a7f0edc6284d39852217ec4a282b49a57251415a828514863dc267ec01108cd2fce96c89d3004e011c976832711de2e3e08693b296fb2a9c21049e5a0ba27948544a03807657824bfc04703da))) (q (ReplayFast.packedGroup 6 0xaec16385770aea158c1b08feb1f761244520850d08324dbc2918841068a18d431b80270d7235a427a85db151219144da449186c20b147f59127058e02dc3f48579058a0d847f58499241e15dc2ba85630d9e59bc27f82050a5e0d142fb8d171a76124414784bf0c6a0b1416385d31ca22de44184499816e15dc3f4920f04121b3c1b08fbb058a3fac2b18575040e08142bc82c71f72144c24c90c5181636dc4b0929109fa20dcb104499816e1fa42ba82c506c23fac29186cf241e08242bb8fbb0ac615e41a288410c6a1262291cf8b224d126616281c10d72210431b84690a4e2fa21b0c0b70fd2158c2ba920f040e15e436782bb058e0d8430b8a0724fa137ca6d84990a46143423484cb24f231ba291c0b70fd2158c907820505760d848fc85230316185c93e801f09fa15d43678207140e137c24c8579058e536c2bb82c514c257c4b418d41033e39bc5b681a1094e3bf2530cd39224d0d8605b87e90ac615d42bb920f040a15e416282c715a635a41b082e1184e14342878d492be22fc46018d411e7a0684041914520c229848b64d49858e106469ecc01224d309e56980b70ac60b142ba85770af20b1c61395f11a7a55846a0cd3b180534f66b495f11a2e34ec56dc19f03423bfa56acac7159e2b540a18ada9a772cbc06890689a7312446004c27984e2b4a68bcaff1592150457b4c27816e1fa4907820506c20b842bb8579058a2fc48824ad3858a02dc4a382fd0fd2158c2ba920f041208141638ad30a1a10648938f8b184e31bc31b8a88984f449c27a8c0095a70b144a3912715a617d419c4ad385fa341416280b7128e1fa42b18575241e082410386cf004e3ee47c58a890c7e185454a92f72bd2302c6374a89804e1ae431a85db0c8a2a2460590c51a2e2b4c9484a2f8512176a4b4cc2f18a22ef4645883b190914761988da306710dc61b88c26883310640f890c48833302c28e90c4816f0b1c15d82c5016e106401396211b7a25a42fb92152cde107431f86a7002a184c7059127128e57c41b3968304264bdc24d49699c16449c4a381351fd657c4b3a84cb2482185431f84450bea536c0f883388833106428684a1016e0b147059127026a3fac9c282fd1ab5230e3248a72883325a42fb80b70c7e184c353966f058a10644618947026a3fac19d89732abe0bf40708ee12036092c8d28a2f216d01c603893a692d302dc16282bb1b7a230c4a381352cea132c30a84450c7e007c2fa958c918702dc7059126816f02dc4b488c29a0b142c19c49698a1a142c16283391fd5230e89380b708be112415d94890a2a062c797911d214242c492988c31022262c478c50d1fed1cd63c48dca89233cbc88e91251fee021c7cc40b788920b1415d80b7128e3facb3a82fd2912124208bd427049d02de39a84690c6a18dc36786d5058a0aec16391272d5e431406294892d5e10ccb3a843b1816147c05c9291202202dc7dc88f1022e15bc4b48e1c981741d4888473589420aec22482c50e6a251c7f5967505fa276ea4492fa8e6b160431a863708921b3c36a8c0b098a1cd414b49b593b626d45548a7320912a265448aa924311cd615d802728264b7ca518ef115221cd454d903b29123412605c4a1058a0a3c07684bb16f22fc45c2d1012b06411a5bcc02707ba3bc43dd8d3315220eaa59fcc0b0b8a151c0d445c58b8a2cfc5c283b516f12fa691f910083532fa40d44abf803e2afa69bc4a7224134b6797819d1fed34ae5798c5d18e21abc63c4d218cc61df263acc7d26c631d268fc2372be910feb12843e9a3b10a45334d19aa12440268bc5db1fae1972397c72f253d3416a918cfda0a24e6488a4cf3952a176a66dc5f725dd333e5218366887f35a421f8ed50c3a0d9a65cc6b51971330e78b845520f932e608a82b498072b2457f837f15e12ffe9dd85da97ef099c72745278d9e1b540138fb90a26176c2938bf58cc62a4a5f9d5a91ab92fae368927897a70fcc10192c6979b1f2c30c873e957f00740e68abe975f290c1b14badaa7247e25d1c5e30bd244e25c7d3ff08dd2e1e8d982fa970707342c9470f940e11a2384c70f0b5a1c225c0d25b26052cde72a81608917122c58fc1711f492c3e18f910495a7009c9fc86a90866137c0c38469021e105c016437195a62d641b88b4495a70df46ba49f5987630dc2a38b4293b744ec82a8323061e3fec93090e0936b3c3479a830f06463c9c6ff8ef490ff21fc616426da4422014296852f0c3e4e6a0c5d67504d6281c136818b2c4522b634e95b69137185431e487f96960dbc620486b9092499a3aacb831701197e26c84db0f8650da264c35529de4dcc3e585c926221dc43c993d4891325ac26c43a39b1a226c1e342b39eea076c7ea426f8aaa144a0e9d5bf07da041c6cc41c999b60edc68241a984de34641de8d54802300441ef838e817b44fc80490cb1f5a43bc05381d28043160c55a40118392142c1c881c90e361c7438a8329071e004404e82c70c820ae40969365004201ec0d48579017a0a5c2ba83a31baa1224a09887f24f2190456c82b2891337540e58289093a176c521887f28ca188c10596708567358c6b08b871a5a356415989b487470274163864120e604b414b83910e361c7438a832905fa0e3c15c812b023226a49b280211c26281c9b9802f1de64bdc2e4932d1d2a0a349eb83930396) (q (ReplayFast.packedGroup 6 0x474c8b0908b08fe461a42fc38f1ba6188430c885f06d13abe34e8d2e9b3f402ca848fdc90bf56ac42f4d9b8d3a242a1a1c3432139267e6cd87d30fba367a35bc6b70f95043e087899e9ce71c541c84d13a9221c225f7cce117de0ee46894dc197223702737d08b2a12461a72ac0bd1bad01d62bb80749bff289470782b080eb1a4405e86691bae01d416182b70b0a1904530ca611bfd01d601380751ca3237432a838e80eb02f46eb8641052a374c013829106d60b241a980751d7e55ca03ac0270f2e1e7430c8ecf1532261403a84f486a732e4a26880504ce0d4c21484f5130939163a3870890bf217c1c74e35a43e493a711d1b3154106ee0dd8bc49b8332146978c8683772bec6528c1f26d6329a030d5d700c24e640dd46b38c3a18643598dc09c3b0f6c15b8ec298371a7434d8c1a9c3319844c24e139afe14c2158c2b11e75226e2f9889a83db32e469541e783da079c10c4dff9bfe31ba35bc6610d6d37fe5798c79177631ec9b58c169baf11c496e84689bab184c5524dcb9a5245f4a8482b29b8741eca8491408cab0f7c32a48ed818623b26d6d5631d46575a6d1c25505264e2c55282af059136768dc845b1ea136563a395e087ef0fdc1fe91849b03181c0564d41952a4b4269cd1412a12417269ac8ef06d114a629483f48d471a8c2f785e5233934a682e93eb2281346e3de8ede99cf360493e4a69a5a229a4320485f90be0b22561cd3119720b2252bd5490a49276e68d8d3485bb290c52b41c983920b741e083b31a51139e27395be83930724673497f99524c9c63342e785ce2b0a3d2cc39186e2bac607869d27bd1bee1ec96568a33034409044e7a68a1b0a05ec0bd09934a9c0084061a12640e48438061208502f620584e70a3202f46bd83df052a00444e983f1056e132428782ff013a17e425086910d0a39d49408d952912350228cd2d9017a35ec1ef851912fe05ca28cc0bd00220adc96c809d0a3229ec2f98a5d2d024a0498545198a26274c94780bd00220adc96c809d1af601ec14a836b08ce281c37d851922aa3acc72288df25cd14661f883df05220a541a88519249e2a9c559884909fa162434692808df7119c289802709421a3c342856b2a2e24147598d948a2b47f44c840bd817a139e22484d4875b0eb483644d5a66e004205ec0bd08170b0c00842b3a19a43c426a917e817b0e3417e8027002202744e983db07e202f402392eb00da119c2f98a1f2b2a2a5456b89db09421e5cb4240bd80220fbc96c809d071a0bf414882950566128420583290bf21c6cb2994c30c8a41ec2809509219a450487880bd09ab01848c242b380f60acc835440b804e0a4414a83370a261464a6292b7213a270c2c48985258e082c6a542b380220adca4283f107c60f6c4e992d9013a0e3417e802705220a54348868f0d0a0acc19487151312102c21c87391a96119ca2a820b09ce2a52205c4d5273212e4280917c85670bf401383370a261e9437d94c50a2a10e439c83930eb200bc69c8d9d2732102c45788b90fe222741e382b324a63f6c1d18f7c9b3b3ebc80583a383b60e8a6cccc39186e2bac60786e31765365646f92fa9b1b00f47c04d7f8f761f0c3e28eec9afb51344028cb89af70e140084aa38c32176a512caa31449350676391452b064182551caa321220c847ee4d39a282417451293ea9a2f1de49584aab83de07a45554d0d9a8219e2665cc2917660ed46154b838ada35325b6c0590c0e2db25bdcbb901a22bc218dcea3235d0c162e6801d003e2e0a181c30306360c147f44303a00a0c0c8764a2f951a28bc5bd4bffa70e318a5f4d3170cf52dee5468bfe904f19ec92289a28dcb052454f40b7816e1a1c340868916f61b943f480270d9a0b144a38feb1a2e290c1b18f2b05ca158c3be45e18e9217844134baf84a23f3a5bdcbe92bb22fa469c8295016d0dbe1728bae86db332c1b68b7b06de34326bacc67078232a26b8c8650912044c222401b8fa6006c92a4d21874a34826b1c083169135868a09157094645926a8cd510a39356632483449aa73a54af8484195da2c0457f8ac915f61f3c1148840962b07c49c14841834a2102570caf115f65b145804adf95be2c545704d4995e22b741e18b009083059c57546e59a7e210416286e5026a02dc36895629a8348bc2064d239a46317a69fcbe908e134e635c9129209a179469c82d3049d34ee62f8c8b289e34fa37cc2130df134e642887f50c62181c8504d17928e299c7f54c278c463bc25f4c6d1016d2b1e1168223158d26d688893992099210605b86d108e22dc46b482c5128e1b9605b86d108e22102293d2d71c6a0eaa05bc6e5016e26d415d8a07058a149c56c813496f30aec5034b6da59a18c2569cdb72a652a2617d94c52d5926d637280b708e20b1409a9563058a1b944a380b7136a11c42bc81351fd6299c8a388378aee2fc2372c9b50aea15e405b8471058a0aec41b82c70dca4d0463d8c5d15e6305c5dd80d10fb6220c45488211e1526d605b82c5136a149c09a8a619c16558a4b9c0e901be25ca4dac0b70a4e21067058837a2663cc488a905108b65422372c6e5222e117479646e588ae11647994527816e11c2291ca9d01dd126601388f325c512469928b48883331ec5a5854118e50d860689080868b17ac3728252816f02dc3f4920f041208142bc86cf058a) (ReplayFast.packedGroup 6 0x12c6a4485d50f4906ee15b81ec83070e340a5c57700ea13fc0f687e7056e0e143cb83db1a820a4414a8599066e1a0c1f1802700ea17ec20386690d62060c0a58e13291206ec2cf84b11a2237022cfd4fb158d12c62cf8d7111f2231c25880d113c222b45e346b185fa1a0c3bf8393258e3a6c73d8f171dae0f2444a8899113a47dc42a89351dfa4afc86c8e4521ad060e1c283db0cd22a8417d87c30d62522434a81828d632adc2964183837634bc0c18b57043a2f1a2ccc50d00e9141e6ff8bed11be48841c644f9887214b20f6c1070af201d425e81ec896b18ac7ab41ed83da0e4213ec20d277507b603a85fb020e09f492c841d0aee1a4c1678013297e0a4414a86692bda07b41c78ef31586110a1a4cf5d00be3baa0f6d5ed002611141c78d1705922fc48ac81ec84fb09f41c842b18562408213ec075082609f2158d1c7027612d213ec2b1066e01d420b827d0bf6553c14895ed0691133680091611e7a067435844b5a1163f146e691ce856301d420b85fb04fa553c24982910a0e05ac1c78d7b2d0a0b245c78ac084fb15dc083c075020e09f414883910bf605bc2c18585066e10743498b1b002e195ca2782fb0fda289a13ec075020e09f451282b1052217ec1b584bd09fe1334a5f841d002612d4249956f0b12553c16786571092135c418844322b112d603a84ff144a0a543bf8b631cf50d4e24984bd2ade162458d865706a50ac603a82b104fa0cdc14887ed092612f4ab785891636195c513835389f2270a158c075020e17ec348841d002a0a4401382b11b520d4c16442b1820e09f414882c905323b3a13ec0750bf6041c92c8685052a0a440278507096a1a442cc80271c660ac413e459980ea17ec08392590d0a1a4425a8507009e0a4414a802705fa0c9c13ec6410fda45f42cc90e91f46459c77a827c8b3316645b882b31afe09647e846b1944a39ca26cc4350d6213621a4c2c9071e0b8c56041bd837a030a108ca2705e9072632b83dd2412289c60641078d6601d425e82cf25a255bc32b8b1b0bf6553c286849305220a541b58f270422266ca27856f144a219461d81071dea07244ad8ceb19c22c0c6698ce519c608b43b0834884231fb42c482112c9e3acc4188ef518753c9e35980752ade14343f68337071e289e1ef8351154d08462c48a270ac20d441084a27ad4e289a359c6b3059139ce82e8f3d22ce39cc85446b3872201d4286879d07c21e5c6a080270d653c5e77a8fa31ade322277ed1bd11ea420a359c29500220e3c23782ab0d66261204cc06b01313bd68b091630e8e459a089d203140e044a778c4ff1dc314b429787b528313b5e76b8edf807200fc7c04ed79fba00ec7b74e738bde2382159ce7305652d9661d8cf70a822d9276ac10f09bd3b1e8a08ec3942e41726adcd5b21152e265c48b978a8615145cb424da99209326e6c5e51b9926060138db713013abe18f89c4957f2afc93e4e738b8a15240d44e55a016408c22d8efe999b3ff40ce8f368917122c0ce8d9e85df0bbc4ed40db9876340c3ec85a511f6470c49e80db199925d64ba899a966f2cdc0454e1d93ea0adc3d241a5845206924f0cbb101a230622cec9e10b390c2e1858321062243aa185cff10616400a308cd9912d1060e2cf88fb0d2a0dac1c28611030535c66b88afe9b5b1f5c3624d03987632dc5ed8d0319f24dac5834d718fb22b240d28aec8ea71f643a941bb837632126b7cbc901a22bfa688cc870d3a3062674d06127d6451254cc6b51e5529a69c5879d1afd29866548c6d195e023c5ad4a279386162206fc0df01d200b226dc3b3176d044e26d84d90226186a4edc2591a69266e106820703e5217ead092570a2521063d383688f1f212412c849c8a772ecc0688aea817b4b04a1d4075817a29a403a831baac60c6c22b845d1e890c6e8c484591ead0ace3c789db0a76344203ac07506360acc95380bd08e21a8e2bc8ea28cbf0f6c1ee88308a770e4c1de878e86370acc18d92a70721122e78a93eb1e890c6e17e8d28860b30cc5a1853b0f490b4e402951726050ace169830505fa395432082b3094201d405e848b06520cb432f831b296a3a5ca5a91891e8a43c4805884101063d3a32fc2c3071d122e72a86411d850c6e72a866906360adc7058c1718f23abc63b431b871e0b4e1598295060a160c17e8e550c821a1434784a100ea02f40138291070a290c3f682d306521c544c4885f2abe36b2169c02705661a143478a43060a0e1414a858305fa395432084a100ea02f418d8ebf2ba652d416986a304a63a5c427885b09160ae4ad58a072805122e19d82c90cbe009caf782652c4a122c4cd431b85660c141c285831caa01d41b5831a860b395432083050719197e8c490af19923d12182c3df05661a3c72a807505223b54988943b1cea4b0473983ef07e20adc70e856b0972160c8aa830509b64c7432f42b39caa01d405e802705220a5433482cf16364b4476382fd144e0fbc16182b7070a2984194832d2b5e3b8428082b294c329840b78342944f2a641c742b3a2fa372c12595d329da215c15988b7144e367254cc0750fda0b3c9688b1b1caa02f4013836b07be3b5c2fc96531ade56bcaa786570e7a35c454c8b7119d23fe276bc075059e4b4476ace551d8702f47614ecf9c165ada763c075059e4b4458d8e55017a50ec761ce0b2ac6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbf414a829108920f8423384350872126c2c488490dde57c417f46efa5ce2cfc6e143e185fa11240b78b1d0ade352cb458467140e333c4a3947705ff2e4467e427d84221b4405e83390a1a2ada108c1bb0a1602f414881bb0e365a142fc869329860b3c38a82c90a4e480c58192d908ee0cbc0d587f304fa0bea0a5c68f0d0a0f8417291b0817b052c05e881f056e1a2c34886690376568410840bd82961a2c3488291089206ec7f595a108260bfc2c180bd208e440486d93ea85ff06ec20993131605062e15a8ddd1581052e0a582ff031508468ef821085ff1b4c34486cd28763db437782091d72169ca44418b85fe052e0c586d113f6052a540c43525ed27ee2868b02817702ec97b499f88d6281c05b499d8bca56143194981a4fe2a42418c7110f261e6470c40bd817a20c24a6cd871c1e40ea226c44d12991be610786f88cb71e2432d497da896361a4bad4db130125a6013897489f31ce427c49338b36267a476c3db22d122fe072930c913b46fc70542cd87fa0b3213bc7a904ed1e962fa8d848ed7087c9bc47058f863eaa2b0c7730ac11be61018a808cb7179c4fd45b98b722672308c221117d1666013897c8a0f491c6b444c3a02a2dc218ac6970d32212a173d297260906ee06d858303764a9c26184bd097212842248669004e1a14347829100ea0b9c17e833902e22c0c281816b0c764bbc30984f90c2a108423492fb13a655148df42e78ed6361c70e41bb81b612e416484bd00ea1a3c34286910986009c2ba85830ad61fb40dd833906620b9c18a8b0314ba14720ddc4491fd61dac0dd44b19b0e38cc81d44218df2333a1f0c2e514860d9c4a28704862b0f8417283151486299c4a28ed8839307242d242e98416084c47642e7804e0b24148814902e2043434782e905ce55e44c48269163d0b9e17482e686a7104c03a4343802a390218ac2af17ed0c166608cb8839308a456340db852a07242cc80db031607b411983850686161458d421b8b961cdca9c41c98392062c0b780da83930ce40c5c0db0af2036c0c581c900ea17ec349865b0cae513caa781ed0466124c2cc8b1b052a0fc40f98ea909fe141a108c9f50f4907260c59685161e036c0c58b1b039240ec70781bf059e009c148944f27763c1421085fb160507260c596850295070e34e96e08317161406d41838f6a35fa083c3151139036e1a98291020e0adc0e184b10bf6036c58d86932a9e060c2cc83f1039208447598610830712c406d968506a614340a5cd87161d036e25885fb06a60a4408382b707b6070c33480270fce1a0c0a583f30436080c10292c70316036c02781831c6640ec1828d0289630d4c1488107056e070c03a84b116362b0c49989691c1e40ec6cc4b0f85da30ea561c4b100ea0d4c1488107056e070c49989691b3255d481d493390921622258c07506a6041c15b83db038619a43f386830d1a0fcc10289330317009c56184b10307062c0c14ac38c763ed425849338cd2070c08383db056e0d4c03a87e70d1a0fcc10d82050522080c9638b0301b7189431d92ef2a56184c372836720760dc461d80db1a9624ca1a9c1c31586052c083838500ea166419b829106a52b0e19c850d15865a1455b4b0388ce11c403692ea95870ce4286810707e608141488bd30d1a0ce415b8ac30f7635441b392ef25da45c2561c1070fce0f6c6a08ab7867205c499d847094cb42449f5918c85db5644176959283ef2d04611837f1829041e0e1810703ee361c19c89c39fd616564fa8594913b5b3c587904c83ef14340fb4315ad9e0c5418c905c85db1d2c3a691d683ef0b240fb81c3020e270c58d968505da383c44e49c383ee1a343b5d3210a4f299423841f78386041c0138331029207dc17285270bf6013c4e182c88a4f0b2422481c303ee1dac083833105c20bf42939127167e289e82393eb2201149e0e181f7020e0cc41728149004e05c4293476b8ed60b224e1c945021a149c16787ed0d260a4472785aa8ed7300c0e191c525e25574083833103ee0b8417281490cd2009c0b885272d0a5b843d58bf126e23a847848d548a4f1a344c2894504ce0a4456041f7859214344a381c3020e11240fb8b1b0a3a0bb676d858883ef05c408383310292009c3b58291052a0bb43ba81f70a4e26141348ac085db1dfc19882fd0a3a531452e86f505da368c82989c32099280e68c904690bf3c141d743039f0e4622176d051226e44544e2912e83874a9c0e1885f1fd615dcb428a2703da280c4e992d92b320a4416482ed24560c0cab793d085db0a6458d82f91db65a2c56181c128ee17ec024954f05da2b02501c85f1fd615dcb428a2703da11241488ab70aee289c42f82c905320a440e18feb03da280c2fd84930d26553c5618831277608340e382b5082e0bb2561d0471fe642fc8868e632205070e42f8feb0aee5a1451381ed08920a440e18ab79d660c0c61d956f20a6449a0e1c2910385217e51381ed06710c0e90488311d4230ec1818b9283872c6c17b82f50386217c9dd956e944f14342bb9685004e289c4e992d9008e58e401649c3a7d6270c88b4a278a1a15dc501d68508e1270e7cb8a03213d1ace81d82590d65227681d86b390623a8461d41bb9fee44b48268ab12221060e29a8d1b156e3bb20a5c18302961a0c2cc80750bf619a40dd84b10d634a047798dfd22a9) (ReplayFast.packedGroup 6 0x5abc893426f8f6a25c2107c1c700422ff416385f32d0a287ca9580750c2639ac55241c78042071c2f9836b058e2974b409685143e54ac161861310e1071e01081c7058657c20e3c02117fa04ac0969279038e17d41638a5d2cfa4bdc9058296838f0ae45fe812d24f20dac098812b058e29ec52e81c7041e0b0c4a3420facea4ff41378e5a838f0b445fe812d004249e416396811d3659f4098812b028e24a40608296804300842508bfd026204ac09682c7041e108426280270c825a0494b8a1f0892024c048861300ea0b0c0e38947091a361c4da448d8be654ac5528a5d26260cbc8d982fb0f0200b2210c7c70ad637a425c8866870f192413f420f804204c409683db041e1ee4008935503e60e1a010c02107b61ee400893550b060e1e75c83dd07be0f6c2c08947167e3992010c2c30041063e0c78e9719da41448258f77205e413c50588cc831f445486e909f221e444c7d38a34804300843e3818f004e04c409682b914f600440958147008e2ff41638a670c825a040488575005a071ca09848d052e17cc34886cb143e290c3f693e8838f568c2f982910841063e1c381310256051c0c780270022008402382c70c822974048802d038e143c28e4387804e04b402387c717fa04ac1c382970be61a1456b897b003a2eac29988d505d10e1e1488ed3098a03046a74021826204ac01083db07be0e1c5af8e6a8f8f04ac16384df1dee337c3e38a4e95233dac7b34a4f8256137c049813101221f245fe82c72cfa40d251bca3714e9090ead68242849b17bc1264a399d22377c70d95a51c7d21c616394fd154a0f7c4388b5e945f350c65d8d152a22351a510cd0f2a3504868f48120941f00d4a784311862248724fdc06d2859276e0198b3682ab08340aa49cd98ee2d2c63d8c41034b1f640d2499f843e03440ee499d97fe30fa20bcc691c4232920f3cbf917f5014620b8050809f013c4c4416d8d3a4a6a0b4c16902da079a4cac78929151cce1638b950a421c4c34d8a0f0e66089c2e2465b8cb646324c4c5f7083925f681191d7064642324a2c2311289259627f8530928b075c0f9493f8bf601d233ec4551f6d16de5488d210f9516be2db85af0cf92276303826283cf25940f3485f8bd64d7ca8d4841abca41b2414cc0924351fee122807700591fce013885e8f7f0c749f5470fa4121c3a3c5c31b2932132a3c0d5052af11dde14b828712f91dd65d487768abb15748bd45ed8bda1fea2afd06522923d0452790ac82a3054405f855f14411c3e3ba85da8df731e43398c7c8ddf330c22e84511e25114e02f86ef08a63d947818f5f1e31017e228845d1e96017c77346efa36a46b480b893f20fd1ac66388c79177631d463746ad82161ab232fcf3908ba114c8a94133921a04ca32ec6bb0f0118766528c850ce632a20aac21302aa043a2cfc59f29f62d522adc2bb22a913de53d870e82e305c421c44998c3a111a21cc2c507210bfe36a865c85df089437d4171817a009c17f832702e20b1415d828f00222c0c23486350c6e1b543678b79071e455417784bb09ed0bbe9f9836904260624b248a3882e30bfc0b8816f064e02f40138297058a0aec58180110c6a18dc36a86cf08d20e3c24c8b7908724b7ca09873705dd10e617e80bd24f2131416282bb071e0a5c4e6836b0892009c21c85a7040628bc5f88c0119d110e65c8858919d2593c62d42ff85760b1428982fd017a1124013801108e211a431a86370daa1b3c5bc838f09320f7ca6e8fb90bb6197c19b8351069e156c54984390f7e10ec55582fe8cbf0b141c783df066e0a5c1a88bf48c1722f441444f7818a0f7c01380b909c2465419b85db06a21972270c16f2705122e01284f71fa111de779899488730f7c3e58fdf030a210221ac0f70b390f865538aa286a73a0c59a42ff9a5239bc24585c485cf1f3c3c542b1a442547a13ecd75186d09661d48259173109a63a3899c84cf0e3c05b4211ad76317a0ddc3df0cbe2d7c732418b85da041c61d416b947211a205ec0bd02d61a2c1a9416b817a05ac16280750a1605ac16280da82d702f40b5818b0da200442858470831705ac05e860b02d602f403a851100220b2428284170bf20a44b42954f29864eac1948b8f031505ae05e81ed0da61a1c34486810d9a1b440b58027057600441c7847108de1ac45218f2b082e281c0dd85a7040608142b192e52b3a1df20ddd4f5071e06eca6e8ed10efa15bc27041bb871e009c193816f13b613820b5c3910179052e1589160817b02f417e82910892009c10884a10d161a3c20981bb0e2a26240b5832f04ce0adc0a589471369099e05e82110d1606ec013871513120b2440f84130892140427c94891cdd05ae38a841305fa009c0b8816b04fa251456092ed04ce09a4911427d89420b2440f85271606274c04a861300d2009c44e8d5a8423084416281bb0a16084416280bd03761c6cb2986572d0a17e4aa794c3059e1c5440f82b7052a0a4413e82e7065e149c96c85010b12468c26b941108ed0b9e38d9685160509f61ed816f13362c745598e8b04660cbc8d987b505f60d9c173927c842309f42858027042202f413e871512da1b4434082bb0d0e0bf414a8449133e274c17f85a7040a119c2b18d4b140e5a2c667894728ee300467e42ff84220aec368899f13a6009c05e827d0e2a25b434086890d0e)) (q (ReplayFast.packedGroup 6 0x494410c88ef01820a1c0c683590522578c50384df0586040c16387ed0b0a2a1414581f71d2a0acc88241f783ee4414b418be713562d9a145c131025a0ae4a428245012604aca43809126e6494410c88ef01820a449ba41f789862e2c88341c5973a4b1a0bad12b1a6e3e62081c2c301260244095813105ce009c7f582c725e2251c168836b02062d240ba8b510e7a48ac0c68963059608644ab81ad12ee2d4c5978769076a4d64a24839e82eb0ae40818b590e4e163c16392f10fae2d240498091025604c414582e704aa009c7f5894706d60b940fb93730b7e187c5408963169e0dbc99a858525162cbc45093588207024c048812b02620a2c17383d504aa009c7f582c725e2251c168836b02ea31ac3eb82b905ca07dc9b98a070b7e172430f8a8118c2040c7798c630a821c9c0be90e70eb61d8435b8c6d0b0a1f945dc92bb238905d60498091025604c41738027058e4bc44a3836b06fe089c0ba81ad038a25dc6508bc90ed20ed49ac88a1111a0e7c165922b193205f41b14175844e0dfc095813105a208640ba8363858e4bc43ef8093012204ac098828b05ce09540138feb128e0dac15c82e503ee4dcc2df8a8119224cd443a928b1e4622840d983eb17920edc2c28cae85cf0b9c62c8c4d06fe2d1a173c0271fd6251c1688b9d043255f4477428b928e3fac049836b0b9e0244013802d2afa0a2c1738caf18b20ae463582c725e21f445ac8227076e0fac450888d115223fc1b589471ad232642c781f70d3a52043908363059628dc92e8bc9194215a42d191c485cf024c1b589471fd6173c0488027005a0a2c6b482c725e204b409587d708822d246318c6d0b1e1c9c15c957d03ee31341ec869d0ec25204485892312922394a2f8525084a1b043a482e6884b107c34e83d90b1e1ec443989e313be251c19d86710cd619ccaf88ef718c2439c6e38425132209d442e8bab109a13946324441858e4bc43eb809306d6251c7f585cf0122009c016828b1ad20dfc5a8858f0e4e0dbe5ad8feb058e4bc44a382b92afa07dc2488b470d3a5204450894926b24d4459791c50afa2cacaf8428b804e3fac4a3836b051617442e1836e85173fac4a3865510ce024c1b589471fd6173c048802d021204b401080c10b0e0a44145844108c213d43118da689eb225c52142e585ca086a229c2b9140e00843d64441898a354a1f0c79f2a090ece2a48f6085672fbc1598be507662f52159c3b5077e335a133c0c50905017e3f4920f0412081495382c7004e017c34386890d02384c0c1853509fe0acc27a896d07c2188404e877d2056099a159c4fb0aae0f8202fc5630aee1fa49078207040615e495386870d020aec15986cd05220a5454683a9075e1eec20c8905058e027436880270636496420e850b0026005400b849d2c921104613865f00be114c13595ef19622b7c0418feb1e650ace3f48577241e08242bc92a70566106434386d1058e027418d841d002617348ac4b0fa9ba0e3a584c00900fa485a56bc31d22c12b1e163807495870464486805316c12ad6306819b15692b061a691f9057a0e3a55bc5ef006a0c641294ab5a4960002555c0330646522a553cd7b25a918f630a845f0c792a8e01084632bf1226e368889a908b11644224a8b80d6394a538c0bd2bb929be2f28e6108aa29ba436c5e514de21b252cc6cf1da9293e9548007253128d63458074943b067422c8a1c943f37e496583889437290403380130df207ac5454a0b814e47bc40a891b294e03641de966093b7192432390d2934f269c1e283c31855269e5d983c1177125e69a792b2846308c4049809112f125ee15d828c91ab33e446a8cfa92e34ccc2a392f2928301644ed4929851e286a46ace89160923363cd8795153633ca3a8c7db0ea121c616386a70f8f027405b47b78fc61b5a3c0c08315e9045e2f581168eef17dc51141c78d36071a1aec35d1c451cce2e185bf1cad12361fe8a58838307042464171858e05c22d0c5450b411b2e23a934c8a5311cc9ba4495844e1504393837f128112362199213134e137a19ac37f0a51083e11280830a921f6c1bf961526a5071e07c822506fe57246c888a91042234c9848122838310cc3db87c31611063e0c787dd29e5063e65287d7194d05ae0b58470804300842318cde8043083c0e38bfd025a008420590c48043071c1618011224e0b1c52e812b2cfa1b2c97b952b091a0b0c32080932d020084096818f0fda2e4488d8ad7092a1df4af49578831f0b1c365863b0c262974095967d25ee1234098812d057229ec16180110c82024404984492d02071c0108bfd0c4a4d542bc87b91e7e070428093130a5a0bf419a802d2366063a19ac2c302320284abc83350e650706096812b02620084163864114ba5a04b3e809301220b0c008848d0d9618ec2bc93550f72184c97b8f3f0892083c0e38bfd0c4a0464816802d014255e40e08776866b0cd482641c188920702365c2c3002204c416386410122024cb3e81c700422ff409585f508424d543dc903500420b1cb4082c30022071c8938625025a2ff41078641089204c42fa86cb0256123421093550f6e591c79f87b90af2297408c80a1004a55e40e08777a5b61ccc8268ab505fa0cd69cc8a711f2d07067798ee11512140c19a87770382289a365c7b526aa5aba246c2c30022071c01085770843) (q (ReplayFast.packedGroup 6 0x4e92159c691056501be037875686df101c548435d8d0e24fa166c4270599074e92f81d2861f17a4686430da4121e3a038c61500e10bfe28a8e0285d307f49a340bb893a02ec24b42e7843a087c1108ace85af1bbc84642d3934e31b461e83bf17950b465b8814a856731bc05e82c32be215dca944293858a357c1618669056e32fc34e92a71abe2c5cb708d5c8517049441189b084b300d401f8efe8493408456b908a846b11747a84231846242342f1906c846317942f89188842b116c2f18a4e828f53fc46281468413129c8c941f98d1641da0fbc2ff2d0106f602d8035141e093c5b08cc714de089442787d719de527a0ddcee90cfa3f1a0d1c5f3297618e46ea82ce83072b9c6dd806700d2392a0bac2550526536c03780731c95057e3938be28263122c3dd87c30cce060a095d1db1791021628787c10f72021407282950f420f741ed8bf11cf902166df812b04121ee490780851d7259bc7d89488810b1ee43e082950a1e1e841ed80c5010a53d419881f1037504ae3dc87c9052a1b5a081c3db07be251c73540c3812202f2060c7d10fbe0f2205fc76505ae503a049c0bf0be629f404940bf8126009c3ce879701221a0c346846f05a6281c54c880481271e740498797052a02441638dd31a8211ba049c0930122030c060833902121e7405f80270f2e15dc08c850d0a061a0c3468655128e040ca448f312266428c49691148207384c10a8eec81830304061c2c725b90306049818a817f08d493840938f2e1e7446e94f50c322b1c286802701262612048c40b0121024e0848ed08123040c048809308c24472049c093018202fc081812d00420b1c2248f992252437c826803b0256449c09880c32259051e01d8db4826317e41f0947682570464ae080c1020628fc14890c081870c3c6ca409383ee040c850409183ee040c85080c1017e040c0968091012601ec22480c31eee3e4416382c30522009c7ca8f8f04b20e541838c57168e313461488c1044e0fd419788a502ae50f2061c0bf0206437c06082910206430c0819105072a009c05f81031cda024404982b90586096460983d90185030608180c12255030e081812d00f60b1c2248c5718262d1c626829b1182089c1fa88a5115220cc10081a303aa055c1188bb68183030423081f7020604b401084491f32030c08c90a1225244742ef8063209a0dbc01d93ed1b02546c054937b29d1030e8949127223a142c896800f09fe4492060c103025a3e640968103218a04c409580910126008408c84490182091c0618003014202a4016815f1746103445c881901ae05d40a3910503b63fda0bad4a31cd1057e0fb80bf012611240108091025604c409681030182091c06180a1005a000c862911921ba445c84f8e91028e05347fa91130dd24124186951b05ca33f40c088568187431408c80c28183431408c80c10187057c88840c1814e430a05fc103025a04c409580910126008408c8449049205d423080bf018603040de80a1005a46cc6ef80a71c7d06f686291111f32057e5d1940c818702fc0ba846103ee040c09681310256024404984490186057c0de87c5042a531c29841bd9ad209248d9802d2af20a2c17982e905fa0b420afc12d020605d423080bf224e13148628c00818705d423080bf025a131408190c50232131c21981f917223e6c89a91230902445205fc17508c209240fb8103025a04c4095809101260464224815f017e0ae41618291147246cc0169579037a030c105828b0b0e1f0cb4682f305fa4e2c5f88a2685170a2c6b4849906cd0a2e5c394c50b961bd42988446817f12e4098812b023204b4081815f02ea11840498091018228e412491b3005a02fc32c82c708920b0c14586930b0a4b1c5c58b84851704c408181f702ea057c0958119025a11840498091018228e48d98249005a02fc10c85c3224e30046b484330a56223c544415f82ea1184096810309420b1ca3b8659026239ac14591270b7e024c1248091166604ac8d9802d08920ae4161868d24fe057c3f682e71405057e0498091025604c4060920f0566057c4889488856708641d7835d0f950a2e163865929fa541415c87970f3a18644c0859882eb040c096813102560244049828b01820acc148817485670a2c081812d0122024c1598f99225604ac09880c102324484054836fa09a0d8e01d94b92a35030612494a301824f8a159c29105171124010812d020607dc165828b0cd20aca173c2c326aa411414342e58076349a159d04d214244747cc91292186179401d8063014e093c8f9884f10a20a743f8885b0fea494c4c8851b1bf250844448dac851707dc081812d0042112414590c5209a42847cc91290bca3c9442887f50a160bb428d428b820604b40108119209a3e6489495c121850a1e2bc883683ef04b415c93730c3e0244a4381f72bc60b1c14b8453154a0b3a0fbc1310572281c9b99485290e04ac04880930042494410c835903ee0cbc72e833083ef0ae4503802108ce0acc098812d0572521412280930256521c048937324a2086447780c1050e06341ac82910586040c010920f05ca1614542828b03ed0b9667393110ade1aca159c1310572521412280930256521c048937324a2086447783590586008415987e5262215e435942d19d2a26d2159c131025a0ae4a428245012604aca43809126e6) (ReplayFast.packedGroup 6 0x10ac21685a91ccd051e00485ad05aa10b2046c02f011a143c704408d805e02342808eb6811b37ac085803d005e58b446d88b512aa3b142fc879f028e129475895050da23b040468eba8283219c31f410b9d26142c0174105805e144474940b18dd205046d8408d88ae29fa017c02f1d8a3b240468e930162041475b40b1811a13fc749408d9d9200bc76285e7016237ac7148043011a48dc45c8859247239fa046c4411d6e12842818e09156224042248857116e0234085841103063712085c33d1b8a116475d408d89463ac44b085c90942155494883970216023475d896d1df60cf46e24441808658d424c831f1cfd10462f381cf03e2382473f8321143a3aea19ec4a109463ac40968974828f2b1471440b19d9200bc7628e29028e3a4c01e85e7095248dc45c885901623adc48085031c11051e05884ff1d6d02c60588e93020b3aec2868e09090238a2058c03d09521042017c2951bd639fc7648105052a051c05e802f1c520a4419e8ebb2c7a215c45b884f117616347238e931c1202c477d81271d62371475b8659245a543a19ed63d109e235c19e96352c6d0cf6b1e8857116e213c46b831f017a58d419e93eb1df6115c22589b11ba227ec755433d8a063a62017c58d0bf652fc20e925909fe00bc19e84411c3e36cc6fd8e311c5a0c840ce85a2888317bc24590011d0a1104740448b863e58f4427885711ae20b4b1a8e0d1d9a37240ed848a867b376c6f18dd91be637bc47a81818bde06020a3c4a11bd638a473f963d109e22ecb1784b91d6104167648295020a128414881191bd638a42f793ed1c8d04161488119052a3b242c881051bd6391c714833d1d623a4c2528146820b3b2414a8105067b0a4408c8deb1c8e38a473f80a70bde29e42868e08820b1964082829505720b0c1638075067a0a5466f8e291d9237ac73f8e931cda041c760963d0e9221446dc87f51d4e281c71e825b1d750cf62c580911cda45348e24301807a17a45e742db867a0c0416d435f86be0d5c05b46718d3a03dc33586710b163a7c4cb9323006223dc945888d256613ec6d294a900b2520440980af04ed280e5b891ce93ef41242549054939f3cb4ac18f0c8f7b12448ea462d8f7a18b443249b18da2068a4d5c22b2bfd254e3e889528d9b13ec94686cc935317ac9af824e88a73e3425490ba8207040c22946b782061ada0fbc10303ed060e08181828347040c0d148cd820623320b4c10302d116de08185b692df040c4b745238206148a4d3c103157d26060818a6892ef040c7e046e582061b924b6c1031c95258e0818b7c92af040c5e64945820646ca49fc1031da124ce0818f1a9217040c7b14909820637da2c9c1030b2524160818aac91cb040c4e7461982061862470c103150923160818aa0912f040c54f488f82062a72444c103153521ae0818a9690cf040c54a484582062a4a41ac10310690536081814c906f040c54747cb82061f2a10cc103043120c605e829682e705cc9908091135120a622e9416904701b472946bb98ee31e4411882915e608b435d8c4f10624aba35dcc7710522bcc116882318fa24cc35d8e0b24a91aee63d8c7711f2248447b928b11fe1d84579822d18f2162c41b92c523020eec35d8c2d29021c9c3948c7318825a6412a82b71002305a41bc76118f21d043ad82b7182d20c64f489e7056e05fc60b48298586208e62e8c7b18ee023c5a54225844a4e8a3fcca070c36591a369d3dd10de3052168cadb2ac103f62bc86d1058e02f4162809d05a21b4c3fc82d1058e02f434482c5104631f462e8c772ae64e841db836b260203f46274823858e0274368831a8ff30b4416382c5017a1b440b782c7013a1b4e18d8a292ae50b4636986d1052a0b1c05e86870d021a2c0139259163a13fc70982d08f934ba462e47c58f762a1a3e0c2c701791ee64e995988f5b0874a5b4799a0ca54248a4479397122fca330c5f9048a1bc4ad085db0f261e6433047a199c233ec67a87f916090e2e18e803f071501de03b82728f1f3374a59477d889e55b231ec5f70c791da62a38c3a80e31aa403896d08ecb45148b58a4d20c11d6e1ec8d9a87a321ac14b41e783ce2cf41e88b3a8eaf17bc22043538bd62382081d4f502050b9e173930f06a51c8612d84571c5d1be63a587088ddf17c4021824f10ae22dc4aa46d78c2e2eb2366c7df22e51b060358e1501224baa23bc4771c6919f602c86b30e8e19f235bc01107de2ab2359c45d131519f69658aba8cbf0f5c39489088c730b1c5ab462388b2474a0cbc19703224b2230fc45922c117b6253923c8b9b12a429a45bf8aaa35322d1c13b105115a623486408aaf3ebc0ed91408a6b1e242f389f6812b024404a44038bda100a295d1f710f21b840cc451b89664cc228aca0726de11aa12cc2591fba00cc78a44fb8d3a0a92192c32502ae07ca27ac0e51289131e92c8338898724c44ae44998bd6539a248d1b9094646248e7850b23ae42342f5850d09fe408c22091c8891706740b044818bd61102229c20b040a084c8d9834f258e0bca223c13b064253e4364444183022402213c7890e111096b19921a830321544988857007e0c8c36f81811c85071601381c481271e7c0494085810a286a1fac5e914d50f7601b884487630f741d843eb802e122a1f0c24510610f7e0488a1887b7083437c439f8122)))) (q (q (ReplayFast.packedGroup 6 0x18da061c44920022ff40618a251dea39c431b40c388921564061829720022ff4024916120ba459c8b28a251dea134431b848121d201ac8af834d25f91566286846117fa40048a7916322c2114430840c381861562321c605149518468b0861122c641748a79105062e00fca56463793ca458a30cccf1120108061008efa8c2344143a691628bcf067c70243dd88ba19f2100c8b910220f7204dc20110e60a8a04ac09501350a36ab082d11a59074602181d083cf0adc1468830828357cc0a080271fd619540a095f3128d050630880930aee449c30885852be605042f380270d1a1a0c3cf875516e2079c4c08b63077e3a845868d6a8c23161405e81410566179c3cf82950aee449c0f382ed1f32034458c45e78da206a63ce879710ce009c0d441418f3a1e5c22485e70be605022f3c4490f3e1a3434891270a7a143426385771b0e2d8a29ed429224d0c1618282a71af90d66391875d0e021f3c046893a86672434ad54245833a273a0a2c145048a185c0398271030a06349b782bb19b6297496d867f00e614f430b8271031a0d640a282450666237c89342458bea01cc52a41458c2e01cc9b782bb24de01cc139861726de0ae415d8a71048a0814109867f028a09c41ac82970096037c19888e08b8f22dc77d453d80e614f42fa8a548a7b185c039827106b219fc8714041808200fc788446d8a16149a232c38f224d1156637878116990fe6114853d0fb2169447d88e30a4a20cc393936d08aa3802177d2b510cd057601c82ef02ba031c4c742ef90562154a384237825a239210bca2521223f74847905d0e6a4222108c339066e25141a782fa835329744c2418790ce186423640db817a036c163809126aa15dc11b87b508de11c4ab785c9052a56ac4b2821681b715d406d93550179036e36887e52d09032e25f804d0196119422f80dd058614340138129025e0cdc19c8ac1128a00b46bc838e8197032c2868338819712fc20983f9058a0e3c0d4845f1de60dac15d86d11cf218d406581870bee036ca6d8579291106a66db82e32bcd036e013804d018a00b406f80b9016a55f4173856105de036c07c81231036479c47588a703520f9410841a98b8a06a45c585410dba28ba1fcc4bf07f2032c2fb863b291213fc27c44d9925e24d48fb885904a6420c49b903687f312fc209804d0bee4a9c2bc80ef0166336ca95892885df0bbc1fc854115a90fe65718b271622050c59042ef965a2c4c57281431651036e17780db16722e845bf814317350bbe6c48d43180a050c6c140db8a82363c6a28cc5180e18446c540cb897e119417e91611eaa474c06586b90da247443c485e7051e422c86a803504a61924a1340cb897e104c06282fd051e4354845916108ca3d5401a91d311ea215c407884f10b617bc22f91a500b60fe42248cdb01b642dc8e88a47118249340658649015e0bba175c7050eb1061e25f845f0bee061c26c96d10c75061e2fb804d097e117c2e38637096e174c0b7833705c60bac0c3856f24ce172439f81f68c6f009c76a8a592a55171e25f845f0bee0b1ca9596468b5b2d6c5ab867316990a2e116828a8b533dbc80584a92049168e26292791779025e43b8096828f17ac0a341f995b207e4ab4458f804e1c5438e86a48b172d6c1bf8c6c81f71b541b5858b1d1615e42c789471ad20cec17e85a31466118c5fe9489216e461c8d280fb2115168e1b586d51d16251c2c785791ad252241b5858f0b461b542c585a908920bf40e7816f216e3d548109561128116a61b58e8b128e299c2c2863f10ce15bc95a45a3858e18dc2fb87c68b1f1b541b58e8b0c2e0aec5bc8a7b0b1e04d431f85918bee132a2c7c58b057629ec0b7836b06722de42c6c50b08d1162e1628fea8aab1e543cd87ca853f09d414f454b8c4a11ba032c747007e0c8c48093c510aa16cc49880648a6708ac6e7412182424fda276cc2d18fa0f0462e43eb8fb626aa087c38524e901c6013886500e20fac08744eb89be084c29944dbaa4214c41099648894b073410c449d806a3be224cc6ed0dd62112245cbb3181e30e42cd86e315d60b0c4e14459999611645dc83b9189911661df84da88830ca446e442d89421274307442ba3d25182002c0050eb51046002865e832f00140cb42ef800a0bba207c0050cb90fee002864287b700148fd4397800a5a8219ec0050b8d0b560029480840300144214183800a0802085c0050ffd04160028824816300143d84097800a243a046c005120d00be2fa88890bb5001675d810b005e010400284590b1e162c0ce854b11d222d420785e9012e023414a8e36800b025c0028db2812f00146e2802f021611640ce82d4800b00140368a83011900160028ea6805f3824082802f012e142470440979c120cf422c8e29293622bc46b88bb005e060c2fa80970342023402580050b2216342c780271d6e3a9c73684ed09d602c430a832d001616d436c8e5907b60fec2ed8e072c323ac20c1c1831d810cf60c18ec11b8a060c1cb80051d4e118c19e43979b8a0084760433d9b8a0014a16806d1d4d025e0c1808d0096001419e844908b23b047538dc500da008404b433d9c520b562c7858b1162526a0c1c4572a1238a2002c0051d6e14040174147806a093a002c10b0b2216342c78ebb0896060c27684eb000a051a0c1c5910b1e236446d88bd116a) (q (ReplayFast.packedGroup 6 0x133414a82c303ae50145f84731804e0b0c72847218a1618da049c2c70126184c9684093812612f4387c091058e375a049c2c701260b0c4b180db0fd91c160ce953c8df71f9c1c88feb224e1f944fa45198c2e0b24153867c899f5b9428c447588ea133a358c3770f590a261e282888d5f423c9cc918a8ce3087c06886fa8b4b0df409e458f841e2d52299c5470279127e1bf813c8927124c5a343e987e200421b7ca7527ea49aa178c4df093e119a174c80128120a8a144c7d305d2511200dc71b027a4dfc013871d0e2a176c2c782c70dfe2b841f495670b4a23ec47b88f9120624f4475892111561d4c3d4872900360fb4636401baace009c37f801b0f1a19a45f8836f093a0bc4144853305c2468a299c49d280a158417081ad08e6154c62243e9978a319c6548221078614cc3d483e88b4b559c2d24465928e11922fdc5c9175d0b76b4082dc8b731d1c18f824c89334c7c24c93128b430bb409e45718fc247822b0c7791b4115661e289b689cb17ac91a436f8f661f12192c36f064912763bc85588907010c24e4131802e04c2207c8710c810d5e35e840e83a70f8c0e943478bea23320b4c16924510a6e013870e84ab11243c542239592034459741b99376221c49180c525164ebc14b413d827a088c61181b90535088e15b813c8373088c5e481b9195e0424653813d047215d42d38c8927ba32aa117d39726ad04f609e8109194e088c2bb84e4827b04f45e48223821215e4653413d837232bc09e8c89058e073c6b78c6b0212329c0a18563194106e60848577194d04f62b08109827a04246578bc903723164111822f1956095414dc2c315fd09563b081b3077a4a1c99580c50cd2120c449422f858a088e635813d021232bc9c78bc8837304f40848caf179206e49c78c6a837306e46118a0d14120b0c57f8683058a32aa0dcc109027a0adc15d84e4821304f45e4822f044631ac084828112b64e841df8c3b2686251a084c22303720424164422382122bfc11781b91956283450482b70d06308a084c22f09260b0c635813d179204245868c3a82132d641618c6b037232ac09e8bc90446166c117849303a622a447f85a118f6228494588a511c60ae4611869d05360a840848255071e53349a183570e7656742dc429b8572308c45288851152124c1618c6b07a62d6413a92c725ea4d0c0d682cb18960d1c0bd829a821304241508dc704aa324474696471222312c20f8c9929124e1a249c2c306d63fac4a3829fa59e4d0c39d87370b7108be62c822f037232ac14f8c6b05862bfc09e8bc90dc6124a14fc13d17920ed49d041b9827a2f241638aff058a31ac3f081b918b20ed40d99347045f160464441b9858a31ac3f082c715fe04f45e484010e3630ec2b68581077e328464481b5268d04f60e78a0d1412161465787d3053e32ac11782c3056e2bfc611822d07b203dc34e94ab191215c465093b11d3e265c47396e111ee05fc01885df0ce24a2c4758c59256613ec0dc951d014e282c02c810b027a1fda117c585195e31ac1178c3b07824e82117c29f045e0b24635858512b64e84b5e83af128d08be635822f053e32ac2c28caf0572308c34e94ab0b06322214fc2c715fe08b42c28caf276223dc94582c518d617ec15d895b2742308cb5e83c101ee30ec4a38a6705c2095414f89ea8bf70dac162895b18d515862ba8ca689cb15846558caf18d62f241e182210aea13946444561979231ac657938f194d1396339939726f9124e15b8c2288ab2d5c57e808318f1110eb138c2c87c31bfc19c42cd89ca0b321d7c1bf05c225621a4c16f117d0ace2bc8bbc8527016c8ff4271852609c49538ef12be234f2149c2c51fc909c6b3782c7058a2de4b1d86b9018657c489391292256428479785df0c0e117402c8c890c620bb448a8511101e262c7fb420d863a4412061c0c3058e02f42fd921524b2030c07e8bbd265e1e4c2fd9215083a52fc163805f0a1613fc22a834881870a442fd8669052a030c05e9259083a004c15982cf0d26124c32b82930592480c106827115ea321c62f8c7f0d5e4da468b8d22841b16ac106899b15ea321c62f8c7f075e2e2c3574293818602f433482b705264a9c57a8c87183232141168b9711590ace06180bd0cd20acc95393d715ea321c99e8c848567030c05e85fb24b20a4433482c905660f840f684c71b0e30ba159ccb90aee321c62f8c850e6231fa061c295004e0a442fd811905860acca5f925903ae48a422192c70c822e2c06144438bf6107400994bf273a553c16784930b0e1fcc2b0844317163a9435842b388920acc2fd809103ae0b3c3f981190c764da406147018bde17ac8ec46fb8ce6254a375c12d0f711ba62f187208d4b42bc4c891748d0705fc991464f84ea193a33ec29710624be232fcd4d052d1976abd89848cb3540c68e46378f8201d2308c63522f1156614483aa805f1b3c01744d189a2010c01d8fae89a3363483643259ed63dec01c8fd886131f64103820d023e3d34062832106120c7419242e58df631ba14dc29b0305030e7d1905d22c6570486440998a161564024809901860b9400884d525d60fbc482841303ca536a172c099018658ec3608bfd09a242a48b0905d22c6453c7d1845105c913465fe8ef48187102c2ac40998ab2102c2308bfd01860264800916122c6289477a914f08a2) (ReplayFast.packedGroup 6 0xe4212ac4490d9e588451985030996185415995fb2b360952159c4cb0c2a112415984da86bb1c6c21c42b3858e10044c9867c83f30dcc9a941ed8e520ddc3a941c384521514a9f41a78f461eac36340bd85924dbc30d87b680eb0c9c372405fa1163c547ee9091211a0f748184019a31242bc7138f448027004c00c80748027006405e8013254e07b200cc2c50da21a240d3868b017a006415d8579140e017c0fc8ea322c1069e34580bd0fd20064013835d0d121a04907857900be08148b08bf1227a0e3a05ec0bd056601d62858074817b0df41598013034e02f41ae925900e9069e00982b303da289406481a70cd202f415b81c3070a04f470595411399070e61b8c0f03862baa1bec4bd14690d26315813c861303243348c7715e6070c60b42c187de08ea159c68b0d12004c05e81a7052203f404e858910920b04159905d2282574ca8442c18d16069c009835d017a0a5492c84ff0466052a159c2c517e1069e3688013034d006605e801380260b1c25e80748027024c1ae82c700ea107400c801324b20b0c008864107220e3c15c850b09fe1954a6e9221059e49f422284f517e23a94266402f8daa00ba145c281197108ce02f8e0a841b256c5e241f59e7a458c0f9c45d22c106b650388050852141c9104143a70a24e208fc12d008a4d22086c143008a047c953802125b2274c04a82c9021a03bc034896c828700844e981ad023e3bbc0f9927902860aca0f9ca3308c6047c953802105925134b40849a8287073c0a1811f254e008416481ad1dde49e40f99105254e57c20f9d3ef1715050e264811f835a050c08f86eb046607a411b411f83e617040a18045023e3bbc010828f05922a8ca2686eb24f64b647388011082a302c3e18973128d07ce010814305920a3c96c952b0829079e05e81a2828706b40a1802108c602720d6c021034f02f43204143823e3bbc920927900425a044e9950f09365934a44411f823e02540338021034e17d4551802700f6189452e92f7190a321c57a814318fd069e01089d3035a069c27096af0042027405e84491dde18948c38fc523a2474c8b0803d0f1232146438af519fe1a5c8cc41ad834e047c7778021035a35ec52e86410e1e4b6435b8011066e0bec0df8cd1238106b619c81a7823e2a8c010807b0c4a06b40f381f3289a0b241f781f5144a33e467d8b05196a1a740d341f5a5d6290441b8abd1be107ce010896f144a33d20f3c0210c4a25bc51288d4835b041c61741a781ee0a2a0a1c0f90d360a2a08fc1430042027405e8021013a11245a68045008e3bbc08f81a71616067c8128f6f149a3f720d3c021013a11240228eef0ded050e0228047002a28cc23183e9034e2ef4997814312ee2e443dd936682873bbc0238a33008a050c00a81a7177a4cbc00880210a265a045c884f303ce33442c441a780222acc010968103cd047e08f8ff68287008405e411fa22241341068e968193050c652813d0192151c5ab40c996ae050c65280c9195a069c94f88fb127a20cc08f813d0fa60d2457e8a05140254dc61c872f18ae153c62487291b260ddc29f86b0823f069c0648cad023e31a20d3cb57178e04f40d38c6906fe050c6528547082d069e09e8143194a032465687d306922bf41198b570a8e069c61c816f03ea23ec442893d0582315c1ea8309189215441c287b5056e308407b859d018a2c740f98367035a281c8f58ef3192d0c262a387291dba0ddca2e87528583069c61c816f02860d24652813d16ae151c0648cad0fa62bf415b8ab31842031421a41a78286329409e8b570a8e08cc0648cad06922bf41168a0514021c0c1be81a718ae06fc2c18c8703ea541c1d08ee312e2277447d87a90e4a1c8c6248c97110246040c6866f0cea086442583091c21069e5ab813d019232b43818143194a151c1a48afd045a1d841dd942282430314294411f82864e3c65240c996ae04f40a18ca506922bf42a393f711f620cc06496b1024231e408f81a68243050c1a48581027a32940648c3902ce312457e854727ee23dc4658c870242325ca088ef3174a327c20f8475191d048606496b1028632940c782c1023f1614b2c40c986922bf40a18ca5027a151c2c0877f05fa1c6c090836b0192112408f808123a6422c9f5948b230e13fc8e3411f994a151c5d38c491af63d52064c34915fa329409e854727ee23ec4198c87140a31e404e8455286a047c78a817902ee0324067898e8243050c652813d0a8e449c1a48afd0286329409e85470b024fdc47c9285190e08b42c28bc70ada034464f8121036a066c0ee4143828615e45e341438aea15dc65692a702860f0464f414386922bf464380d118d2050c65643c18692321c9538c6915fa0f0462b8edb05910f0606889be86931cdc1a48bc70c72089c1f184a7194a0f049788416894f15d42bb8563190e32b464f83b787860dbc0a184a727510d262c2834918ae32b41db8579194a4b841e0c5330c710d2609e83490b0a32b21a4c3490c720dfc61c87030782541c2bc8ca48e6f0b0c6344735844e295c36e4731aa3639848ea42a3a516099c15147218da2562c25f96828e1f024c05e4637acee22e440c81db2cd6002c98a451d8a3a0bd2049c70f0a16024a1cfcea10279024e04985a10122024c23786370a1a024c1cf872101220b1c27a873106ba0ae450386930892))) (q (ReplayFast.packedGroup 6 0x4a84285839105fa169c10186350082112401380bb005e501438d8bf119d1014600d80e10bea142c31d861501fd006e01385f500360b1c010844125de18ec30a82c3071e0b746bc820504260614099401b81c2014431a8077017601041b582c50035014603b832d0652038401385f525de18eca95861300c200441c782c905ba084c49482b50506014469a40618a16018408685f5035501862fa863b029e0fc44bb83e300ee0cb419482fd01760b0402080e10026104c280856b05de0e4c250844919d2055425d852700c20e9c11b415582aa4e6480783a31f65055684c90711f0a3f842f48636829f1c6c03bc39107e210e4989879512ed010603b82c5029e038493780410a0a0552020c5f50082128408681ab8a4e03820aac4f92911053e9538076826317ac379407780ee0e4402081310e2a03842fa863525be0a3c2858bea8263038403b81310a160aec27b413180ee0e4419485f501c218d414d871b05fa5ae400880bb002611242858bf10f3204c49f5905c8263333479b905906a6429a03bc077088217d4013838f05ba0e3c00881850312009c19940778bea4bbc00880e1004e0e4416496b9071e49bca95832928ca084c15a892905060144477404182aa0104b408077070a06aa03bc0e1008249bc30a814f2d020e3c95383df0826184c2fa952b0026149c4e983ef00ee08dc80384eb291101de1058d4b291101060aa83290082038431a8027093a00ba020c155029e038401380bb002617d40208617154e4bbc1638207071e0d5420987150aea11a4308807700de21140fb89330ee62e049ba813129c1081e1c282bf23f10106020827302aa01040a780270bea1c5438d85db07e2081a020c04102aa053c07080bb08261c6c12a8575167d09560088155065a0bf4070844920020674787404182aa053c12a82b100220cb417e80e1089202ec00984130e361714800855f00821914070844905661ae4554834520b10ace2e4926e85630954139c2c52d0109560d583f102aa053c01385f50e2a1c6c2ed82078ad60bba0d5c155029e038401385f50022104c38a86110a4d05560a785810931053e60085f5029e185431d815513820e742fa814f0c2a156c31d41558e3615dc5c881ab0719053e070850b08d204340a2c2c5002103fe264846881c317d43538a5301c219043f494190f4903863208a53028a03fc19683290bea18fc30a86a7004e02ec00987a5071e557c15d80e1052e4cb4b41814f0a1613120a7d32f177903861c7955f2c42004c0a7901d017203843908fe4829f03ac026927b2b163f920a2c6410bea18fc30a85cb0d4e009c16292f704261e9207fc4390c8102ee05d8585093102ee2fa82fd065a02ecb10863f0d4e184c30a80ff0b0614042bc856f0a1614b45b882c50f4a2c7493387211ab503fe32080bb8b0602ec07f82c5071e15e4224832905fa004c14b82bb266245542858beb1ad903fe2fa80fe8177160c2fa80bb01ff043423640bb81760ca4162855b071d02ee0f780ba817b0b1c07f89c9212a03e44d585712aad02ee31a8027005e17442c1832d0652142c0f48501046e11a42fd859302d602ec074815481771b3c36a862d12da21141af895680e71a6c03940b79e8a066c80540758d3a01ce3eb86c680e301c42c080ba80e301d4038807280eb170c03a8585017a02dc17c40bd80ea170c4a685f32b1e09bc05e85f70b0a1b5c15d82b9054e190414b8449028a58745af94db094226d2038c2a705720aec14c87330be60a5c2fb85c10bba16143bf80710b0204345698eb304b2053c05c94ae829f1364532870d0dc216ec9f590f0816f160405b40738b8601d42f9958f04de02f49b791f9003e01cc17c839106c902f630b8585056e23b49b791f9134e007c03983ef283502ee05d8331017a0adc1c291f8817b02ec198867f066e16142f980750b82081c05e82a7052e012c2918577058102f605e801d02ea4f520a2c3651fd6051205dc5f701760b1415b814e817701d490885c30b0a02dc28e82f92bde02ec103c5f7058e0ae40a7c4f70c8102ee03a85f30b8202ec28c82970576556c13940bb8be6563c2fb85852706536cb18936f0576190408684690a0620ba05bc5f3002e009400f936f04e60ae4077829680eb10042f98cd10c2e170c03a8771016e0a3c96383ab029e190482285f70b0a13dc15c80bb01d607143fd806b08d102eeacc94db2706488c66c95ef1b0e1bea05bc6410bee146415c84f680eb1dc42cc407188921904027c449009e185c15d8a0726e61644353404f8d9e095405d804f0da2112425f84cb270a3e8413787e3097e02dc6de9621058e1dfc21187cb0ede1614162828f071e0e440388207058215eca6d92672c923782038c2fd0c2a1b4425f929d016e1ae403882132aa20da403a848304a621544298931123619ec33b8d610b6a25744ed40718c2a0b1c159804b0a06147c03a807105610ace19b821105c6223c252425588925884013834681771124518404f8892009c367804f2c420d1a027c58108921b4412a82c71b7a1f1cb10856d004e09c402785f7098e59bc2bb8d8701762d8cb41425588921b44b10858106ba3f4c12a8989002a25ec14b4255858e112404e86d10892009c6de858106ba15b413782552c421ae43bf84cb1f4218542ed85dd064a4e1432f8beb0cf6247c1628859299e) (q (ReplayFast.packedGroup 6 0x2dc8fb827f00060284129885510a6226448d83cd2486073c2509382816f1e2444a8917079a490c0e784a10dd502c63708e170a564ee2055c0971e8a193c0969141005a07c49908327065a43c44e3918c812f4504836801f006a17ac0999111049e213c8fb92bf0162192413d869d04fe02ac050800d000e215444c887910b61fc401680b71f5e012c74783130182025c878814902a6058c2d98263215e0f9c15287fb25161e3c8ba4163a0da00d42f5824f10aa24c4427885b009608f442581632312019c4ae918c82c7227430290af0ff645d20a9c33b23ca054a04bc31304fe02ac005800704f6066416c82db067e1b9c04b82a482a741b401a85eb049e215449881f7231904ce8368035005a19242f5914102660bf4193832d04a643c48c6852b109d04ce016914120da00d400f86490bd604cc8c680672312398442791f710b609ec14c816b215e332419d91e521e2095c2849184826700b405b8faf228207c4025906d006a192447a831f109e14ac71990f0816f41b401a801f294e47dc4278e612312019c8c688f5228102c68368035005a007c32485eb049e29cc42784a123ee529c13f8faf01422c5416380c8805b007c324906d0bd6402c01f802d0162444418b80b704a6213c8fb827f0016381208fc67706b218ba058d00b016246240168f4520da398442b880f003e192442791f704fe001c359918681630dac00f864920da17ac3128067231a0c8c480884f10aa214c8fb8899123609ec8a087892c520e2c1e4869d03b212ba016d06d201600fc00f86490bd600b41b59141063a094c427885710aa214c8fb882d1132246c13f827b00160a64058862500ce29ec8c690af0f1258a40b18165053a0f2410e84ae8163007c836803f0bd6450418e8253109e47dca538faf008a192413d829904fe003400392bf10b61fc41b5918901f642bc14e8607113a35cc058806d012902c6395918920da00fc747917501c22b64489925310da1f5c9e688cf11a2221405886e7284103ee9c48a8a805b41b4805803f003e19242f59111062e094c42791f7294e09fc95f8faf000e002c050917f005a019c8c49141025a03ec0e784bb12e903ee836900b007e0c5c12988551132213c42d9217078e06f41b9889d215d00b6013804520da402c01f9111062e094c427887910b646340998311230a43c40a9802d00da01ac352833b0672495a00fc3930356007c07d811f0266461419c924e826741b48c6900b0266240208fc01f231a41b407d9111063206ac1c986490bd608f47478149023e531417d83f70db245041cc878913460934427885312360654b14411f8676047a0fbc789222246348c3906d06321be208fd06d003e463407d91110632268c429891b10aa222c08f8faf0c92450492184a103e21bac7a291870e9606841c140fb8356047c7d780fb00ef0524193807681f7402c00f918d03560e4c1029185298a04f419d906d003e46344808853123619240d58393040a461492791412c521f5c1cc884f10f2531407d90af1af63d1442d8e8f03ee50e4304872507b50816836890110aa24c4364914083ef41b400f918d1202213c43c885b03560e4c07d90af0c0e33242468f45230a35ec927401f83560e4c83685eb00ce381c3789189201600fc0fb91110652393417c82f5215e005c00f833b049e213c42d8cc9012a3d120fbd06d03560e4c703900b007e019c8c483170c1a215c4168501230a397c8c341cd82c22c2c8c341bd9ce202da0d5d0f1072a45020cac31502a9064e3a6918682d7055c1b5918d00ce46248368a0722ea2b640de41558e861d143a483da829f064c0c8911100223d12099c181230d047e13a839a823b2b642358af281ff2bc46b18c5c81f70cec1a68ab921e103868ba918915b2190a05ec64b269902ee8469091211241342f08fdc80ef07c4a99406993ee3dda033c02700d2019c2fa952b2d020d1a034c0bb254e142c03b802700ce17d431d931300d2184c30a82fd021a047c25094891ab502ee285807701760a3c03b40bb80ce17d4a95806900424b6420a82c880ef142c03b8067021a01a203bc07700ce006c2fa84a101760f8c95386412a5618ec52e92ef26260b0c224870f26ea184c30a84130ad60bf417885270426143c9b392d906ce0cbc17d8393017a5224aeb40bda912055205dc0bb0bea019c320952b0c761c3c2ba8613052e15ac3f685b68177006c287832f093101de285807700d301a4033856880ef007400a809480d3019c30a926e80cf1b5416380270d9e222403b86110bea1b4431a850b003634fc05d857500ce199441886d50d9e222403b80bb0aea142c00d80270c2217d436886351a7e12ec033c2c725b2274c01386cf098a2a0c034806712da0a3c16285611a6608ec3b981cd046d02ee03b801b0a1634fc23182c700f6009c36a86cf1112184436885f5017602f42448beb169a0b142b095f1224e10842bc80e105ce168c5c58ad10e2614841f2850f07a604740ca8ff681c3140477040bd858e009c36a86cf111201dc3088665017618d433e40bb80ee006c2858d3f08c60b1c96c89d3004e1b442fa80c52b32011454180fb0af20b142c2828f14b201a489380bd134a4a441754077803617d4285840e80c303dc44189ab05462282028cb4116ee2b22020c86502d500be3a889430db9006e070801b00a2) (ReplayFast.packedGroup 6 0x112408c95831e2a419c8184163812602440608003089204649e592651c76114a0aec86b14810556048850d00ce11c20a9c407253a17a42f1806723a9053e1618fed169a0b1c68f82c30192317c60c82270692090a0a3c0111a6104ce1bc8b0c824f122c61b41178d1a1c62070c013067103665a6815b1779035609e85492a8d030694e806720e502de22491270a7a3e245198f2e8157177c90381168153458c3c491d6814b45843c491d28147143400140a19eb63d5c7a986df0b7101d67ab87491e5d01762ef908e803b295415d8297003a4ef2015cf5922ee3cf2006d0911e2a003482e401f80ce289200cc351071d00367ee9089088e422a005c50b2179000e015801f231601d4118918900064334836828f22823ebca8d884f10ae215442d88171132002c14c82a700320adc06490af00f602ac35e860704c2097c003800900a60174006900b0aae59ac53c8f430ce607e41e7400d808e0252005d14120da0034005831f01c1002e006800b0942000c866828f003e49e42df918509a245048c5906d0a1e26548c6400d8016128400190cd051e007c93c85bf230a35342a6906d1f5e4504093900a8017007c8c5906d000643341478faf2a36215444c8857102e450403a82311d1e02842629413072603043c380a92016155c18e966b01ae0f1c003800b001a028c05283e3045605740a78183021622a440d80b707d9030600190cd051e007c05084c528260e4c06a80c101b103568368003219a0a3c7d7807523124bfc00190cd051e03062ab900b0153450400f918b20da143c32d40a1803e462c8368003219a0a3c7d7951b10ae205c42788d700ea4624050917f1a9a4cc42a680c125fe0354054885f0b7e16d427891848183000c86680a122fe504c6a6801f231641b41478faf2a36214c48d823d018219ec2d78c8b1832159c3418c8481c3143c8c640d98232007c8c5906d000643341478faf2a36215444c9141005656f41e540c180064334050917f26623534054856f177902de092822519a902a600190cd2282007c8c58789231a0a3c2ab83c520160cac61740a1803e462c8368003219a0a3c7d7951b10a6246c42b88172282191c05492432cd64634287900a803301d40018019219900ae8368075231200ac7a286b90462000c8668e6114de21448ba87f52c8642bc18d966680571ae400190cd0056264c14780a080570b148a0802b015741b41898011222100ae35c8003219a0a3c05082c5003e0b1c03a80ab09423a540158d4d25122bac57d8af103962b344ad40ab8006433414784d120da01d48c48e2510a21fd435c8faf003e0b1c8c582312cd216c404bcd090c6100ae1c980970006433414784d120da01d48c48e2510aa226435c80a11f5e450415d801f00f6128474a80d126624a241e683c7027a02ac888802b12b60ca407b8cb6815701d40c99188812f000c866828f09a241b403a91891c4a214c48d885511323ebc8a0801f22a20b1c35c918b231a4b8c18f8789012e48ca050c01f231645fc323906d1f5e49e4b34401985320a9c00c4075803e462c8368067231a17bc00190cd051e45047d7831f0f1258f442a88531262246c03a86b9246612845f585bf2bbe461203ac003219a45048368067231a0a3c7d7963d10a6246c42a8931003e462c18f8075021a128429a40758156185c8578f450c2a42c4300906d006a007c8c58067231a17bc00190cd051e051c05691411f5e215418f8789113202843128641027a03242248074815741b4033918d1e8a007c8c58003219a4504956885511321e2418f828f1f5e028431d906d0006433400f918b22820a3c7d78067231a0c7c3c492ad10aa2264050884f10b617bc31280c90c8204f4224807501560adc15390af00b2294412e833b06ee0e3c88840ab80ce463400190cd22821e241478faf20da00d42f78c2500e216148578bb100b202b471d85b101a226a203ac69d00ea248c94582a1256638ea050c28f00ce1ae416382bb104e2faca0983930802025e1e680d11601007e00182912199000e8a080032316004c888906d0626007c8c680970efe02848c483031a265a4a050c00323161b440d480978006462c04b82951f5d025e836801f231a17bc001918b002644441898e8f0076029cb1e884f10ae215442891f7102e24c444587f50142359495f82790b6216d43268651012e462418187070c5e1f441fd86c51256248c464928b095603646da83c310020d041c04097a0da007c8c6963d109e47dc05092bf22fe025c0018b252315028604b80c90006462c3878097003e028425c8013273a0c0c09e40a18006462c009839920da007c8c6963d109e47dc8888e8f22fe24dc34e81550279025e836801f231a58f442887f5007617bc001918b00261ae4368918906060384317860716f242ba00fc0032316004c888906d0626019c8c482312d26213c42891f70fea007c7d780971aca16c405086b9032618ba050c003231641b400f8faf012e1e7c00991110626019c8c49693109e47dc53b917f0bf2541204bc01f20da000c8c5801322220c4c03391892d26215c4168393072a43c4703900b0aae402c001918b00260732016c2c501fa1a245f8401f80060a548c54003a0da007c01680971e8a4504327812d015644441898003231a019c8c49693109e47dc95f851f22fd000e32485eb0f12))))) (q (q (q (ReplayFast.packedGroup 6 0x3246378c5f0d3a1f7c0078b8b07860efc6458c2f25ea4d0c1658c4326824f5c04f813c801f039c0728bbd001207cc59140098012039c0354009801e0024051811900ea3bfc77480391e2a4bfc0ed8f3c80730024163807501923ba400080a31dfe0ae4161800f000604647ab877700ce18f42fb84c12a4e3c747ad8f490c02591c0318c1b1e2a00e42f780ad1aae4fb49e9937b03b62c8c63040758012000c03584bd00d600840048003001e046403a8fc9211e47542f28d57096646ea03ac06b00420024001800f023212cc03a8fc7211a28848dc407580d6002400184b30002028c76b81190bbe02847c0908300ea0822050c5df00d6002400184b30002028c76b800f1c4a214c48d80b71f7a028491e40b78012028c00185df00d612cc00781191aae4bfc80c81db22ad01d616184d500ea4132050c2c309aa3e6403ac349026901ae0078001058e2d3415c82c31832032462f869d044e57c49eb84ae801f0024001806b00ea13fc00184a1000252fc2fe90771dde0284846908f21164244844800f0163118483c40a1800612840009077297e17042fe85dd1dde028c76b824f014240948109023204e407c00784612025028642a89310586128405091c723a65a0c21283232bbe36ac2a686190efe073c24b82ed028e1622050c8510fea215449880a1239647248e6874706461c2c384867316e90286000813b0302179c26a912c80eb002400180a31dfe3c5427f8f530a163d543ab8f5a80d7002400180010942028c90a946d1dca17740968eff1e2a3d547ad8f5706461d1c30c84ff1ea500260048075025a1284010840700020b1c26882b909aa01ac93c947720f64e540a092e7059e115c3a693731a4e4e32035c00126ca135416182b90942101c03580a105225a2c42480b1016e44141439572816300840588135128e2b646b494d0816312841638141059d028620393cb218a114c39688510fea101c01096a904b64902035c06b24fa1fe4a754093875a422a03ac00900ea008400084d50b4101d6004850f025a008408c8ec3142e3e048468fdd03b6035c40c88b913e500260048f1500ce3cf47ab850f1dfe0c74a6b8f5480133c547ad8009063e3cf2004c009080e01d49328e971e2901d60048ee91eb63c542f8804300020b1c08c801305223cbc0838f211e7a28ac053885714f2205c77f8db5094201d40604009852a002203ac01303a2068c03a400981ce037478a80011eb23d6c79e802b0be20c7c021923910aa24c4aef8f5310a6246c6598f5127d6257438485b52a1e04c4b1084b48003002404884491e2a0004a8480028003024400480011eae11bcb208f1d0c0e3c5479e84491eaa024c2828f5b063e09a2049c09100123d540008f150126142c79e802b01410006048809300123d64000828f1e42192478a85eb1e7a009c06e80e300ce3d6c18f80b11e52053422f80cb08ee3d546a78f491866145c7a9414d8122002479e8f151eb60c7c049802b0892000c55889c51dfe03062818f528013000406e80e300120ae4094812f051e009c060814d121a009c049800302a600dc0488449023211a423884f7083e20d421b843b00ce05440ae8e3b00ca42a485e900d25550576001908f20ba42444208a448183024c004800302a60ae4048846908e213dc20f806702ba423c844908b20ba40c4848844704023f74060904c82bb024c22481191c76019485a90a9217a1e247574155823240c4496908c818300240018037000203940718093089204a409788e105fa0cb41938a6527d6423c82e85bb0f12100a004c2b9001203042868fdc81830024060815d058e032400080e701ca031459785ad058615dc5a48b550fbe256cae584928183024c84740098126112408c800901822d84ab595250e0217ac18b91d5003644aa060c0910126112408c805300b6016406080650e0a42da004c4070122024c2248119001238ec5b080530182028c7f140c1940e4dbc2374065a352281c85d40098e0217ac288902480030244049844902320ae40aa81630002409477f85eb1c762d847f1805b140e404a000c163018202440aa82590572024c22482c70232002431e8a0700ca05ac42b880f0112000402c819d216d019604882b90012281c06082c70c7a058c0aa82590126112408c8f591dd23d5c7aa8f1d2a36019469388571eb61d3440b8f2f1a4a23741948f510a360a5a004c163018202440aa82590572002427f8f53032616347ad41938122024c7ac84811ea9002604984490232064c380824f16c2253c427800900a6016c858819b10f244748d5826b069a0c8c19d8e7721e9064e048858c82d7093c3988dec82c70304048815504b20ae40498119211e3e0478a8fdd02c6202440688151a4a420c25984ff21120ff409d805f20f2016cb2f9037048e146c905800d0de217f49e4405f858e18f4503850b00bd058e0488f1508920464000815d833a422a060c09102aa096415c80930892046400180c102ba103445c881902c63e047ee80d703b641720b1c2b902aa057451f800282bb000c048809308924f2c0b185a9140e2ac423580672d21055604984490a1a000c0ae82fd02aa4fac9e5415582ba0bf40aa80930a1a03042688003089210343579399116a22cc7c090911262246c2e6905c82bb024c048850d0182000c15c95ab03ae057428a81630122) (ReplayFast.packedGroup 6 0x14c312809b1f89008600d800f1f921ae4024840709a23e047d1831f000f48e400388550b6a130a00dc01b1f9602240248f81080e01640108ee900be01d455b8fb710ae281c4078f8d148e112432094ec80bf017c00d8fcb011201247c0840709a23e640098fc91f4648e43c4885510a6226448d8cb31f7a000400982c907c60f241c99413052d017e7c0801b00be3f2a010c01b1f963e0402f8021013a3e0452d804880433f147c080490042535c7e3401b9f463e0402480911d2e01e41898f990036021c26a4091809212840489277013e2e0c14b409f813e01e4250810d010f000403c8049080e3f14233806d010d027e03c809f09aa3e6204fc049080e01e4250810d1f8e3e042f884d1049e21443fa809f1f1a096c7e2409f8092101c0488fc900f212840868089140e2b64172409180f212840868fc7011201247c085f1080e13440098f99049e21443fa8fc50e9a096c7b98f8d140e3eda044c0491f023f140448fb70896526c45c88590be2101c268824e811301e47e28f81009202440448f991f02012430a810d08c612849a58a3d1f95022603c80890021026e0248f810123165c7e3408980f201b47e282bd010f3e0402492eb1f463dbc18e93eb0892115c3208fc680f3021c7e24075889e0a4a02ccfc500b23f2c03a8f9900f2021e7748f811492012203cc04900363f1c22b84071f0213547d1809116061efc7b7407583423ba40cf8f6f00b23f2c024840709a2019c3608fc70dd23e3202cc049080e01d47cc819f03423dbc7748f8109a20c643608f8d0dd201649f54075809201d47748efb117221647c08049006e004c7e492391f4501d602484d51f46112423f8f8080bf0c7c7d14059889228cc7e3404981463dbc0248fcb1f0224047e281811f8613fc7d740499f02028c7b780491f02028c7b7831d1f45012602480591f5d01267d78edf00ea01e47748fc5033e3e64009801b00be3f247e38ded1f6e573c22894ad109e15043f8804880f301d40ce8fc480eb52742f2805380ce3f1a024cfc71f5e01247e285e71f32017c7db860508a210c4029809480bf102cb1d4059827614147e1405581a24fc201cc3d9013500b64148f4908a23d5a007c02d058e1a24387868b0072015400786d101fa0a541628ea3177631bc9f3811c801f1c3c345868700264964007405580721a2c01682c700261b4407e82951d5a3afc76581bb0146030c168822280731c3c518402d8e1e1a043438013035a0b143458233224e11948b08feb14ce00b2006c5ef0c3100260bb81790ff9001e3c4813080030b1c0008641000e08c40018009001a0ae400081190072015422d8c1700b2515ca928e3b2b06014c229806524d21fe41f38c7080b3000c7c0908f2462085202ac039001a001cb54908d142e000a01cc0070462000c004807b001a0ae416195ab03ae000416381190cd2004c148814100aa52d422d950129da00e49f684a1059d015616380c91696317460b82270bb213740b484ec8073002403d800d058e0324003823100060b0c00081191f8e4234361912921ae458c3be892b06264fb405380d3234e23fc9ca81cf2c8255444d08bf105a6299c8a68f68800f0024006800700be101c0519023211a01ec12c816b10ae20b427f91c90276142c4be895f239d001e004800700aa398442b880f0bca0464a2b82b900be019402c91d10d6600e202fc4070146004c28580e10315015620380a3211e004c28584ff0175001e20380a3001201ec00682b90bbe001c01c80551f0213fc844805f20f2021c84540558bbe001c250803900120b1c064867305720b0c000811900d6317460b82e5156a2d8471d858500aa1b345dd406b88ba13fc8e38aab0a16474a01cc4070146002408c8fdd28ae404cb208fe32042117471d4007801201ec20380a304b2003408c80391fba3dbc730836310ae001c407808908ba408201cc009001a046401c8f811cc2515c42b8fb7101e59047c680590d663f1201cc00900f6000420380a304b20b0c01c806b169631bc0cd85752ae501ae004806388ba422a01cc5df001201ec00681191cc24bfc6ab836310ae076c003880f01121acc0a784b322ad00d620380a3001f0a345a5400d801e039c004807b00020ae414a908f0072281c01a800d02aa000a006d46d0a1a13fc006403980020b1c320800f20ba0a3c16180e501c6002403d800105ae00e47519519038a4b1c105807880730b1c00080e705860a54007908d001201ec16b93d7004e0ae406e80e300c600e400180a328da2d2c71c8aae80c704bc48488ef121500e620388410d5a157201ac2c700021902007c0e7001201ec0008119001e00d48b194570bca453cb2090a903ea38ea01acee5000629248b0400f804e039c072800900020b1c1618129025e0a3c14a80c9001e39842f28855126200d4a8c8ea315861dc41d8403588b618ac22e8003014651b48e991d10492109a007c2c701920b0c15c80e5001e2ec45dc8b2f0d3a089c24f84ae801f0b1c0648295051e0b0c15c8009006a039c000800f0d2a1a7434b8c1b182a161c1da83bf1826092c1e8884f267e47dc13d90d6801f0b1c0648daf058600e463380010586003c16380c9052a19048ea86730aee31b201cc2c7019236bc16183c3044212bc09e91c50aee162a007c0e701ca00041638bbd169a0ae4161828f1832)) (q (ReplayFast.packedGroup 6 0x504c1c988551132000c8b180a320460c740ed83cd0a1602a2005c00f000e475435c84730f7a48f2003c2bb006e001c03280a3006e001c312803d0112002c77f805f2041002e0038021001e016401b80651e4a000c01e800b09fe3d4c2858f5503023d6a005c089000e008401b8065001e0164792884f23ee002c03194a707aa3c0401f88510fea214c48d8003047a1ae400f845d00d60dac03a80870c0e0a7427f805307fa471a03ac0070c4a00f4016406b800e00dc032800f000600f414684ff0a162f4200fc037000e189400f808880c700dc003862500c600f40448f2121aa017e22e801e807f001c0108089006e0194007805900c63c9442887f5000600f435c85b10c9219bc318806b1e41002e01b80070042003c02c80631e4a21443fa8853123600f404486b92cd248d42d88f210c62117486a400780c600dc04486b90016001c250803f00be3f9c4618efe80bf00fc00384a10c4a018c01b80890d72028c2038078807f001c250803f006e189416380a3080e0244ac1403f800e03b4250800b0c4a0b140078063006e022435c8fe7200219242728d0b123e0bf442c82d30e5a40fc00140078016003c03180370112016435c80070dd600fc7f38649200201bc813805f0a16000a02fc6250016001c375803f058e101c0488d9e807f07ac0f28236800f018c00580070c4a003c01b808900b20b1c35c805f0146101c396807910a2128c3fa96670c62180401f851f2165017e01b800f00b21ae412c8eff049e29bc42890130fea2de4b338fe2800f00dc003804301460962003c0370112003c02c86b9049e214c48d805f0006028c003405f8112189416386b9080e0fd46ce851f1ca9002e312805f00160c6c00580032a1200da01fc17524f9002e02f800f00b200dc01f824f10a21fd4429891b02ae0b1403180890d7201d425080072cce21b400590a9140e453a005c00f0c4a016401b803f049e21443fa86b90112055c02f8063058a214c48d80750942001c0559667207e1e2404b846f16f2002a04bc2c5026a1a8cab940078c4a1124a3681f5144a001c7ad845d23a501d6312800f207e00dc044805922a20b1c35c807509ca174c25b8d3b2191017e0078059006e00fc12788510fea0b1c35c809b08c2017c04b409b8c4a00dc16380032a12024602284492bf22b6203cc72d10a6246cac184e52a0101d691e84e521a101beb14831f1bea247a031c28f006e0224007862500b21ae4010803d1e4a214c428891b0fea17b403186310b62180433c84a100ea01bc00f8f5080df482c3548b7900de137a03ac089006e0084007862500b23c9435c88510fea00f4b33801f1e39018e01b802100ca003c312805901123c9442887f510aa226442b882d000600f435c80a300c6264c1c981f5005a2de403a845d1dfe3c7418e81db0c0e18bc2a4816080eb092499783cd0a160292016c02d2ad1018e01b86b9001e016404480211e4a214c48d85ed007a08d48db4037806e008401e8f150062022400786b900c65a1c22d830f0b623af2031c00320ba00dc01080631fba076c007803d1e2a00c402c84ff0a16085a031c00f006e018c28693ca80c7028c82e800f006e00f478a808900b21ae422d89391166246c919850f212100de312803700c601d416b406380f2000c23080631e2901e62248625080e3ad441194b4806f00dc78a82c521160244008904c806f422c01b8fdd00f609640ce800f00b21ae403c903116f2287c83c4037806e024e20380a2806f022414790370c92003c16386b9000600dc187851f10810226007908f001e47440448003027a1d1c28591d881231d3409e40898086179400786b923a2115c04490bb1c5e599a044c065080e189404482bb01f5022600786b91eb22de422691a880f311740ce8b6c803f008435c951b10a21fd42f586310b6259a442b880f00ca028c01d8079003e0224a9e808b01a22c22044c6b91bf2599c15d819d234a021e50390b680f30084a8d88510fea17ac01e82bb0d723bfc8118a6f2cce404c5038fe2803f0c7400f80212a3621443fa85eb05761ae403c8a0722c6599c8544079807a1ae48a7916314de3cf2032c03d004201e403280671eb6188c0078a4d23b10196203803d0576008418d800f0d7201942f8800f0d723c94526885123aa29b48d440658be2107c7928a4d10a24754b55806480f3101c01e800f0042542403c84a91f4101e674b831f001e00843779164807b0b1c684803d17fa019c03c8171146501e603c803d17fa000c033800f0112021c89690c525564412043c0870e9604f2044c079007a2ff4001800f224e021c18c92412731021e03c803d17fa000c033800f2d22560a03cc03d17fa000c00780670d720084847909127960c04459891b2466417201ec145007901d6845809308a202c202fc60126e6274202ec50b23ad01662f2805c80a7047c425403d858e342415d800f0d72008401e8059080e4fecb4384a92d1e1cb442887f500a50166001813d0a160bb201ec2bb0042003c35c8059007a017cac1908f061e16c420d405fab06423202cc00f0d72000c1388059211a4754b348647096646e202cc0590bca00ec712885310a2246c3fa96670c6216c4300867926e642ea02cd08f0bbe016448c87f51bf202c202cd08f247a12cc84140539bf2599c032404982562cba010c0211f96) (q (ReplayFast.packedGroup 6 0x5cb0f836d052a51da061c0f1097a030a078c70f002203c407f831a81e30524009870f0022027c07840ff8e1e28b2078c87f1696449c1228ff6813f1c3c51680f101f61bc4a1d86610b92027a07ec0130fd649c2078c0f1002635a407f80fd0fd6035207fc0131ad203c411c80d59fd6449c06a841881fb483c078ca2d01e203ee009818a81e3035c2fc86911ce90386080946081af003c07080d70026168206bc79f001e1c3c2fc829100ce004c14a82cf2a9e1a4ca6193ab0cae1404287814b065e03c406b8b1d0a5e2dc2078c5892d4e135c8d1843f2abd03be1548d3881af57ec06b92272c4a006206bc86504a210f406b899a81db47740fe944081cf084410c40e587b203dc0824001800203fa028c00100a1038e000844281c300040f340df80020b02013c02701bd0376000883081af009c8ad40d380021e82065c00112510306000896e817700040e440b78002167a058c0010a4502b60008ad2815700045bd40a980023522052c00118050286000851e813f009c4c2409d8002536a04dc02712d5025e00094fa812700046db4091804e259a044c02711e5021e00080ee80ff0004164407980022c1a03ac001159501c60008af680df0004574406b80022bd2032c00115d5018e0008aec80c3000456e405f80022bc202ec00115dd01660008af280a7000457d404f80022b22021c001160100fe0008af8801b0c8c006403d8e2e149a01dc06700e100de0038640806b0dec09e402b81e207fc336401f81a2008200ec221076d006e000870f0036027400782c9140e00b4015401b8e1e000415b82ad055e006c04e801e8037003c06482af055a0adc38780130002589401d801d003600dc0168034806f000c56c811d18ba31c401b8c6e80770004387809c806f1f7c941401fa89a00743878013004e188440286590cba007c2fc8339073e05bc5f8401f801e530c089401d8e1e004c3478685003a06b426f401d8e1e003c3349625003a3a94695401d8d22003c064870f0cd2007462e8c7115e61f3426e822b0d360ebc9808d90803b12f456c40198002004c148800f01920064164881f00560074574869d003d0076009802b103e003c00d801d183e2d5407b800f01921a744c6813c803b003c064822d006e1a7400e4037801e0324ae381088057004c40f870f001e0c2200fc00f019219a457d87dd0d8a24ac47f8807159100660008291056e006200ec349003e423486b8f572172029c03f91f2803332e4387800f019219a400c8c5d18e22bcc115869b026a364200cc31b0026101c0518d04802b11cc1b7401180020272005d4012209001e003800f001600dc16282bb00ce1b3c36a8a25002200f41b5801d052e00542bc8595066e00642b785b6803b0314065803a802b001c033800b144a005416380210a76003c14b8011000e00f42fb8bfd00ce002c1628037066e0064b378845074a00745f891590999004600380670016289415d8015058a00dc01f80c500760ce4008802b161e2fc2015c015094200fc00886eb000634e430f8f3c8023001c033800b001e005401f929d039e004482e9167200234e46b08dab0892457cb108960802315e400380670016005401b82c50576289401f80c500760ce4587800700ce002c0078015006e0b1415d8a25007e031401d833900220dac163897f12b605c463680ff005500ee1638c0f185630f457580f704561f54a219381186e15e41694037858a001c2c2804f002a003c16380671cf23f4c09e8c5d17762bcc1b08c4e802b002c0038027001e00dc01d804305760b1436786d500a6032c19b893f052e006442283a50cc64ef4308801500b216044c44059806e00ec0058053066e003c00380cb052e1b543678043058a00642db836b00b2158ca944059801e001c01b8043058a1b3c36a803b0016014c19b80cb052e00642b585b680a70b1415d804306d600dc01d800b144a001c0078bfd058e1ae46178aeb181e30ac4ad8c370af615f461e82d300561f5482e916500c21a7c5394043806e00f601d800717fa002c1468a2506722d0a01bc003142e003c847800700ce000c00586b9212241743c480368017001c00786b90016008401e8067003e010c049800300ca423c82e90910f122fa2021c50d007f003c00180652795002e049800300960b1c003800f0a3e07c4005908f23a21cb442b88b7007e560c7d0844b154646a201fc00f0006001c25086eb00ce49cc77d91d8801707c4163851f0126000c003800f00161284251958b10821bac39680671ea2215c2e391bc8017024c00185e9058e147c02586b9007e191c1fa891d123e22dc42c872d0086002c00140438006001c35c8aa319da2aa201fc007210646dcac193c308963d44551919e8077019c0034037a77e2fa200fc03b00623c52005c1431e29001e00780070016423414b9163003e0bf418e8307204643ec02581f11c65007e005800f052e001c8ea90d7211a0b1c35c801f008637946ac88570942124445b80b9162a408c01f81e903de08dc003800f23aa007c00590d70d7242340218d59052e12846f28857116e124405c82c7162a408c2f58036807f003c00391d5211a17ac3758037a39e2f7c7ab401f800e458c005800f23aa435c324908d0bd61ae4001806f00b9002e00782bb000e475484685eb051e0194010803b049e214c48d800b2372) (ReplayFast.packedGroup 6 0x2ba009c0930166011400d8065008221bc9e38c3b114a24f445080130fbe0f4c0e08cf716ca1254393960f06ae4742020c0930aee30f201ec045278e30ec00d87df00ca02840598449012602d405c401b8142019404985770082012c1e180c91152030441f803d28de06d42b1801a8193024c2bb80410142012c1e187d52c060192060c0b30126028402585770082019411580c10aca006a060c8a3124222a444f883f07861f540da942f24d607843348120811b1d0404640b997b207045eb4045812615dc5b78045012602840328b3110de15d45a640b584560fb4452893d11c620cc2a0817d260e583c061945f080a016c0408627085e182c91240b398760194616820f168502c69538092815b152489340a18af2024e0328093015a30f2049c0b1187602440508c3713b227545a193330a8e05fc00c8c290126200c2b98c348163028460740ad8142303c61b822d01221a74a5589d913aa2d0c3b4801881470f64a308b7711f623dc1ab893d23e1028615b89c2812b3d1c39483d7264623e449088fb127a221441988f70fba151c1bb8edd171a4c6c0f694950dc204e404086291c4e218c430882d126221f40b2870d05be0d5ca3a40858c4e1a646d7406d81a25102034c34b1dba0cd4303823e80173cbc0058010808f04841b7400d8d3a33fa005c07b001a4134224949b11722164023800b1fed011e893807b001a1c3c2248047010a17a4360809500da028c034902f2096102445788b511661fc4498891b14260284827850920ae14d482340a38142112403d93eb0019028617e80c0810b449c03d800d0e1e112482a949b115e1fc404280470d82025428490a500da44c4509911e810b112403d800d0e1e4154a4d88b910b244ecb158047012a442c042963d1f3901a60068407014201a204dc7e701361662050c4070142210202bc2850b5500c63ee935b11fa249c8f388f7111a4a2c48181b5045a0f6434e86e301ee039427d92b314be26b4a418cff00ae181c05380cd0bbe00240184015a71e323404f84872406005464e409d8692024204dc5810ada35343cf8003052d001e00380a28127001c0934091800e0322044c0070b59021e00386ba80f3001c0694077800e032a03ac007031d019e00387c880a3001c30e404d800e4bc2025c00717b901160038b6a8083001c683403d800e33ea00dc0071a01005e3c491628007006c02680450aee005c2b68002802f001c320831b1c1639ba001c01b0096013402280170aee03140019559007a0fcc14782b704064b1cabb877501cd00f600395591fd63cbc7fb9127033a010401e8d86808330ac4ad8b688007112400d80e901d6012c0268045002e15dc00780410b82170c38b92670a2617fc27e803b00a20e441c782fd29ba000c26693eb01b501462bb800f2b1e006c02580170fce334415b80fb021e27fc1c64041800e006c02680450a4d006e028828f0b0a160404e81c5012602e42b681010aee006c287871b0e2e1c4428580671bce1dd4020809b012230c2020c79b0f2a003c2aa80890e72061c071401b800e01442c28581051e02740e28093020215dc00780c52b1e09bc00d8041015a01dc7978ff700f2449c5d9819d00e901de1b88feb0fce0fcc44b954a8083001c2bb800f2b1e01442c28581010e02cc147809d038a024c05c810106720cc4281850d00ee01040514077800e09b491080cb0fce2312028c0070b0a160405c8101051e02c402885030a1a01dc17e80b50c820c6c6e540b58892372a058c5850b0204041478577016a27fc06f8391071a02c415b818d0206142c033847101c5040e4ff8577018a3acc073c0070192303c0328e9f186d01e6003955d1856074c4ad88a917ce2f6c9368078816b021c05a80b3013a071400780df0162040c1a7871b01ce0e3cac787e7127d038e0038b71173e038c9ed8f60820316042c2809d012902260448667197903fe5e2895b17710006705813d000238842c7805281fb03f405580d1041903f602f895b00a503ee4628385112d02e605c808680ff001c76d807e801b000c7978bfd001a142c896400da2524134893874709fe449400688f0814719040518407001e2dc48e791d127ae4a4c050958a817f31f45dd886f18b902be20f854a80331a7407b83d9045a52f407088ad16ee006447b890300fa020494592b3100219240538009015e02fc4dc4009872e042c664800910c502fe07b81b3035e0ba2018c649014e00c404583ff101220348fb884b141602fc1c340f181f2175a077c7af095d036e4208b8a81af0de44ad407580ea2dac5b48b4d056e1b8c5ae40d593c201ba02ac21f00a9030e1bf8734813f001c03f405183e202b200dc2fd0961003e0078012803310ac51d400f8e1e035c00c800f052a1a3c511801a8033004400782950c820062012c05116a9004e3878a2d01f6027c07e80d70d22004c04f870f01fa17e4012871f056e086c061409f8f3e003c38785f90e3e13bc376802500220a441d5850b063603ba012c025013e004c38780c39c160dc48934025813e009417b86f50b86172c17992570026036c07e82910fe6082c29880d4804b005c38780c30942587c01285f90f4d009606184a101ae009400780f12d16159ca6140fd847203f2078c0170e1e030c250961f002203c4265889b063503c600980c30942035c953870f013e)))) (q (q (ReplayFast.packedGroup 6 0x261c4c18091009e15b45a980310b0a2cba01ac091254e2d5401a802f16b6013c4c3898300762cbca18804502fe2d1a01dc09116aa00d4017869d16b652ac2c18b4c806b08b4114804e805f027c01792a7183d00be04f806f005e2ec409e8035002600ec612870305124ca460c856b183900ee5a0802f176200d4009813d03f6160406a4035827a00bc5d880910fba01bc01a8c250b022d0460c80d50a8e069402a80ed1822066c1c29126806b0bf409e802f176201bc1168091008a304c2a78c11012a2d02017cb41027a151c0178065006a16146124035802604f4037822d01221a843d794ab0b063062017c06f01222d0409e822d02de16142c181a5184a306460894ab0ce60e143d583e12301005e63e8091010e4cf400b874e804b02444f6806b00323062008c001089200dc008802501220d2409e802f006a00ec02780a5015900ee0008011004a112401b8091069204f40178035004215dc1078b5b2252009c02483c322c500d6010813d01220d242bb836b006a083c11584e70aea022201ac091009e152419a402f81221f5c2bb82b7103e458cb28836b005e013c021806300de1524394869d08221e1435f402f81221f5c0418b5b16822d141ec96050d3a1ca449283db127a1e0a012c449006e0274224803a802311240088037004a00bc09e809d076500be22480010022009479e80130aee2d6c1e280298af22cba012c025002600042bb8091069204f40148021006a013c5ad822b0e0600ba01ac5490106275c0214029827a02440128013000215dc15b80290a92020c03780430e0605b2014c13d0aee013c5ad85630af215d401e8b2e804b00041b5881f1fd500062248037013a004400095d51ec10006000802d027a02742248091056e02dc70580250106014c014806e80031124016813d013a012c8e28001089200d2025c0210a86023c9e092e106d63fac4a3804907860ed45308041853e2d1a017c0ef005d00b6016809d08920adc01a80911c160094041805300de1a740e14035806e00ea016c09d089200dc013801100023d5a013c041006e0dac0268947026a0d240138d690af2280a013c041006e004409a802d0852012c010803500260dac4a3805f0e7a59d42bc800f004d012e010803500f501060108035002605bc1b5894700be027c03385cf0082015c025871d16e5019e04f816f00be1c3c013835b00f1009e132836505c6009c531405f830a06240138b1c80b71d7c9d692c509c61bfc7e64055845a133a01dc0111ead00ce34d91f48043008463385790042319c2bb8c6d012204f43eb805f1772087c0198c5f015619cc33886d3189a0a0476d8c650ebe4f3c07882d318c2480c18282e1061900ce010857518cd0086019809100be4c8c47d88e300ce04f40108473017a31845a4807301410086636803b18ca024402f932311fa249c47b88cb0042317c36589bb18c2480c60a40218042160c5dc403b804215bc5dc4033804216145dc402180fe073c02d8bf1010a024402f932311fa479c010805518c1008602d8c4d0366024402f932311f24a144cf81570dc630540e780ab0066319403f845917e2231c47d88e3240611cc24784ad080e0084033960d289a14e420f899c80431ad408a80670556592c0108cbd022e00ec03b403380b601fc0e78bf1006602162c08c5e8067277c04880670892017c4f18031182a016c626932311ee23ac9bb84732a3a06cc47e91e711f24a1447d88e3027a1f5c02a8e4900da267c23c8c61006603d409d920107fe01ce20f84332211016e048805f264623f449391e711f24a1447d88e300ce112409e87d713be278c0578683109230546328085036a016c62f80551c9201b44cf8c61006603d4079828b00e626645f0847309c604ec90083ff04da107c884407380661d8c3b381a70c522134423880b0ffa0564045405b8122017c09e80af010a2124632932311fa249c4ef89e30942016c3d5875f0ec61d9c0d383752dc1016e048805f027a02bc042884918ca278c4ef8683182a4c8c47e892723ce23ec442822d00ce11243eb899917c211cc271920318c203e434d84d300e6518c931847d08f6107c02d8629019a13a4166880918c6537c1c48485069630fa03fc09100be019c04f8099189a0a0403f8c65264623e494280b117723a1c06280dc8163024402f8099189a01fc632809f045a4f946368d6701610266048813d0fae017c0598bb903660f5404f859b001e08b4033844913be278c991857f250e23dc47e80cd018e479c05c92631e7a318404c960d0a721d9205cc11b0216064409b89ee8167017c116809101624abc47c89211656161463640b18b06317a057c275027a017c0488281182a024c2a38b4880cf317409e80af00ce00dc8e740af8a922d22050d44d013d024e4bc946080d30674034407b82de004a03cc32f0eea004a032c5a50025012e6c3833900250116a1888f912424a1447b888d0ec20ef441d8f0700464b1429b8012808304440138968807b02443eb821f0e0600f41e280d91e3d00f61e2877b0ce625443c8401b8122304c9ee8c508027004c0588c2a8027024c00d85750025006e00d87df00ca02841f180930aee0b4cb0140138036011405080651876004c5de81c70079004e4548041008a4f1c61d88a7124e234c032801b01660f8c437801319ea01e474e807300f6) (q (ReplayFast.packedGroup 5 0x7c64581c701a21dec6498f0b135607040178c9b0d6a1504393802a803f009c0018021000e04f4012803b0122572445389270fbe21bc0208c7f0d3600cc00f856319050106010813d000e009c0e08c81013e584c061403b8122083c1bf82270fbe2ef45e58bbb038e19cc5df9249045e070405a8c9a804b15d4003401f9146248445083d30ebe023443d40158942104c7634007804e008411380030122001c00f80251952014c5e28a751152229c41088d3124e04f41078c770826005474e926327b200ca012c021011e04f200fc583000d002613a8281256600ba003c0270042089c003849f01224abc48188ab2b7e0082003c0070026009c0108227000602440288c851952014c437809f045e2f144bf81bf075e0a041d48f69188e0b2c6c886ab02f61ebc09f4007804e0084113800301220bf40038051195209f4117400781ae0082001c0270aee16040048013000616147f2802106f202443ef80ff03c604cc06880528007161400480130aee16040138097027a000caa196af0a8e056c2b68053193a03440da81dd107a0adc8f393b5005d000e00180270012019409e8585002615dc2c080910ada001c06c815b178a01845e1933311ee232c365815b178a4ccc47d88e302ce2ed40ab8097224e007c5e083f90b7a1494190830b05fe0d34855401f801e488427f9240800f001c2879020800f002400985d50aee16042b68009004e0194893838d001e00ec6688003027a01d42c28013000e05cc1a1850d004a007c5de8c850772365a01dd2a32041009662986fd18a9007e2bb800f085a183c2e485d10eda026a005c025190900262c2800b027a15dc03a8581004e025c048801f0a8e4ccc0d288f711fa240c8f382b7005e1a74012800900c2018c2a7805d0ada00ec01f815f00e10026048869d07b24a2c04980f714be2ddc4008241014e01b407080cf199226cc03e88630d0600243fe81b7176d00964f88024803f15dc5e280030aee014c2c0801f1909002e2c280210aee16040138091027a3f941bf80410016011c02989fd178a572403e808101a20fac84288a5115207f407b80f3053e221441f899f00d2311a023c08f004101062bb85811fca009c2c2838f004204f41bf8577013e023c07e90850ee20b844a5403b93965a6201ac2b7005d00660488061136626bc00c4027804e00ec15b8034807b0adc014c17f005d009e01e802100522d544ad836b004e251c7f58b2f07860ed40208b5a807b008401493a116a900a6953857716b6008401d870f005215f4597856516a6011c8344029804215dc5ad804f01222d344378028807700445a54035a54e11240178b55006a) (ReplayFast.packedGroup 4 0xb540858921054a05e4011401b81ee0f644fe80970122007c62a8fbf000a049440d801b021500161de80f70d3a0f643e8807d004221d44488951000a0a94011d23b04ed008641f81830322008a00fc0f701221a7404b884904ea006c01c400981ee00544fc89fd004e025c04881b5035e06c40d98c9d18aa21240048875251620844918123024a520c06681d500fa1fbc427951b20b9006e0bd817d0036311a00ec2b7000d006ea088c94801b11240488045006a50c447e892723ce23dc94587d10d3a00344d68a5f01ee4acca4182a50bbe181ca53886910ba1fd4664863306ee1ca42a380a2802f009c00a8097000e024400b8c8500d627b44f89431008a0adc014801a802f02443e88673000e00540138097002e024402982b7137a00ba00bd3b7006900460dc802e8003001c9538027012e004400380030002024463b805918fa2eec4f389e92862011401e8c4e80230054008802d00b1004600a8037000604f47058011002e31da00ad2a7000f007c003801100b1001e04f801f0006009c09e80070af200841bf8227012256fc4518921008602a4030801500d60074595803f1db6017200fc01f0af2001a00fc091004e04f4010820f0006009400f80bf18dd007e01380030042001c09e802500760244ae488a910422294471837f0fbe))) (q (ReplayFast.packedGroup 3 0x112400382b7005e1b8c0188c8b0ad6328a002c027002a025c0038091002e00140299431008a23e402e92850012004c2ac856b007d00262a78063034a04f2002c01701221f440e78027002a025c0008007000600344fe801d005e1a7407b8009003632743af800518aa007c8d0854f188e0cf409e401f8122025c4fe875f000a03dc34e83d913f21f44224876b018e033400f80211072248c4a481df0d8e520c962923b032e180c33587410db635da010c0f70d3a0f6494588eb02164acc2a981770ca60ba200fc09701220494715881b103a055c475892100b5001607b869d07b21f441de8005024a206c40e928b111a) (q (ReplayFast.packedGroup 2 0x74017869d2956160c0054001800a009c0038001000604f42a380910fa202ec47e8927056e024401789bb0031001600a8027000e000c0008bc500a6025c0078091056e160c0088c848007000c0038015001e32a40488043006a4c8c47b928b1d3e099c95940018006001400a8043012232a45088a150002) (ReplayFast.packedGroup 0 0x122009c00a80970006001409e85470002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35751 : (runProg 6 (evenMask 217) (s35751,get4 s35751 0) p35751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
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
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  intro h20 h40 h76 h82 h84 h86 h88 h94 h104 h106 h108 h110 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35751 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3328,(R (R (R Z7121 u40 40) u94 94) u104 104),(R u1 Z3 1)⟩,⟨(R u15 Z741 15),(R (R Z4241 u20 20) u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5163 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2594,(R Z6126 u94 94),Z2594,Z2594⟩⟩,⟨⟨Z152,Z3566,(R Z7264 u82 82),Z152⟩,⟨(R u86 Z1051 86),(R Z4584 u124 124),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1894,(R (R Z5279 u20 20) u84 84),Z1894,Z1894⟩,⟨(R u86 Z2783 86),(R Z6511 u94 94),(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u15 Z318 15),Z3763,(R Z7633 u94 94),(R u15 Z318 15)⟩,⟨Z1290,(R (R Z4783 u20 20) u84 84),Z1290,Z1290⟩,⟨(R u110 (R u106 Z2168 106) 110),Z5578,(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨Z2966,(R Z6743 u108 108),Z2966,Z2966⟩⟩,⟨⟨(R u15 Z530 15),(R Z4052 u76 76),Z7742,(R u15 Z530 15)⟩,⟨(R Z1416 u20 20),(R Z5008 u76 76),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u110 (R u106 Z2391 106) 110),(R Z5816 u124 124),(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨Z3182,(R (R (R Z6910 u40 40) u82 82) u104 104),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3397,(R (R (R Z7153 u40 40) u104 104) u108 108),(R u65 Z26 65)⟩,⟨(R u15 Z761 15),Z4356,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1770,(R (R Z5219 u20 20) u84 84),Z1770,Z1770⟩,⟨(R u113 Z2636 113),(R Z6194 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z194,Z3614,(R (R Z7336 u40 40) u104 104),Z194⟩,⟨(R Z1151 u24 24),Z4676,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1924,(R (R (R Z5305 u20 20) u84 84) u124 124),Z1924,Z1924⟩,⟨(R u63 Z2824 63),Z6566,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3823,(R (R Z7660 u40 40) u104 104),(R (R Z376 u24 24) u40 40)⟩,⟨Z1307,Z4889,Z1307,Z1307⟩,⟨Z2204,(R Z5678 u124 124),Z2204,Z2204⟩,⟨Z3018,(R (R Z6786 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z585,(R Z4106 u76 76),Z7774,Z585⟩,⟨Z1471,(R Z5035 u76 76),Z1471,Z1471⟩,⟨(R Z2477 u46 46),Z5879,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R Z3225 u94 94),(R Z6983 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3458,(R (R (R Z7220 u40 40) u82 82) u104 104),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4456,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1813,(R (R Z5237 u20 20) u84 84),Z1813,Z1813⟩,⟨(R (R Z2698 u84 84) u124 124),Z6310,(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z239 65),Z3649,Z7424,(R u65 Z239 65)⟩,⟨(R u88 Z1218 88),Z4726,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z1969,Z5477,Z1969,Z1969⟩,⟨(R Z2881 u24 24),(R (R Z6643 u40 40) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z426 1),Z3863,(R (R (R Z7690 u40 40) u94 94) u104 104),(R u1 Z426 1)⟩,⟨Z1350,(R (R (R Z4922 u20 20) u76 76) u84 84),Z1350,Z1350⟩,⟨Z2252,Z5724,Z2252,Z2252⟩,⟨Z3073,(R Z6837 u94 94),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z648 79),Z4154,Z7807,(R u79 Z648 79)⟩,⟨Z1513,(R (R Z5067 u20 20) u84 84),Z1513,Z1513⟩,⟨(R u113 Z2526 113),Z5998,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3256 127),(R Z7011 u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3503,(R (R (R Z7243 u82 82) u94 94) u108 108),(R u1 Z103 1)⟩,⟨(R Z940 u20 20),Z4524,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1848,(R (R Z5260 u20 20) u84 84),Z1848,Z1848⟩,⟨(R u113 Z2743 113),Z6442,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u86 Z283 86),Z3716,Z7576,(R u86 Z283 86)⟩,⟨Z1262,Z4757,Z1262,Z1262⟩,⟨Z2029,Z5533,Z2029,Z2029⟩,⟨(R u49 Z2921 49),(R Z6714 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z482 u42 42),Z3886,(R (R (R (R Z7713 u40 40) u94 94) u104 104) u108 108),(R Z482 u42 42)⟩,⟨Z1388,(R Z4968 u76 76),Z1388,Z1388⟩,⟨Z2347,(R Z5759 u124 124),Z2347,Z2347⟩,⟨(R u63 Z3128 63),(R Z6875 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z695 u46 46),(R (R Z4210 u20 20) u84 84),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5127,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2543 49),(R Z6058 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3274 63),(R (R Z7048 u82 82) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3351,Z7129,(R u1 Z9 1)⟩,⟨(R u79 Z745 79),(R (R (R Z4245 u20 20) u84 84) u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1733 u42 42),(R Z5188 u124 124),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2607 49),(R (R Z6143 u40 40) u104 104),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3579,(R (R (R Z7272 u40 40) u82 82) u104 104),(R Z164 u20 20)⟩,⟨(R u86 Z1058 86),Z4600,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1900,(R (R (R Z5283 u20 20) u84 84) u124 124),Z1900,Z1900⟩,⟨(R u86 Z2794 86),(R Z6530 u94 94),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u79 Z334 79),Z3769,(R Z7640 u94 94),(R u79 Z334 79)⟩,⟨Z1294,Z4825,Z1294,Z1294⟩,⟨(R u106 Z2172 106),Z5587,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z2988 u42 42),(R Z6749 u82 82),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4064 u76 76),(R (R Z7751 u40 40) u104 104),(R u79 Z555 79)⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z5015 u76 76),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u110 Z2398 110),Z5827,(R u110 Z2398 110),(R u110 Z2398 110)⟩,⟨Z3195,(R Z6915 u82 82),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3413,(R Z7158 u108 108),(R u65 Z30 65)⟩,⟨(R u15 Z765 15),Z4388,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1785,(R (R Z5223 u20 20) u84 84),Z1785,Z1785⟩,⟨Z2658,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z201 1),Z3618,(R (R (R Z7346 u40 40) u94 94) u104 104),(R u1 Z201 1)⟩,⟨(R u88 Z1158 88),(R Z4686 u124 124),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1943,(R (R Z5309 u20 20) u84 84),Z1943,Z1943⟩,⟨(R u127 Z2840 127),Z6590,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u88 Z382 88),Z3830,(R (R Z7670 u40 40) u104 104),(R u88 Z382 88)⟩,⟨Z1318,(R Z4896 u124 124),Z1318,Z1318⟩,⟨Z2230,Z5704,Z2230,Z2230⟩,⟨(R u63 Z3025 63),(R (R Z6811 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z590,(R (R Z4114 u76 76) u124 124),(R (R Z7780 u40 40) u104 104),Z590⟩,⟨(R Z1494 u94 94),(R Z5051 u76 76),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2509 49),Z5951,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3237 63),(R Z6989 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3464,(R Z7228 u82 82),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4468,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1818,(R (R Z5244 u20 20) u84 84),Z1818,Z1818⟩,⟨(R u49 Z2707 49),(R Z6330 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z251,Z3677,(R (R (R Z7437 u40 40) u94 94) u104 104),Z251⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R (R Z4734 u20 20) u76 76) u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z1989,Z5510,Z1989,Z1989⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6651 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z440 65),Z3873,(R Z7695 u94 94),(R u65 Z440 65)⟩,⟨Z1364,(R (R (R Z4926 u20 20) u76 76) u84 84),Z1364,Z1364⟩,⟨Z2262,Z5739,Z2262,Z2262⟩,⟨Z3086,(R (R Z6849 u40 40) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z659 79),Z4174,(R (R Z7820 u40 40) u104 104),(R u79 Z659 79)⟩,⟨(R Z1522 u22 22),(R (R (R Z5071 u20 20) u84 84) u124 124),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2530 113),Z6007,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3261 127),(R (R Z7020 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3519,(R Z7248 u82 82),(R u65 Z116 65)⟩,⟨Z962,Z4538,Z962,Z962⟩,⟨(R (R Z1866 u104 104) u108 108),(R (R Z5265 u20 20) u84 84),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2753,Z6462,Z2753,Z2753⟩⟩,⟨⟨(R u86 Z290 86),Z3729,(R (R (R Z7581 u40 40) u94 94) u104 104),(R u86 Z290 86)⟩,⟨Z1268,(R (R Z4769 u20 20) u84 84),Z1268,Z1268⟩,⟨Z2102,(R Z5540 u124 124),Z2102,Z2102⟩,⟨(R u49 Z2932 49),(R (R Z6724 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z491,Z3996,(R (R Z7724 u94 94) u108 108),Z491⟩,⟨Z1393,(R Z4975 u76 76),Z1393,Z1393⟩,⟨(R u110 Z2378 110),Z5783,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u63 Z3140 63),Z6889,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u110 Z706 110),(R (R Z4215 u20 20) u84 84),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1629,(R Z5136 u124 124),Z1629,Z1629⟩,⟨(R u49 Z2547 49),(R (R Z6074 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3298 127),(R Z7096 u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3359,Z7137,(R u1 Z18 1)⟩,⟨(R u79 Z750 79),(R (R Z4249 u20 20) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1737 u42 42),(R (R Z5209 u20 20) u84 84),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2621 113),Z6158,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z174,Z3595,(R (R (R Z7277 u40 40) u82 82) u104 104),Z174⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4612,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z1912,(R (R (R Z5290 u20 20) u84 84) u124 124),Z1912,Z1912⟩,⟨(R u86 Z2799 86),(R (R Z6542 u40 40) u104 104),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u79 Z343 79),Z3793,(R (R Z7645 u40 40) u104 104),(R u79 Z343 79)⟩,⟨Z1298,Z4853,Z1298,Z1298⟩,⟨(R u106 Z2182 106),Z5653,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u106 Z2997 106),(R Z6754 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z567,(R Z4080 u76 76),Z7756,Z567⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R Z5023 u76 76),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5857,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3203 u46 46),Z6959,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3432,(R (R (R Z7181 u40 40) u82 82) u104 104),(R u1 Z36 1)⟩,⟨(R u79 Z786 79),Z4406,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1789,(R (R Z5227 u20 20) u84 84),Z1789,Z1789⟩,⟨(R Z2670 u20 20),(R (R Z6215 u82 82) u108 108),(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u1 Z213 1),Z3633,(R (R Z7363 u40 40) u104 104),(R u1 Z213 1)⟩,⟨(R u88 Z1165 88),Z4700,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R Z1950 u40 40) u46 46),Z5419,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u127 Z2849 127),(R (R Z6603 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u88 Z396 88),Z3847,Z7676,(R u88 Z396 88)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z4907 u76 76),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R Z2238 u108 108),Z5714,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3037 63),(R Z6824 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4122 u20 20) u84 84),(R Z7788 u108 108),(R u15 Z620 15)⟩,⟨Z1499,(R (R Z5058 u20 20) u84 84),Z1499,Z1499⟩,⟨(R u49 Z2514 49),(R Z5962 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3247 63),Z6995,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3489,(R (R Z7233 u82 82) u108 108),(R Z87 u82 82)⟩,⟨(R Z888 u20 20),Z4492,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1826,(R (R Z5249 u20 20) u84 84),Z1826,Z1826⟩,⟨(R u49 Z2718 49),(R Z6406 u94 94),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z262,Z3684,(R (R Z7461 u40 40) u104 104),Z262⟩,⟨Z1242,(R Z4742 u76 76),Z1242,Z1242⟩,⟨(R Z2001 u40 40),Z5520,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u88 Z2898 88),Z6669,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u65 Z450 65),Z3878,(R (R Z7700 u94 94) u108 108),(R u65 Z450 65)⟩,⟨Z1371,(R (R (R Z4931 u20 20) u76 76) u84 84),Z1371,Z1371⟩,⟨(R Z2318 u46 46),(R Z5748 u124 124),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3093,(R (R Z6856 u40 40) u104 104),Z3093,Z3093⟩⟩,⟨⟨Z676,Z4186,(R (R (R Z7825 u40 40) u104 104) u108 108),Z676⟩,⟨Z1553,Z5103,Z1553,Z1553⟩,⟨(R u113 Z2534 113),Z6019,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3266 63),(R Z7029 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3536,(R (R Z7252 u82 82) u108 108),(R u65 Z127 65)⟩,⟨(R Z967 u84 84),(R Z4546 u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z5269 u20 20) u84 84),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2764,(R Z6474 u108 108),Z2764,Z2764⟩⟩,⟨⟨Z300,Z3739,(R (R Z7590 u40 40) u104 104),Z300⟩,⟨Z1280,(R (R Z4773 u20 20) u84 84),Z1280,Z1280⟩,⟨(R Z2108 u42 42),Z5547,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2947 113),Z6733,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u106 Z505 106),Z4008,(R Z7731 u94 94),(R u106 Z505 106)⟩,⟨Z1398,(R Z4980 u76 76),Z1398,Z1398⟩,⟨(R u110 Z2383 110),(R Z5794 u124 124),(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨(R u127 Z3154 127),Z6895,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u110 Z715 110),(R (R Z4219 u20 20) u84 84),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u88 Z1650 88),Z5144,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2551 49),(R Z6082 u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3318,(R Z7102 u108 108),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3380,(R (R Z7145 u40 40) u104 104),(R u65 Z22 65)⟩,⟨(R u79 Z757 79),Z4320,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u106 Z1756 106),(R (R Z5213 u20 20) u84 84),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2632 113),(R Z6182 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3602,(R (R Z7285 u82 82) u108 108),(R Z190 u84 84)⟩,⟨Z1129,Z4628,Z1129,Z1129⟩,⟨Z1919,(R (R (R Z5301 u20 20) u84 84) u124 124),Z1919,Z1919⟩,⟨(R u63 Z2811 63),Z6547,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z353,Z3811,Z7650,Z353⟩,⟨Z1303,(R Z4866 u124 124),Z1303,Z1303⟩,⟨Z2192,(R Z5661 u124 124),Z2192,Z2192⟩,⟨Z3009,(R Z6761 u82 82),Z3009,Z3009⟩⟩,⟨⟨Z577,(R Z4092 u76 76),(R Z7761 u108 108),Z577⟩,⟨Z1456,(R Z5030 u76 76),Z1456,Z1456⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5869 u124 124),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3214,(R (R Z6975 u40 40) u104 104),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3451,(R (R Z7197 u82 82) u108 108),(R u1 Z40 1)⟩,⟨(R u79 Z794 79),Z4426,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1799,(R (R Z5232 u20 20) u84 84),Z1799,Z1799⟩,⟨(R Z2694 u124 124),(R Z6230 u82 82),(R Z2694 u124 124),(R Z2694 u124 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3641,(R (R Z7380 u40 40) u104 104),(R u65 Z227 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4716 u124 124),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u110 Z1958 110),Z5445,(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨Z2859,(R (R (R Z6634 u40 40) u104 104) u108 108),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z414 1),Z3855,Z7685,(R u1 Z414 1)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z4913 u76 76),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2248,Z5719,Z2248,Z2248⟩,⟨(R u127 Z3061 127),(R Z6830 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4142,(R (R Z7800 u40 40) u104 104),(R u15 Z634 15)⟩,⟨Z1506,(R (R Z5062 u20 20) u84 84),Z1506,Z1506⟩,⟨(R u49 Z2520 49),Z5982,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3252 127),Z7007,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3496,(R (R Z7238 u82 82) u94 94),(R u1 Z91 1)⟩,⟨Z935,(R Z4508 u124 124),Z935,Z935⟩,⟨Z1833,(R (R (R Z5256 u20 20) u84 84) u124 124),Z1833,Z1833⟩,⟨(R u113 Z2732 113),(R (R Z6423 u40 40) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3699,(R (R Z7473 u40 40) u104 104),(R Z272 u22 22)⟩,⟨Z1256,(R (R Z4749 u76 76) u124 124),Z1256,Z1256⟩,⟨(R Z2024 u104 104),Z5526,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2912,Z6702,Z2912,Z2912⟩⟩,⟨⟨Z460,Z3882,(R Z7706 u94 94),Z460⟩,⟨Z1381,(R (R (R (R Z4935 u20 20) u76 76) u84 84) u124 124),Z1381,Z1381⟩,⟨(R u110 Z2328 110),Z5755,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3097,(R (R Z6867 u40 40) u104 104),Z3097,Z3097⟩⟩,⟨⟨Z683,(R (R Z4199 u20 20) u84 84),(R (R Z7832 u40 40) u104 104),Z683⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5109,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2538 113),Z6031,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3270 63),(R Z7043 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z139,Z3553,(R (R (R Z7258 u40 40) u82 82) u104 104),Z139⟩,⟨(R Z1044 u22 22),Z4568,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1880,(R (R Z5274 u20 20) u84 84),Z1880,Z1880⟩,⟨(R Z2776 u22 22),(R Z6497 u94 94),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u15 Z309 15),Z3759,(R (R (R Z7613 u40 40) u104 104) u108 108),(R u15 Z309 15)⟩,⟨Z1286,(R (R Z4779 u20 20) u84 84),Z1286,Z1286⟩,⟨(R u106 Z2116 106),Z5555,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2956 113),Z6738,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z517 15),Z4028,(R Z7736 u108 108),(R u15 Z517 15)⟩,⟨Z1406,(R Z5001 u76 76),Z1406,Z1406⟩,⟨(R u110 (R u106 Z2387 106) 110),(R Z5812 u124 124),(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨(R u127 Z3165 127),(R (R Z6906 u82 82) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4237 u20 20) u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5153,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2572 113),(R Z6102 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3323,(R Z7113 u108 108),Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3335,(R (R Z7123 u94 94) u108 108),(R u1 Z4 1)⟩,⟨(R u79 Z742 79),(R (R Z4242 u20 20) u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5164,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2596 49),Z6130,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨Z159,Z3572,(R (R (R Z7265 u40 40) u82 82) u104 104),Z159⟩,⟨(R u86 Z1052 86),Z4588,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z1896,(R (R Z5280 u20 20) u84 84),Z1896,Z1896⟩,⟨(R u86 Z2788 86),(R (R Z6514 u94 94) u108 108),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u15 Z320 15),Z3764,(R Z7635 u94 94),(R u15 Z320 15)⟩,⟨Z1291,Z4815,Z1291,Z1291⟩,⟨(R u110 (R u106 Z2169 106) 110),Z5581,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨Z2978,Z6745,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4053 u20 20) u76 76) u84 84),(R Z7743 u108 108),(R u15 Z531 15)⟩,⟨(R Z1418 u20 20),(R (R Z5010 u76 76) u124 124),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u110 (R u106 Z2392 106) 110),Z5823,(R u110 (R u106 Z2392 106) 110),(R u110 (R u106 Z2392 106) 110)⟩,⟨Z3184,(R Z6911 u82 82),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3399,(R (R Z7155 u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R u15 Z762 15),(R Z4364 u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1773,(R (R (R Z5220 u20 20) u84 84) u124 124),Z1773,Z1773⟩,⟨Z2645,(R Z6198 u82 82),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z195 1),Z3615,(R Z7338 u108 108),(R u1 Z195 1)⟩,⟨(R Z1153 u24 24),Z4678,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1930,(R (R Z5306 u20 20) u84 84),Z1930,Z1930⟩,⟨(R u63 Z2826 63),Z6570,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3826,(R Z7662 u108 108),(R (R Z377 u24 24) u40 40)⟩,⟨Z1308,Z4890,Z1308,Z1308⟩,⟨Z2212,Z5679,Z2212,Z2212⟩,⟨(R u63 Z3019 63),(R Z6788 u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z586,(R Z4108 u76 76),Z7775,Z586⟩,⟨Z1490,(R Z5043 u76 76),Z1490,Z1490⟩,⟨(R (R Z2478 u40 40) u46 46),(R Z5887 u82 82),(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u63 Z3232 63),(R (R (R Z6985 u40 40) u94 94) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3460,(R (R Z7222 u82 82) u108 108),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4458,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1814,(R (R Z5238 u20 20) u84 84),Z1814,Z1814⟩,⟨(R (R Z2699 u84 84) u124 124),Z6314,(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩⟩,⟨⟨Z244,Z3651,(R (R Z7427 u40 40) u104 104),Z244⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4728,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u110 Z1970 110),Z5480,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6646 u40 40) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z429,Z3864,(R Z7691 u94 94),Z429⟩,⟨Z1355,(R (R (R Z4923 u20 20) u76 76) u84 84),Z1355,Z1355⟩,⟨Z2259,Z5726,Z2259,Z2259⟩,⟨Z3075,Z6839,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z656 79),Z4156,(R Z7810 u108 108),(R u79 Z656 79)⟩,⟨Z1516,(R (R Z5068 u20 20) u84 84),Z1516,Z1516⟩,⟨(R u113 Z2527 113),(R (R Z6002 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3257 127),(R (R Z7016 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3505,(R (R Z7245 u82 82) u94 94),(R u1 Z104 1)⟩,⟨(R Z941 u20 20),Z4530,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1854,(R (R Z5262 u20 20) u84 84),Z1854,Z1854⟩,⟨(R u113 Z2744 113),Z6446,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3719,Z7577,(R u86 Z285 86)⟩,⟨Z1264,Z4762,Z1264,Z1264⟩,⟨Z2083,Z5534,Z2083,Z2083⟩,⟨(R u49 Z2926 49),Z6719,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z483 u42 42),(R Z3976 u76 76),(R (R (R Z7715 u40 40) u94 94) u104 104),(R Z483 u42 42)⟩,⟨Z1389,(R Z4969 u76 76),Z1389,Z1389⟩,⟨(R u110 (R u106 Z2375 106) 110),Z5760,(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨(R u63 Z3136 63),(R Z6876 u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z697 u46 46),(R (R Z4211 u20 20) u84 84),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1606,Z5128,Z1606,Z1606⟩,⟨(R u49 Z2544 49),(R Z6059 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3292 127),(R (R Z7061 u40 40) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3352,(R (R Z7130 u40 40) u104 104),(R u1 Z12 1)⟩,⟨(R u79 Z747 79),(R (R (R Z4246 u20 20) u84 84) u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1734 u42 42),Z5189,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2608 49),Z6146,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3585,(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),(R Z165 u20 20)⟩,⟨(R u86 Z1059 86),Z4604,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z1901,(R (R Z5284 u20 20) u84 84),Z1901,Z1901⟩,⟨(R u86 Z2795 86),Z6534,(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨(R u79 Z335 79),Z3771,(R Z7641 u94 94),(R u79 Z335 79)⟩,⟨Z1295,Z4827,Z1295,Z1295⟩,⟨(R u110 (R u106 Z2179 106) 110),Z5589,(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨(R Z2989 u42 42),(R Z6751 u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4068 u76 76),(R (R Z7752 u40 40) u104 104),(R u79 Z556 79)⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z5017 u76 76),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5830 u124 124),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3198 u46 46),(R Z6916 u82 82),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3417,(R Z7165 u108 108),(R u65 Z32 65)⟩,⟨(R u15 Z766 15),Z4392,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1786,(R (R Z5224 u20 20) u84 84),Z1786,Z1786⟩,⟨Z2664,(R Z6210 u82 82),Z2664,Z2664⟩⟩,⟨⟨(R u1 Z206 1),Z3619,(R (R Z7348 u94 94) u108 108),(R u1 Z206 1)⟩,⟨(R u88 Z1159 88),(R Z4688 u124 124),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R (R Z5310 u20 20) u84 84) u124 124),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u127 Z2841 127),Z6591,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u88 Z385 88),Z3831,(R (R Z7671 u40 40) u104 104),(R u88 Z385 88)⟩,⟨Z1324,(R Z4899 u124 124),Z1324,Z1324⟩,⟨Z2235,(R Z5707 u124 124),Z2235,Z2235⟩,⟨(R u63 Z3031 63),(R Z6818 u94 94),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z591,(R (R Z4116 u76 76) u124 124),(R (R Z7781 u40 40) u104 104),Z591⟩,⟨(R Z1495 u94 94),(R (R Z5052 u76 76) u124 124),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2510 49),Z5954,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3238 63),Z6992,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3465,(R Z7229 u82 82),(R u65 Z66 65)⟩,⟨(R (R Z885 u20 20) u22 22),Z4470,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1820,(R (R (R Z5245 u20 20) u84 84) u124 124),Z1820,Z1820⟩,⟨(R u49 Z2712 49),Z6338,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z256,Z3680,Z7445,Z256⟩,⟨Z1235,(R Z4737 u76 76),Z1235,Z1235⟩,⟨Z1990,Z5511,Z1990,Z1990⟩,⟨Z2886,(R Z6654 u108 108),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z446 65),Z3874,(R Z7696 u94 94),(R u65 Z446 65)⟩,⟨Z1366,(R (R (R Z4927 u20 20) u76 76) u84 84),Z1366,Z1366⟩,⟨(R Z2264 u42 42),(R Z5741 u124 124),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3087,Z6850,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z660 79),Z4176,(R (R Z7821 u40 40) u104 104),(R u79 Z660 79)⟩,⟨(R Z1524 u22 22),(R (R Z5072 u20 20) u84 84),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u113 Z2531 113),(R Z6009 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3263 127),(R (R Z7021 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3521,(R Z7249 u82 82),(R u65 Z117 65)⟩,⟨(R Z964 u84 84),Z4540,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1867 u104 104),(R (R (R Z5266 u20 20) u84 84) u124 124),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2755,(R (R Z6466 u40 40) u104 104),Z2755,Z2755⟩⟩,⟨⟨(R u86 Z292 86),Z3733,(R (R Z7583 u94 94) u108 108),(R u86 Z292 86)⟩,⟨Z1271,(R (R Z4770 u20 20) u84 84),Z1271,Z1271⟩,⟨(R Z2104 u42 42),Z5541,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2940 113),(R Z6726 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u106 Z495 106),Z4000,(R (R Z7725 u94 94) u108 108),(R u106 Z495 106)⟩,⟨Z1394,(R Z4976 u76 76),Z1394,Z1394⟩,⟨(R u110 (R u106 Z2379 106) 110),(R Z5784 u124 124),(R u110 (R u106 Z2379 106) 110),(R u110 (R u106 Z2379 106) 110)⟩,⟨(R u127 Z3151 127),Z6891,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z708,(R (R Z4216 u20 20) u84 84),Z708,Z708⟩,⟨(R Z1630 u24 24),Z5137,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2548 49),(R (R Z6075 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3300 127),Z7098,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3372,(R (R Z7138 u40 40) u104 104),(R u65 Z19 65)⟩,⟨(R u79 Z751 79),(R (R Z4250 u20 20) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 Z1749 106),(R (R Z5210 u20 20) u84 84),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2622 113),Z6162,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z180,Z3596,(R (R Z7278 u82 82) u108 108),Z180⟩,⟨(R u86 Z1112 86),(R Z4616 u124 124),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z1913,(R (R Z5291 u20 20) u84 84),Z1913,Z1913⟩,⟨Z2800,(R (R Z6543 u40 40) u104 104),Z2800,Z2800⟩⟩,⟨⟨(R u79 Z344 79),Z3794,Z7646,(R u79 Z344 79)⟩,⟨Z1299,(R Z4857 u124 124),Z1299,Z1299⟩,⟨(R (R u106 Z2186 106) u108 108),Z5654,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z2998,(R Z6755 u82 82),Z2998,Z2998⟩⟩,⟨⟨Z568,(R Z4084 u76 76),Z7757,Z568⟩,⟨Z1447,(R Z5025 u76 76),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5858 u124 124),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3208,Z6961,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3434,(R (R Z7191 u82 82) u94 94),(R u1 Z37 1)⟩,⟨(R u79 Z787 79),Z4408,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1796,(R (R Z5229 u20 20) u84 84),Z1796,Z1796⟩,⟨(R Z2671 u20 20),(R Z6222 u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u65 Z221 65),Z3635,(R (R Z7370 u40 40) u104 104),(R u65 Z221 65)⟩,⟨Z1168,(R Z4704 u124 124),Z1168,Z1168⟩,⟨(R u110 Z1955 110),Z5420,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u127 Z2850 127),Z6618,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z401 u104 104),Z3848,(R Z7679 u108 108),(R Z401 u104 104)⟩,⟨(R Z1337 u94 94),(R Z4909 u76 76),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R Z2240 u108 108),(R Z5715 u124 124),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3042,Z6826,Z3042,Z3042⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4123 u20 20) u84 84),Z7794,(R u15 Z621 15)⟩,⟨Z1501,(R (R Z5059 u20 20) u84 84),Z1501,Z1501⟩,⟨(R u49 Z2515 49),(R Z5963 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3248 127),(R Z6996 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z88,Z3491,(R Z7235 u82 82),Z88⟩,⟨(R Z889 u22 22),Z4498,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1827,(R (R Z5252 u20 20) u84 84),Z1827,Z1827⟩,⟨(R u49 Z2719 49),Z6410,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3686,Z7467,(R Z268 u22 22)⟩,⟨Z1248,(R Z4745 u76 76),Z1248,Z1248⟩,⟨(R Z2002 u40 40),Z5521,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u88 Z2900 88),Z6670,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z452 65),Z3879,(R Z7702 u94 94),(R u65 Z452 65)⟩,⟨Z1375,(R (R (R Z4932 u20 20) u76 76) u84 84),Z1375,Z1375⟩,⟨(R Z2319 u46 46),Z5749,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3094,(R (R Z6863 u40 40) u104 104),Z3094,Z3094⟩⟩,⟨⟨Z677,(R (R Z4194 u20 20) u84 84),(R (R (R Z7826 u40 40) u104 104) u108 108),Z677⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5104,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2535 113),Z6022,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3267 63),Z7034,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3540,(R Z7254 u82 82),(R u65 Z128 65)⟩,⟨Z969,(R Z4548 u124 124),Z969,Z969⟩,⟨Z1871,(R (R Z5271 u20 20) u84 84),Z1871,Z1871⟩,⟨Z2767,Z6482,Z2767,Z2767⟩⟩,⟨⟨(R u15 Z302 15),Z3741,(R Z7592 u108 108),(R u15 Z302 15)⟩,⟨Z1282,(R (R Z4774 u20 20) u84 84),Z1282,Z1282⟩,⟨(R u106 Z2110 106),Z5550,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2952 113),Z6735,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z506 u76 76),Z4014,Z7733,(R Z506 u76 76)⟩,⟨Z1400,(R Z4981 u76 76),Z1400,Z1400⟩,⟨(R u110 Z2384 110),Z5803,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u127 Z3162 127),(R Z6896 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4222 u20 20) u84 84),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1655 u94 94),(R Z5146 u124 124),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2568 113),(R Z6083 u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3319,(R Z7107 u94 94),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3392,Z7146,(R u65 Z23 65)⟩,⟨Z758,Z4328,Z758,Z758⟩,⟨(R u106 Z1758 106),(R (R Z5214 u20 20) u84 84),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2633 113),(R Z6186 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3603,(R Z7290 u82 82),(R (R Z191 u76 76) u84 84)⟩,⟨Z1141,Z4636,Z1141,Z1141⟩,⟨Z1920,(R (R Z5302 u20 20) u84 84),Z1920,Z1920⟩,⟨(R u63 Z2814 63),(R Z6550 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z354,Z3813,Z7651,Z354⟩,⟨Z1304,Z4870,Z1304,Z1304⟩,⟨Z2193,Z5671,Z2193,Z2193⟩,⟨(R u106 Z3010 106),(R Z6762 u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z579,(R Z4098 u76 76),Z7766,Z579⟩,⟨Z1464,(R Z5031 u76 76),Z1464,Z1464⟩,⟨Z2454,Z5870,Z2454,Z2454⟩,⟨(R u110 Z3215 110),(R Z6977 u108 108),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3452,(R Z7215 u82 82),(R u1 Z41 1)⟩,⟨(R Z810 u76 76),Z4428,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1800,(R (R (R Z5233 u20 20) u84 84) u124 124),Z1800,Z1800⟩,⟨(R (R Z2695 u84 84) u124 124),(R (R Z6266 u40 40) u104 104),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3642,(R (R Z7381 u40 40) u104 104),(R u65 Z233 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4720,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u110 Z1959 110),Z5458,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2860,(R (R (R Z6635 u40 40) u104 104) u108 108),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z415 1),Z3858,Z7687,(R u1 Z415 1)⟩,⟨Z1341,(R Z4917 u76 76),Z1341,Z1341⟩,⟨Z2249,Z5721,Z2249,Z2249⟩,⟨(R u127 Z3062 127),(R Z6831 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4146,(R (R Z7801 u40 40) u104 104),(R u79 Z645 79)⟩,⟨Z1507,(R (R Z5063 u20 20) u84 84),Z1507,Z1507⟩,⟨(R u49 Z2522 49),(R Z5986 u94 94),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3253 127),Z7008,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3498,(R (R Z7240 u82 82) u94 94),(R u1 Z92 1)⟩,⟨Z936,Z4510,Z936,Z936⟩,⟨Z1834,(R (R Z5257 u20 20) u84 84),Z1834,Z1834⟩,⟨(R u113 Z2733 113),Z6426,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3703,(R Z7567 u94 94),(R Z273 u22 22)⟩,⟨Z1257,(R Z4750 u76 76),Z1257,Z1257⟩,⟨(R Z2025 u104 104),Z5528,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2914 49),Z6706,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z471,Z3883,(R (R Z7707 u94 94) u108 108),Z471⟩,⟨Z1382,(R (R (R Z4936 u20 20) u76 76) u84 84),Z1382,Z1382⟩,⟨(R u110 Z2329 110),Z5756,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3124,(R (R Z6868 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨Z688,(R (R Z4202 u20 20) u84 84),(R Z7836 u108 108),Z688⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5111,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2540 113),(R Z6035 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3271 63),(R Z7044 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z141,Z3557,(R Z7259 u82 82),Z141⟩,⟨(R Z1045 u22 22),Z4572,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1885,(R (R (R Z5275 u20 20) u84 84) u124 124),Z1885,Z1885⟩,⟨(R Z2777 u22 22),(R Z6498 u94 94),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u15 Z314 15),Z3760,(R (R Z7615 u40 40) u104 104),(R u15 Z314 15)⟩,⟨Z1287,(R (R Z4780 u20 20) u84 84),Z1287,Z1287⟩,⟨Z2121,Z5556,Z2121,Z2121⟩,⟨(R u113 Z2958 113),Z6739,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z518 15),Z4036,Z7739,(R u15 Z518 15)⟩,⟨Z1407,(R Z5002 u76 76),Z1407,Z1407⟩,⟨(R u110 Z2388 110),Z5813,(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨(R u127 Z3166 127),(R Z6907 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4238 u20 20) u84 84),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5155 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2573 113),(R Z6103 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3324,Z7116,Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3341,(R Z7127 u94 94),(R u1 Z5 1)⟩,⟨(R u79 Z743 79),(R (R Z4243 u20 20) u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5166,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2597 49),Z6138,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z162 u20 20),Z3575,(R Z7266 u82 82),(R Z162 u20 20)⟩,⟨(R u86 Z1053 86),Z4590,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1897,(R (R Z5281 u20 20) u84 84),Z1897,Z1897⟩,⟨(R u86 Z2789 86),(R (R Z6515 u94 94) u108 108),(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R u79 Z328 79),Z3765,(R (R (R Z7636 u40 40) u94 94) u104 104),(R u79 Z328 79)⟩,⟨Z1292,Z4817,Z1292,Z1292⟩,⟨(R u106 Z2170 106),Z5583,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z2986 u42 42),Z6746,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4054 u20 20) u76 76) u84 84),(R (R Z7748 u40 40) u104 104),(R u79 Z550 79)⟩,⟨Z1421,(R Z5011 u76 76),Z1421,Z1421⟩,⟨(R u110 (R u106 Z2393 106) 110),Z5824,(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨Z3186,(R (R Z6912 u82 82) u108 108),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3403,(R (R Z7156 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R u15 Z763 15),Z4376,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1782,(R (R Z5221 u20 20) u84 84),Z1782,Z1782⟩,⟨Z2647,(R Z6202 u82 82),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z199 1),Z3616,Z7341,(R u1 Z199 1)⟩,⟨(R Z1154 u24 24),Z4680,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1931,(R (R Z5307 u20 20) u84 84),Z1931,Z1931⟩,⟨(R u127 Z2834 127),(R (R Z6574 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3828,(R (R Z7667 u40 40) u104 104),(R (R Z378 u24 24) u40 40)⟩,⟨Z1312,(R Z4892 u124 124),Z1312,Z1312⟩,⟨Z2214,(R Z5696 u124 124),Z2214,Z2214⟩,⟨(R u63 Z3023 63),Z6791,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z588,(R Z4110 u76 76),(R (R (R Z7777 u40 40) u104 104) u108 108),Z588⟩,⟨Z1491,(R Z5044 u76 76),Z1491,Z1491⟩,⟨(R Z2479 u40 40),Z5915,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3233 63),(R Z6986 u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3462,(R Z7226 u82 82),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4460,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1815,(R (R Z5242 u20 20) u84 84),Z1815,Z1815⟩,⟨Z2700,(R (R Z6322 u40 40) u104 104),Z2700,Z2700⟩⟩,⟨⟨Z247,Z3661,(R Z7429 u108 108),Z247⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4732 u124 124),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z1973 u104 104),(R Z5486 u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6647 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z434 65),Z3866,(R (R Z7692 u94 94) u108 108),(R u65 Z434 65)⟩,⟨Z1356,(R (R (R Z4924 u20 20) u76 76) u84 84),Z1356,Z1356⟩,⟨Z2260,(R Z5730 u124 124),Z2260,Z2260⟩,⟨Z3084,(R (R Z6841 u40 40) u104 104),Z3084,Z3084⟩⟩,⟨⟨(R u79 Z657 79),Z4158,(R Z7811 u108 108),(R u79 Z657 79)⟩,⟨Z1519,(R (R Z5069 u20 20) u84 84),Z1519,Z1519⟩,⟨(R u113 Z2528 113),(R (R Z6003 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3259 127),(R (R (R Z7017 u40 40) u104 104) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨Z113,Z3506,(R (R Z7246 u82 82) u94 94),Z113⟩,⟨Z960,Z4532,Z960,Z960⟩,⟨Z1860,(R (R Z5263 u20 20) u84 84),Z1860,Z1860⟩,⟨(R u113 Z2745 113),(R Z6450 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u86 Z287 86),Z3722,(R Z7578 u94 94),(R u86 Z287 86)⟩,⟨Z1265,(R Z4766 u124 124),Z1265,Z1265⟩,⟨Z2095,Z5537,Z2095,Z2095⟩,⟨(R u49 Z2927 49),Z6721,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z484 u42 42),Z3978,(R (R (R Z7716 u40 40) u94 94) u104 104),(R Z484 u42 42)⟩,⟨Z1390,(R Z4970 u76 76),Z1390,Z1390⟩,⟨(R u110 Z2376 110),Z5775,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨(R u63 Z3137 63),Z6882,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z702,(R (R Z4212 u20 20) u84 84),Z702,Z702⟩,⟨(R Z1627 u24 24),Z5129,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2545 49),Z6062,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3293 127),(R Z7063 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3353,Z7131,(R u1 Z14 1)⟩,⟨(R u79 Z748 79),(R (R (R Z4247 u20 20) u84 84) u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1735,(R Z5192 u124 124),Z1735,Z1735⟩,⟨(R u49 Z2609 49),Z6147,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R Z166 u20 20),Z3589,(R (R (R Z7275 u40 40) u82 82) u104 104),(R Z166 u20 20)⟩,⟨Z1075,Z4608,Z1075,Z1075⟩,⟨Z1906,(R (R Z5288 u20 20) u84 84),Z1906,Z1906⟩,⟨(R u86 Z2797 86),Z6538,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u79 Z340 79),Z3773,(R Z7642 u94 94),(R u79 Z340 79)⟩,⟨Z1296,(R Z4836 u124 124),Z1296,Z1296⟩,⟨(R u110 (R u106 Z2180 106) 110),Z5598,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R Z2990 u42 42),(R Z6752 u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4072 u76 76),(R (R Z7753 u40 40) u104 104),(R u79 Z557 79)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R Z5019 u76 76) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5833 u124 124),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3200 u46 46),(R (R Z6925 u40 40) u104 104),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3418,(R Z7166 u108 108),(R u65 Z34 65)⟩,⟨(R u15 Z767 15),Z4400,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1787,(R (R Z5225 u20 20) u84 84),Z1787,Z1787⟩,⟨Z2668,(R Z6211 u82 82),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z207 1),Z3620,(R Z7351 u94 94),(R u1 Z207 1)⟩,⟨(R u88 Z1161 88),Z4692,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z1946 u40 40) u46 46),(R (R Z5311 u20 20) u84 84),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u127 Z2846 127),Z6594,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u88 Z391 88),Z3832,(R (R Z7672 u40 40) u104 104),(R u88 Z391 88)⟩,⟨Z1330,(R Z4903 u124 124),Z1330,Z1330⟩,⟨(R Z2236 u108 108),Z5708,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3035 63),Z6819,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z618,(R Z4120 u76 76),Z7784,Z618⟩,⟨(R Z1496 u94 94),(R Z5053 u76 76),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2511 49),Z5957,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3240 63),Z6993,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3467,(R (R (R Z7231 u40 40) u82 82) u104 104),(R u65 Z68 65)⟩,⟨(R (R Z886 u20 20) u22 22),Z4472,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨Z1821,(R (R Z5247 u20 20) u84 84),Z1821,Z1821⟩,⟨(R u49 Z2713 49),Z6346,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z258,Z3682,(R (R Z7446 u40 40) u104 104),Z258⟩,⟨Z1236,(R Z4738 u76 76),Z1236,Z1236⟩,⟨(R Z1998 u40 40),Z5518,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u88 Z2889 88),(R Z6655 u108 108),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z447 65),Z3875,(R Z7697 u94 94),(R u65 Z447 65)⟩,⟨Z1369,(R (R (R Z4928 u20 20) u76 76) u84 84),Z1369,Z1369⟩,⟨Z2295,Z5742,Z2295,Z2295⟩,⟨Z3091,(R Z6851 u108 108),Z3091,Z3091⟩⟩,⟨⟨Z669,Z4180,(R (R Z7822 u40 40) u104 104),Z669⟩,⟨(R Z1525 u22 22),Z5093,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2532 113),(R Z6010 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3264,Z7025,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3522,(R (R (R Z7250 u40 40) u82 82) u104 104),(R u65 Z118 65)⟩,⟨(R Z965 u84 84),Z4542,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1868 u108 108),(R (R Z5267 u20 20) u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2756,(R (R Z6467 u40 40) u104 104),Z2756,Z2756⟩⟩,⟨⟨(R u86 Z293 86),Z3735,(R Z7587 u94 94),(R u86 Z293 86)⟩,⟨Z1273,(R (R Z4771 u20 20) u84 84),Z1273,Z1273⟩,⟨(R Z2105 u42 42),Z5542,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2943 113),(R Z6731 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z502,Z4002,(R (R Z7726 u94 94) u108 108),Z502⟩,⟨Z1395,(R (R Z4977 u76 76) u124 124),Z1395,Z1395⟩,⟨(R u110 (R u106 Z2380 106) 110),Z5790,(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨(R u127 Z3152 127),Z6892,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u110 Z710 110),(R (R Z4217 u20 20) u84 84),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R Z1631 u24 24),Z5138,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2549 49),Z6078,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R Z3316 u124 124),(R (R Z7100 u40 40) u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3375,(R Z7140 u108 108),(R u65 Z20 65)⟩,⟨(R u79 Z752 79),(R (R Z4251 u20 20) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u106 Z1752 106),(R (R Z5211 u20 20) u84 84),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2623 113),Z6166,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3598,(R Z7282 u82 82),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z4618,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z1917,(R (R Z5299 u20 20) u84 84),Z1917,Z1917⟩,⟨Z2806,Z6545,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z346 79),Z3799,(R Z7647 u108 108),(R u79 Z346 79)⟩,⟨Z1301,Z4858,Z1301,Z1301⟩,⟨Z2189,Z5657,Z2189,Z2189⟩,⟨(R u106 Z3001 106),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z569,(R Z4086 u76 76),Z7758,Z569⟩,⟨Z1452,(R Z5026 u76 76),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5859,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u110 Z3209 110),(R Z6971 u94 94),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3437,(R Z7194 u82 82),(R u1 Z38 1)⟩,⟨(R u79 Z792 79),Z4410,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1797,(R (R Z5230 u20 20) u84 84),Z1797,Z1797⟩,⟨Z2679,(R Z6226 u82 82),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z225 65),Z3637,(R (R Z7377 u40 40) u104 104),(R u65 Z225 65)⟩,⟨Z1181,Z4712,Z1181,Z1181⟩,⟨Z1956,Z5422,Z1956,Z1956⟩,⟨(R u127 Z2852 127),Z6626,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z406,Z3849,(R Z7680 u108 108),Z406⟩,⟨(R Z1338 u82 82),(R Z4910 u76 76),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2241,Z5716,Z2241,Z2241⟩,⟨(R u127 Z3056 127),Z6828,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4136,Z7795,(R u15 Z622 15)⟩,⟨Z1503,(R (R Z5060 u20 20) u84 84),Z1503,Z1503⟩,⟨(R u49 Z2518 49),Z5970,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3249 127),Z7001,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3493,(R Z7236 u82 82),(R u1 Z89 1)⟩,⟨Z917,Z4500,Z917,Z917⟩,⟨Z1828,(R (R Z5254 u20 20) u84 84),Z1828,Z1828⟩,⟨(R u113 Z2727 113),Z6414,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3688,(R (R (R Z7469 u40 40) u104 104) u108 108),(R Z270 u22 22)⟩,⟨Z1251,(R Z4746 u76 76),Z1251,Z1251⟩,⟨Z2015,Z5522,Z2015,Z2015⟩,⟨(R u88 Z2903 88),(R Z6678 u108 108),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z455,Z3880,(R Z7704 u94 94),Z455⟩,⟨Z1376,(R (R (R Z4933 u20 20) u76 76) u84 84),Z1376,Z1376⟩,⟨(R u110 Z2326 110),(R Z5752 u124 124),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3095,(R (R (R Z6864 u40 40) u104 104) u108 108),Z3095,Z3095⟩⟩,⟨⟨Z679,(R (R Z4197 u20 20) u84 84),(R (R Z7830 u40 40) u104 104),Z679⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5106,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2536 113),Z6026,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3268 63),(R Z7037 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3542,(R Z7255 u82 82),(R u65 Z129 65)⟩,⟨Z1023,Z4550,Z1023,Z1023⟩,⟨Z1873,(R (R Z5272 u20 20) u84 84),Z1873,Z1873⟩,⟨Z2770,Z6490,Z2770,Z2770⟩⟩,⟨⟨(R u15 Z305 15),Z3756,(R (R Z7598 u40 40) u104 104),(R u15 Z305 15)⟩,⟨Z1283,(R (R Z4775 u20 20) u84 84),Z1283,Z1283⟩,⟨(R u106 Z2112 106),Z5551,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2953 113),Z6736,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z512,Z4016,(R (R Z7734 u40 40) u104 104),Z512⟩,⟨Z1401,(R (R Z4989 u76 76) u124 124),Z1401,Z1401⟩,⟨(R u110 (R u106 Z2385 106) 110),Z5804,(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨(R u127 Z3163 127),(R Z6901 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4230 u20 20) u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1659,Z5147,Z1659,Z1659⟩,⟨(R u113 Z2569 113),Z6090,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3320,Z7108,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3393,(R Z7147 u108 108),(R u65 Z24 65)⟩,⟨(R u15 Z759 15),Z4336,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1761,(R (R Z5217 u20 20) u84 84),Z1761,Z1761⟩,⟨(R u113 Z2634 113),(R (R Z6190 u82 82) u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3604,(R Z7291 u82 82),(R (R Z192 u76 76) u84 84)⟩,⟨Z1142,Z4638,Z1142,Z1142⟩,⟨Z1922,(R (R Z5303 u20 20) u84 84),Z1922,Z1922⟩,⟨(R u63 Z2815 63),Z6558,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z374 u24 24),Z3816,(R (R Z7653 u40 40) u104 104),(R Z374 u24 24)⟩,⟨Z1305,Z4872,Z1305,Z1305⟩,⟨Z2197,Z5676,Z2197,Z2197⟩,⟨(R u106 Z3011 106),(R (R Z6772 u40 40) u104 104),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z580,(R Z4100 u76 76),Z7767,Z580⟩,⟨Z1465,(R Z5032 u76 76),Z1465,Z1465⟩,⟨(R (R Z2475 u40 40) u46 46),(R Z5871 u124 124),(R (R Z2475 u40 40) u46 46),(R (R Z2475 u40 40) u46 46)⟩,⟨(R u110 Z3217 110),Z6980,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3455,(R (R Z7216 u82 82) u94 94),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4436,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1809,(R (R Z5234 u20 20) u84 84),Z1809,Z1809⟩,⟨(R Z2696 u84 84),(R (R Z6267 u40 40) u104 104),(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u65 Z237 65),Z3644,(R (R Z7382 u40 40) u104 104),(R u65 Z237 65)⟩,⟨(R u88 Z1216 88),(R Z4722 u124 124),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u110 Z1967 110),Z5463,(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨Z2870,(R (R (R Z6636 u40 40) u104 104) u108 108),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z421 1),Z3860,(R Z7688 u94 94),(R u1 Z421 1)⟩,⟨Z1343,(R (R Z4919 u76 76) u124 124),Z1343,Z1343⟩,⟨Z2250,Z5722,Z2250,Z2250⟩,⟨(R u127 Z3063 127),(R (R (R Z6832 u40 40) u94 94) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4148,(R (R Z7802 u40 40) u104 104),(R u79 Z646 79)⟩,⟨Z1510,(R (R Z5064 u20 20) u84 84),Z1510,Z1510⟩,⟨(R u49 Z2524 49),Z5990,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3254 127),(R (R Z7009 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3500,(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),(R u1 Z100 1)⟩,⟨(R Z938 u20 20),Z4518,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1838,(R (R Z5258 u20 20) u84 84),Z1838,Z1838⟩,⟨(R u113 Z2738 113),(R Z6430 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u86 Z276 86),Z3704,Z7568,(R u86 Z276 86)⟩,⟨Z1259,(R (R Z4751 u20 20) u84 84),Z1259,Z1259⟩,⟨(R Z2027 u104 104),Z5531,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2917 49),Z6710,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z480,Z3884,(R Z7709 u94 94),Z480⟩,⟨Z1383,(R Z4952 u76 76),Z1383,Z1383⟩,⟨(R u110 Z2330 110),Z5757,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u63 Z3125 63),(R Z6869 u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z693 u46 46),(R (R Z4206 u20 20) u84 84),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5112,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2541,Z6050,Z2541,Z2541⟩,⟨(R u63 Z3272 63),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z146,Z3559,(R (R Z7260 u82 82) u108 108),Z146⟩,⟨(R Z1046 u22 22),Z4576,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1886,(R (R Z5276 u20 20) u84 84),Z1886,Z1886⟩,⟨(R Z2778 u22 22),(R (R (R Z6506 u40 40) u94 94) u104 104),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u15 Z315 15),Z3761,(R (R Z7617 u40 40) u104 104),(R u15 Z315 15)⟩,⟨Z1288,(R (R Z4781 u20 20) u84 84),Z1288,Z1288⟩,⟨Z2135,Z5558,Z2135,Z2135⟩,⟨Z2961,Z6740,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z519 15),Z4038,Z7740,(R u15 Z519 15)⟩,⟨Z1410,(R Z5003 u76 76),Z1410,Z1410⟩,⟨(R u110 Z2389 110),(R Z5814 u124 124),(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨Z3175,(R Z6908 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4239 u20 20) u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5156,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2575 113),Z6110,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3325,(R Z7118 u94 94),Z3325,Z3325⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3345,Z7128,(R u1 Z8 1)⟩,⟨(R u79 Z744 79),(R (R Z4244 u20 20) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1712,(R Z5170 u124 124),Z1712,Z1712⟩,⟨(R u49 Z2598 49),(R (R Z6142 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z163,Z3578,(R (R Z7267 u82 82) u108 108),Z163⟩,⟨(R u86 Z1057 86),Z4592,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1899,(R (R Z5282 u20 20) u84 84),Z1899,Z1899⟩,⟨(R u86 Z2792 86),(R Z6522 u94 94),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u79 Z331 79),Z3767,(R (R Z7638 u94 94) u108 108),(R u79 Z331 79)⟩,⟨Z1293,Z4822,Z1293,Z1293⟩,⟨(R u106 Z2171 106),Z5585,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2987,(R Z6748 u82 82),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4055 u20 20) u76 76) u84 84),(R (R (R Z7749 u40 40) u104 104) u108 108),(R u79 Z551 79)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5012 u76 76),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u110 Z2394 110),(R Z5826 u124 124),(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨Z3192,(R Z6914 u82 82),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3412,(R (R Z7157 u40 40) u104 104),(R u65 Z29 65)⟩,⟨(R u15 Z764 15),Z4380,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1783,(R (R Z5222 u20 20) u84 84),Z1783,Z1783⟩,⟨Z2652,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2652,Z2652⟩⟩,⟨⟨(R u1 Z200 1),Z3617,(R Z7343 u94 94),(R u1 Z200 1)⟩,⟨(R u88 Z1156 88),Z4684,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z1934,(R (R (R Z5308 u20 20) u84 84) u124 124),Z1934,Z1934⟩,⟨(R u127 Z2837 127),(R (R Z6575 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3829,(R (R (R Z7668 u40 40) u104 104) u108 108),(R (R Z379 u24 24) u40 40)⟩,⟨Z1317,Z4893,Z1317,Z1317⟩,⟨Z2229,Z5697,Z2229,Z2229⟩,⟨(R u63 Z3024 63),Z6806,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z589,(R Z4112 u76 76),(R (R Z7779 u40 40) u104 104),Z589⟩,⟨Z1493,(R (R Z5045 u76 76) u124 124),Z1493,Z1493⟩,⟨(R (R Z2505 u104 104) u108 108),Z5943,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3234 63),(R (R Z6987 u94 94) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3463,(R (R Z7227 u82 82) u94 94),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4464 u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1817,(R (R Z5243 u20 20) u84 84),Z1817,Z1817⟩,⟨(R u49 Z2706 49),(R (R Z6323 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z249,Z3672,(R Z7434 u94 94),Z249⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4733 u76 76),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z1977,Z5509,Z1977,Z1977⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6650 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z437 65),Z3868,(R Z7694 u94 94),(R u65 Z437 65)⟩,⟨Z1362,(R (R (R Z4925 u20 20) u76 76) u84 84),Z1362,Z1362⟩,⟨Z2261,Z5738,Z2261,Z2261⟩,⟨Z3085,(R Z6843 u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z658 79),Z4168,(R (R (R Z7818 u40 40) u104 104) u108 108),(R u79 Z658 79)⟩,⟨(R Z1521 u22 22),(R (R Z5070 u20 20) u84 84),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2529 113),Z6006,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3260 127),(R (R Z7019 u40 40) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3517,(R (R Z7247 u82 82) u94 94),(R u65 Z115 65)⟩,⟨Z961,Z4536,Z961,Z961⟩,⟨(R (R Z1865 u104 104) u108 108),(R (R Z5264 u20 20) u84 84),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2750,Z6454,Z2750,Z2750⟩⟩,⟨⟨(R u86 Z289 86),Z3726,(R Z7580 u94 94),(R u86 Z289 86)⟩,⟨Z1267,Z4767,Z1267,Z1267⟩,⟨Z2096,Z5538,Z2096,Z2096⟩,⟨(R u49 Z2930 49),Z6722,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z3982 u20 20) u84 84),(R (R (R Z7717 u40 40) u94 94) u104 104),(R Z485 u42 42)⟩,⟨Z1392,(R Z4973 u76 76),Z1392,Z1392⟩,⟨(R u110 Z2377 110),(R Z5777 u124 124),(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u63 Z3138 63),(R Z6884 u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u110 Z704 110),(R (R Z4213 u20 20) u84 84),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R Z1628 u24 24),Z5134,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2546 49),Z6066,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3294 127),(R (R Z7075 u40 40) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3357,(R Z7132 u108 108),(R u1 Z15 1)⟩,⟨(R u79 Z749 79),(R (R (R Z4248 u20 20) u84 84) u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1736 u42 42),(R (R Z5208 u20 20) u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2610 49),(R Z6150 u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z167 u20 20),Z3591,(R (R (R Z7276 u40 40) u82 82) u104 104),(R Z167 u20 20)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4610,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z1911,(R (R Z5289 u20 20) u84 84),Z1911,Z1911⟩,⟨(R u86 Z2798 86),(R (R Z6541 u40 40) u104 104),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u79 Z341 79),Z3774,Z7643,(R u79 Z341 79)⟩,⟨Z1297,Z4850,Z1297,Z1297⟩,⟨(R u110 (R u106 Z2181 106) 110),(R Z5606 u124 124),(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨(R Z2991 u42 42),(R (R Z6753 u82 82) u94 94),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4078 u76 76),(R Z7754 u108 108),(R Z562 u76 76)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5021 u76 76),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5837 u124 124),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3201 u46 46),Z6934,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩⟩,⟨⟨⟨Z35,Z3420,(R Z7176 u82 82),Z35⟩,⟨(R u15 Z768 15),Z4404,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1788,(R (R Z5226 u20 20) u84 84),Z1788,Z1788⟩,⟨(R Z2669 u20 20),(R (R Z6214 u82 82) u108 108),(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u1 Z211 1),Z3632,(R (R Z7355 u40 40) u104 104),(R u1 Z211 1)⟩,⟨(R u88 Z1162 88),Z4696,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z1948 u40 40) u46 46),(R (R (R Z5312 u20 20) u84 84) u124 124),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u127 Z2847 127),Z6598,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u88 Z393 88),Z3842,(R Z7673 u108 108),(R u88 Z393 88)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R (R Z4904 u20 20) u76 76) u84 84),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R Z2237 u108 108),Z5713,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3036 63),(R (R Z6822 u40 40) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4121 u20 20) u84 84),Z7786,(R u15 Z619 15)⟩,⟨(R Z1497 u94 94),(R (R Z5054 u76 76) u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2512 49),Z5959,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3241 63),(R (R Z6994 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3488,(R Z7232 u82 82),(R u65 Z70 65)⟩,⟨(R (R Z887 u20 20) u22 22),Z4478,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1822,(R (R Z5248 u20 20) u84 84),Z1822,Z1822⟩,⟨(R u49 Z2717 49),Z6402,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z260,Z3683,(R Z7448 u108 108),Z260⟩,⟨Z1239,(R Z4740 u76 76),Z1239,Z1239⟩,⟨(R Z1999 u40 40),(R Z5519 u124 124),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u88 Z2892 88),Z6662,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z449 65),Z3876,(R (R (R Z7698 u40 40) u94 94) u104 104),(R u65 Z449 65)⟩,⟨Z1370,(R (R (R Z4929 u20 20) u76 76) u84 84),Z1370,Z1370⟩,⟨(R Z2317 u46 46),Z5747,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨Z3092,Z6854,Z3092,Z3092⟩⟩,⟨⟨Z671,(R Z4184 u124 124),(R (R (R Z7824 u40 40) u104 104) u108 108),Z671⟩,⟨(R Z1526 u22 22),Z5102,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2533 113),Z6018,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3265 63),Z7026,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3524,(R Z7251 u82 82),(R u65 Z126 65)⟩,⟨(R Z966 u84 84),Z4544,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z5268 u20 20) u84 84),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2761,Z6470,Z2761,Z2761⟩⟩,⟨⟨Z295,Z3738,Z7589,Z295⟩,⟨Z1274,(R (R Z4772 u20 20) u84 84),Z1274,Z1274⟩,⟨(R Z2107 u42 42),Z5545,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2946 113),Z6732,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u106 Z504 106),Z4006,(R Z7730 u94 94),(R u106 Z504 106)⟩,⟨Z1397,(R Z4978 u76 76),Z1397,Z1397⟩,⟨(R u110 (R u106 Z2381 106) 110),Z5792,(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨(R u127 Z3153 127),(R (R Z6894 u40 40) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u110 Z712 110),(R (R Z4218 u20 20) u84 84),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u88 Z1649 88),Z5139,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2550 49),Z6079,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3317,Z7101,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3378,Z7142,(R u65 Z21 65)⟩,⟨(R u79 Z754 79),Z4316,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u106 Z1753 106),(R (R Z5212 u20 20) u84 84),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2624 113),(R Z6174 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3601,(R (R Z7284 u82 82) u108 108),(R Z189 u76 76)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z4620,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z1918,(R (R Z5300 u20 20) u84 84),Z1918,Z1918⟩,⟨(R u63 Z2808 63),Z6546,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z349,Z3810,Z7649,Z349⟩,⟨Z1302,Z4859,Z1302,Z1302⟩,⟨Z2191,Z5659,Z2191,Z2191⟩,⟨(R u106 Z3008 106),(R (R Z6759 u82 82) u108 108),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z576,(R Z4088 u76 76),(R Z7760 u108 108),Z576⟩,⟨Z1455,(R (R Z5027 u76 76) u124 124),Z1455,Z1455⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5860 u124 124),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u110 Z3211 110),Z6972,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3439,(R (R (R Z7195 u40 40) u82 82) u104 104),(R u1 Z39 1)⟩,⟨(R u79 Z793 79),Z4420,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1798,(R (R Z5231 u20 20) u84 84),Z1798,Z1798⟩,⟨Z2685,(R Z6227 u82 82),Z2685,Z2685⟩⟩,⟨⟨(R u65 Z226 65),Z3639,(R (R (R Z7378 u40 40) u104 104) u108 108),(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4714 u124 124),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z1957,Z5427,Z1957,Z1957⟩,⟨Z2855,(R (R Z6631 u40 40) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z408 1),Z3854,(R Z7681 u108 108),(R u1 Z408 1)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z4911 u76 76),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2247,Z5717,Z2247,Z2247⟩,⟨(R u127 Z3057 127),(R Z6829 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4140,(R (R (R Z7798 u40 40) u104 104) u108 108),(R u15 Z630 15)⟩,⟨Z1504,(R (R Z5061 u20 20) u84 84),Z1504,Z1504⟩,⟨(R u49 Z2519 49),Z5978,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3250 127),(R (R Z7002 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3495,(R Z7237 u82 82),(R u1 Z90 1)⟩,⟨Z934,Z4502,Z934,Z934⟩,⟨Z1832,(R (R Z5255 u20 20) u84 84),Z1832,Z1832⟩,⟨(R u113 Z2731 113),(R (R Z6422 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z271 u22 22),Z3697,(R (R Z7471 u40 40) u104 104),(R Z271 u22 22)⟩,⟨Z1254,(R Z4747 u76 76),Z1254,Z1254⟩,⟨Z2016,Z5523,Z2016,Z2016⟩,⟨(R Z2906 u104 104),(R Z6686 u108 108),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z459,Z3881,(R (R (R Z7705 u40 40) u94 94) u104 104),Z459⟩,⟨Z1377,(R (R (R Z4934 u20 20) u76 76) u84 84),Z1377,Z1377⟩,⟨(R u110 Z2327 110),Z5753,(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨Z3096,(R (R Z6866 u40 40) u104 104),Z3096,Z3096⟩⟩,⟨⟨Z682,(R (R Z4198 u20 20) u84 84),(R (R Z7831 u40 40) u104 104),Z682⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5107,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2537 113),Z6030,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3269 63),(R Z7041 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3543,(R Z7257 u82 82),(R u65 Z130 65)⟩,⟨Z1038,Z4552,Z1038,Z1038⟩,⟨Z1879,(R (R Z5273 u20 20) u84 84),Z1879,Z1879⟩,⟨(R Z2775 u22 22),(R Z6494 u94 94),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u15 Z308 15),Z3758,Z7611,(R u15 Z308 15)⟩,⟨Z1285,(R (R Z4778 u20 20) u84 84),Z1285,Z1285⟩,⟨(R u106 Z2113 106),Z5553,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u113 Z2955 113),(R Z6737 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z513 15),Z4018,Z7735,(R u15 Z513 15)⟩,⟨Z1404,(R Z4991 u76 76),Z1404,Z1404⟩,⟨(R u110 (R u106 Z2386 106) 110),(R Z5805 u124 124),(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R u127 Z3164 127),(R Z6905 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4234 u20 20) u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5148,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2570 113),Z6098,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3321,(R (R Z7111 u40 40) u104 104),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3395,(R (R Z7152 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R u15 Z760 15),Z4348,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1765,(R (R Z5218 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u113 Z2635 113),(R (R Z6191 u82 82) u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3613,Z7333,(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1150 u24 24),(R Z4644 u124 124),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1923,(R (R Z5304 u20 20) u84 84),Z1923,Z1923⟩,⟨(R u63 Z2821 63),Z6562,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z375 u40 40),Z3817,Z7658,(R Z375 u40 40)⟩,⟨Z1306,(R Z4874 u124 124),Z1306,Z1306⟩,⟨Z2198,Z5677,Z2198,Z2198⟩,⟨(R Z3013 u124 124),Z6784,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨Z581,(R Z4104 u76 76),(R (R Z7769 u40 40) u104 104),Z581⟩,⟨Z1470,(R (R Z5034 u76 76) u124 124),Z1470,Z1470⟩,⟨(R (R Z2476 u40 40) u46 46),(R Z5872 u124 124),(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,⟨(R u110 Z3220 110),(R Z6982 u94 94),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3456,(R Z7219 u82 82),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4454,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1812,(R (R Z5236 u20 20) u84 84),Z1812,Z1812⟩,⟨(R (R Z2697 u84 84) u124 124),Z6302,(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z238 65),Z3647,(R Z7423 u94 94),(R u65 Z238 65)⟩,⟨(R u88 Z1217 88),(R Z4724 u124 124),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u110 Z1968 110),Z5464,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R Z2880 u40 40),(R (R Z6642 u40 40) u104 104),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z424 1),Z3861,(R Z7689 u94 94),(R u1 Z424 1)⟩,⟨Z1345,(R Z4920 u76 76),Z1345,Z1345⟩,⟨Z2251,(R Z5723 u124 124),Z2251,Z2251⟩,⟨(R Z3068 u124 124),(R Z6836 u94 94),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z647 79),Z4152,Z7806,(R u79 Z647 79)⟩,⟨Z1512,(R (R Z5065 u20 20) u84 84),Z1512,Z1512⟩,⟨(R u113 Z2525 113),Z5994,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3255 127),Z7010,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3501,(R (R Z7242 u82 82) u94 94),(R u1 Z101 1)⟩,⟨(R Z939 u20 20),Z4520,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1847,(R (R Z5259 u20 20) u84 84),Z1847,Z1847⟩,⟨(R u113 Z2739 113),Z6438,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3706,(R (R Z7571 u40 40) u104 104),(R u86 Z281 86)⟩,⟨Z1260,Z4754,Z1260,Z1260⟩,⟨(R Z2028 u104 104),Z5532,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2920 49),Z6713,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z481 u42 42),Z3885,(R (R (R Z7712 u40 40) u94 94) u104 104),(R Z481 u42 42)⟩,⟨Z1387,(R Z4966 u76 76),Z1387,Z1387⟩,⟨Z2339,Z5758,Z2339,Z2339⟩,⟨(R u63 Z3127 63),Z6871,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z694 u46 46),(R (R Z4209 u20 20) u84 84),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5114,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2542 49),Z6054,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3273 63),(R Z7047 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z148,Z3561,(R Z7262 u82 82),Z148⟩,⟨(R Z1048 u22 22),Z4580,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1893,(R (R Z5277 u20 20) u84 84),Z1893,Z1893⟩,⟨(R Z2779 u22 22),(R (R (R Z6507 u40 40) u94 94) u104 104),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u15 Z317 15),Z3762,(R Z7626 u108 108),(R u15 Z317 15)⟩,⟨Z1289,(R (R (R Z4782 u20 20) u84 84) u124 124),Z1289,Z1289⟩,⟨(R u110 (R u106 Z2167 106) 110),Z5573,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨Z2965,(R (R Z6741 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z524 15),(R Z4044 u124 124),(R (R Z7741 u40 40) u104 104),(R u15 Z524 15)⟩,⟨Z1413,(R Z5004 u76 76),Z1413,Z1413⟩,⟨(R u110 Z2390 110),Z5815,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨Z3177,(R Z6909 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4240 u20 20) u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5162,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2593 u82 82),Z6118,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3327,(R Z7119 u94 94),Z3327,Z3327⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35751 ok35751)
