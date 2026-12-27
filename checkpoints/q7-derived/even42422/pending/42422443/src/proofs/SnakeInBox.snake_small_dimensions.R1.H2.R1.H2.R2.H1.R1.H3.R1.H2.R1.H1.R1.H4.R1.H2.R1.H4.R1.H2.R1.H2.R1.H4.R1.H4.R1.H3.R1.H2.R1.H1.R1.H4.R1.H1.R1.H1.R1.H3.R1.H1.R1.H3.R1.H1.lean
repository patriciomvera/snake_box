import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s37654 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277117) (lf 1062960569982205988) (lf 57349)) (node (lf 1269903) (lf 138549404860480) (lf 1269903) (lf 1269903)) (node (lf 98531217821735768159698950) (lf 1080956277062369320) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726059) (lf 122607895019576) (lf 15906726059) (lf 15906726059))) (node (node (lf 11342520455) (lf 3457393) (lf 1703996) (lf 11342520455)) (node (lf 90068884478223274941366282) (lf 7822230214356251344912) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912858300615) (lf 1080958476622889004) (lf 114912858300615) (lf 114912858300615)) (node (lf 1153054011597586640) (lf 936839991085285384) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10035172900632860393480) (lf 13087014936) (lf 1044936275599786040) (lf 10035172900632860393480)) (node (lf 33538930286643) (lf 1135009369000722456) (lf 33538930286643) (lf 33538930286643)) (node (lf 16577650899) (lf 1080966172667281466) (lf 16577650899) (lf 16577650899)) (node (lf 8255135803) (lf 129751768203276) (lf 8255135803) (lf 8255135803))) (node (node (lf 5838675991) (lf 810743601377476654) (lf 5838675991) (lf 5838675991)) (node (lf 67624059232283) (lf 8855274910680699322396) (lf 67624059232283) (lf 67624059232283)) (node (lf 1892515) (lf 1004393985764278284) (lf 1892515) (lf 1892515)) (node (lf 3162371) (lf 9002893894868871446548) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3293511) (lf 13960003622) (lf 1597579)) (node (lf 10805805200) (lf 10939727968) (lf 10805805200) (lf 10805805200)) (node (lf 14027382921) (lf 9298140890235679752232) (lf 14027382921) (lf 14027382921)) (node (lf 139104396091627) (lf 1044942872669577284) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11476885643) (lf 3219847) (lf 134153707094086) (lf 11476885643)) (node (lf 59926403964965) (lf 1134986279256850448) (lf 59926403964965) (lf 59926403964965)) (node (lf 63228026216531) (lf 927837187193028654) (lf 63228026216531) (lf 63228026216531)) (node (lf 9224480056519836713138) (lf 828737102253850632) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 936836693155233932) (lf 878304192388087836) (lf 134154378182716) (lf 936836693155233932)) (node (lf 33538661720085) (lf 119853210615832) (lf 33538661720085) (lf 33538661720085)) (node (lf 138003407790235) (lf 117654187327552) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727329366077) (lf 1098955282677465100) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3959660571) (lf 98960341893155) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026781) (lf 981870487116922908) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564517) (lf 1062930883168428052) (lf 7852564517) (lf 7852564517)) (node (lf 3408145) (lf 11408850980) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10000343173) (lf 3424597) (lf 127554758180906) (lf 10000343173)) (node (lf 10847144904496058220550) (lf 981863889643962384) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5302214667) (lf 7896017206044386557996) (lf 5302214667) (lf 5302214667)) (node (lf 7584211023) (lf 129756331606111) (lf 7584211023) (lf 7584211023))) (node (node (lf 95118293049483) (lf 756694357259911184) (lf 16375513180) (lf 95118293049483)) (node (lf 129753983303820) (lf 837761893560287256) (lf 129753983303820) (lf 129753983303820)) (node (lf 8929188018558074372242) (lf 954862082686713908) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104664461525) (lf 909801897694150664) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14161240211) (lf 92363272028195) (lf 945863680062013508) (lf 14161240211)) (node (lf 16577405107) (lf 8043537106642709839900) (lf 16577405107) (lf 16577405107)) (node (lf 53332555767837) (lf 113257751511118) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056891) (lf 1044916484390027284) (lf 1056891) (lf 1056891))) (node (node (lf 33537050976269) (lf 927848738104918074) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570810909) (lf 774711501327269928) (lf 68723570810909) (lf 68723570810909)) (node (lf 16577798375) (lf 1004413778718703654) (lf 16577798375) (lf 16577798375)) (node (lf 3490077) (lf 97860561813540) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208417415) (lf 3440993) (lf 11946131506) (lf 11208417415)) (node (lf 57728185999399) (lf 6862945479326081286160) (lf 57728185999399) (lf 57728185999399)) (node (lf 7315480589) (lf 94564442964012) (lf 7315480589) (lf 7315480589)) (node (lf 13577380161132323242088) (lf 666607514057605128) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3154239499) (lf 94568939094040) (lf 114361155420210) (lf 3154239499)) (node (lf 130853629116558) (lf 94566053412888) (lf 130853629116558) (lf 130853629116558)) (node (lf 16443416787) (lf 981883682867068980) (lf 16443416787) (lf 16443416787)) (node (lf 2023639) (lf 76971988254732) (lf 2023639) (lf 2023639))) (node (node (lf 83418980840616371656237060) (lf 94568939257900) (lf 1062960569982353482) (lf 83418980840616371656237060)) (node (lf 66524816023605) (lf 7600842270470639566876) (lf 66524816023605) (lf 66524816023605)) (node (lf 1585337444088922204) (lf 1135039055815114848) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2023663) (lf 8560090972305744085012) (lf 2023663) (lf 2023663))) (node (node (lf 86321998758028) (lf 116553870213155) (lf 86321998758028) (lf 86321998758028)) (node (lf 1614019) (lf 8043591156435308150824) (lf 1614019) (lf 1614019)) (node (lf 16175145191) (lf 1703999) (lf 16175145191) (lf 16175145191)) (node (lf 3244331) (lf 6174507044) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 134154378182692) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 1135020368882270286) (lf 1318945) (lf 1318945)) (node (lf 15503909063) (lf 927833888658145320) (lf 15503909063) (lf 15503909063)) (node (lf 16846250155) (lf 1062972119954849848) (lf 16846250155) (lf 16846250155))) (node (node (lf 11342585993) (lf 3178869) (lf 16375513148) (lf 11342585993)) (node (lf 129204361732267) (lf 837748699823554576) (lf 129204361732267) (lf 129204361732267)) (node (lf 131405532717255) (lf 7822230230848925761582) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679219) (lf 765686709618032648) (lf 7852679219) (lf 7852679219))) (node (node (lf 1224996691971784712) (lf 13087211544) (lf 107758314094652) (lf 1224996691971784712)) (node (lf 33538661834789) (lf 119852807749656) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804116066455) (lf 1135009369001230394) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980598971) (lf 828739301277106188) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642887) (lf 927837191689322542) (lf 14429642887) (lf 14429642887)) (node (lf 94905178124558541550600218) (lf 954848888547180572) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990851) (lf 1004410478438940684) (lf 1990851) (lf 1990851)) (node (lf 3227907) (lf 114359142154260) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1089541) (lf 3391821) (lf 7231952430489609371686) (lf 1089541)) (node (lf 417827) (lf 131952335061104) (lf 417827) (lf 417827)) (node (lf 1712325) (lf 1080956277599633448) (lf 1712325) (lf 1712325)) (node (lf 132507057823917) (lf 122609506762822) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1155085) (lf 3539325) (lf 129755928952906) (lf 1155085)) (node (lf 33538124849165) (lf 810733698323546136) (lf 33538124849165) (lf 33538124849165)) (node (lf 102158438020455122562727954) (lf 95665565466670) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 68727597867093) (lf 8560117987306438590472) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1812111379) (lf 963877533110681628) (lf 134148203970620) (lf 1812111379)) (node (lf 101716973740181) (lf 138546787385368) (lf 101716973740181) (lf 101716973740181)) (node (lf 1126021967331803290) (lf 119854821228608) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 114852675792889672658419772) (lf 8707745985290935238668) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537361555) (lf 981883685752750132) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860085) (lf 1080949679992864796) (lf 68723570860085) (lf 68723570860085)) (node (lf 16443613413) (lf 122607492284452) (lf 16443613413) (lf 16443613413)) (node (lf 3358995) (lf 11945787428) (lf 3358995) (lf 3358995)))) (node (node (node (lf 13221666949) (lf 3490135) (lf 93464662868010) (lf 13221666949)) (node (lf 11342766215) (lf 1134986279256260624) (lf 11342766215) (lf 11342766215)) (node (lf 129207314800843) (lf 810742498980167724) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 127550328922204) (lf 16175194347) (lf 16175194347))) (node (node (lf 95118293049477) (lf 837759150552727568) (lf 828760191998033970) (lf 95118293049477)) (node (lf 61026049810471) (lf 92365419511832) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132995625029) (lf 1080962874132135988) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135041812513980596) (lf 1062963870396416008) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 15944596496403) (lf 927833887450095656) (lf 8707908145663846449220) (lf 15944596496403)) (node (lf 12013854871) (lf 9297915703657241051164) (lf 12013854871) (lf 12013854871)) (node (lf 8389369941) (lf 1080980466318442580) (lf 8389369941) (lf 8389369941)) (node (lf 1007735) (lf 9932603412) (lf 1007735) (lf 1007735))) (node (node (lf 85835946946058649289785356) (lf 981886984287633466) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 532543) (lf 6641611585233067819048) (lf 532543) (lf 532543)) (node (lf 16040911015) (lf 11409285162) (lf 16040911015) (lf 16040911015)) (node (lf 3490079) (lf 97862709297188) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1122313) (lf 3539297) (lf 107764488110136) (lf 1122313)) (node (lf 57727112224777) (lf 756683908678221840) (lf 57727112224777) (lf 57727112224777)) (node (lf 7315628045) (lf 7822347323339725979692) (lf 7315628045) (lf 7315628045)) (node (lf 1657395039200706664) (lf 9127100424) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5301985295) (lf 107214463729688) (lf 101161244262456) (lf 5301985295)) (node (lf 92487031319405306755432466) (lf 954858784151683096) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134704470319253) (lf 1135006070466150452) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528306077753) (lf 7231889365801174908940) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 99516339626117) (lf 927848737165393964) (lf 134154378182748) (lf 99516339626117)) (node (lf 35737953443865) (lf 6862999529118679597084) (lf 35737953443865) (lf 35737953443865)) (node (lf 1585337444088922144) (lf 666607518017028104) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658067577) (lf 936849887495389204) (lf 8658067577) (lf 8658067577))) (node (node (lf 270351) (lf 117660831105088) (lf 270351) (lf 270351)) (node (lf 1613893) (lf 9297969753449839362088) (lf 1613893) (lf 1613893)) (node (lf 132506789388457) (lf 14966997074) (lf 132506789388457) (lf 132506789388457)) (node (lf 3457325) (lf 909834881834975268) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335429) (lf 3547567) (lf 134148203970596) (lf 1335429)) (node (lf 6509830173) (lf 117660831187030) (lf 6509830173) (lf 6509830173)) (node (lf 118211393151111) (lf 8043735271623384268840) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584194667) (lf 129749620613180) (lf 7584194667) (lf 7584194667))) (node (node (lf 5033385995) (lf 3252619) (lf 115461874925636) (lf 5033385995)) (node (lf 6862972516324592599178) (lf 963849490866372624) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8781650092566125265038) (lf 837765192497971246) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846332147) (lf 107761266884616) (lf 16846332147) (lf 16846332147))) (node (node (lf 114908697059465) (lf 756694358065217564) (lf 114362497417276) (lf 114908697059465)) (node (lf 64324987412517) (lf 138546787123224) (lf 64324987412517) (lf 64324987412517)) (node (lf 1794139) (lf 113257751363648) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 828739303424589836) (lf 16846250171) (lf 16846250171))) (node (node (lf 18143619751945) (lf 95668451147822) (lf 18143619751945) (lf 18143619751945)) (node (lf 138001260044443) (lf 1134992876326354972) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315726437) (lf 1062972117002059788) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 1062930883168403476) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630585349) (lf 3359055) (lf 1044949473900167206) (lf 4630585349)) (node (lf 29140078370853) (lf 774698303697911824) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613961) (lf 783720897457799212) (lf 1613961) (lf 1613961)) (node (lf 9298240007368016167084) (lf 114362766057546) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1946296333) (lf 3506559) (lf 15570960488) (lf 1946296333)) (node (lf 11068532857727317475340) (lf 981870486713761816) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 120410819158163) (lf 7600896326860307644468) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727329300533) (lf 1044909887320457224) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 82814444134824463330082835) (lf 1080953531236483100) (lf 9002902928456405270596) (lf 82814444134824463330082835)) (node (lf 101167217918100) (lf 6346436651858344083484) (lf 101167217918100) (lf 101167217918100)) (node (lf 68725987057755) (lf 138546787385408) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245805) (lf 1062963870664851468) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12550627475) (lf 1080962877555081268) (lf 12550627475) (lf 12550627475)) (node (lf 35738221977645) (lf 9298239962830412316700) (lf 35738221977645) (lf 35738221977645)) (node (lf 7449944167) (lf 122609103093796) (lf 7449944167) (lf 7449944167)) (node (lf 3293461) (lf 13288128548) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4764803079) (lf 3473755) (lf 8707773023381373927466) (lf 4764803079)) (node (lf 127005338427527) (lf 702640711002193936) (lf 127005338427527) (lf 127005338427527)) (node (lf 1053955576127045770) (lf 7822257251347178405932) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943823) (lf 630578717038575624) (lf 16040943823) (lf 16040943823))) (node (node (lf 774704907479523466) (lf 963877532305375248) (lf 1098976173398392882) (lf 774704907479523466)) (node (lf 11142328850567594819598) (lf 783720896249823256) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 46734814781461) (lf 927840487338524724) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 81373255860236) (lf 2023543) (lf 2023543))) (node (node (lf 29139004497941) (lf 107213658783784) (lf 909835982554611782) (lf 29139004497941)) (node (lf 101167016493206) (lf 7600833263271384809500) (lf 101167016493206) (lf 101167016493206)) (node (lf 105181121531399715726983196) (lf 9298239993616737894484) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 909407) (lf 13959856148) (lf 909407) (lf 909407))) (node (node (lf 85837127663780156267462668) (lf 1080966176089964602) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 96718788228421268288241696) (lf 7822203205952626606120) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9076870068535266164902) (lf 14966784056) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260709) (lf 882806686598234148) (lf 3260709) (lf 3260709)))) (node (node (node (lf 22541129293829) (lf 3342691) (lf 115461069619256) (lf 22541129293829)) (node (lf 101166412513416) (lf 6862963493724590800912) (lf 101166412513416) (lf 101166412513416)) (node (lf 1495254456089526284) (lf 954857685445673004) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 132507057856721) (lf 882780298319003656) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13892722831) (lf 10939269144) (lf 882806688208945208) (lf 13892722831)) (node (lf 102816485367955) (lf 98960341893144) (lf 102816485367955) (lf 102816485367955)) (node (lf 134704470204565) (lf 927843783054721082) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872496543863466164280) (lf 101164465455116) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 810733704834072708) (lf 981891932693938220) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11511308765289616048152) (lf 810733701276532764) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1892581) (lf 882780300131205128) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 909808493555843092) (lf 8658034801) (lf 8658034801))) (node (node (lf 188431) (lf 10939531328) (lf 188431) (lf 188431)) (node (lf 14295801989) (lf 837761896110571560) (lf 14295801989) (lf 14295801989)) (node (lf 1925227) (lf 15571083368) (lf 1925227) (lf 1925227)) (node (lf 3227955) (lf 1062957271447273508) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 97867675353126) (lf 1335431)) (node (lf 4362346513) (lf 119859854639194) (lf 4362346513) (lf 4362346513)) (node (lf 1630405) (lf 963862685677174824) (lf 1630405) (lf 1630405)) (node (lf 68727060930605) (lf 114362363404356) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11476770955) (lf 3449251) (lf 134153572876356) (lf 11476770955)) (node (lf 8633913991695749628042) (lf 1134986279256588304) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 132505178595473) (lf 95663954591790) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577880243) (lf 129751499767816) (lf 16577880243) (lf 16577880243))) (node (node (lf 114909770817673) (lf 878297595318222876) (lf 1062960569982206012) (lf 114909770817673)) (node (lf 64325524332597) (lf 116554675683352) (lf 64325524332597) (lf 64325524332597)) (node (lf 104576584825608357357895706) (lf 1080980466318344256) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732084797) (lf 909804095509331980) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10330428896601853558792) (lf 107214061633582) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 137451504222362) (lf 954848889352650780) (lf 137451504222362) (lf 137451504222362)) (node (lf 7852630117) (lf 81368088805396) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 91263491948580) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483200005) (lf 3162451) (lf 107763548586026) (lf 2483200005)) (node (lf 88255274414891845003001860) (lf 79169132363792) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1908873) (lf 6862999537914772619308) (lf 1908873) (lf 1908873)) (node (lf 1135039063399366828) (lf 1062972121162809418) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 3020136461) (lf 13087014947) (lf 129756465823826) (lf 3020136461)) (node (lf 11611226252) (lf 1134992876326060056) (lf 11611226252) (lf 11611226252)) (node (lf 133605092909203) (lf 8855274923874838855732) (lf 133605092909203) (lf 133605092909203)) (node (lf 112434676543674628493180980) (lf 8707745983091911983112) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14161191059) (lf 1135014318951071772) (lf 945870284111102020) (lf 14161191059)) (node (lf 134152566751380) (lf 756690503600504860) (lf 134152566751380) (lf 134152566751380)) (node (lf 6241869853) (lf 954876377143345230) (lf 6241869853) (lf 6241869853)) (node (lf 140754468946164) (lf 882786895388770324) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 14698373275) (lf 1135014320561684532) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311917) (lf 6862963506918730334248) (lf 68723839311917) (lf 68723839311917)) (node (lf 7449927751) (lf 129749620613156) (lf 7449927751) (lf 7449927751)) (node (lf 3490073) (lf 15570108452) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11208302727) (lf 3342685) (lf 101167015591986) (lf 11208302727)) (node (lf 31338833174565) (lf 9297861653864642740240) (lf 31338833174565) (lf 31338833174565)) (node (lf 7315480645) (lf 9297996777246626889772) (lf 7315480645) (lf 7315480645)) (node (lf 16040714415) (lf 7231754255613330292744) (lf 16040714415) (lf 16040714415))) (node (node (lf 1140973579) (lf 89619862323216) (lf 9002893911361545863218) (lf 1140973579)) (node (lf 131403384938639) (lf 927836086473162776) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327672045589) (lf 954862085102796852) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880279) (lf 76969840771084) (lf 16577880279) (lf 16577880279))) (node (node (lf 46732801187861) (lf 783720904101576748) (lf 1098987168514932806) (lf 46732801187861)) (node (lf 135251876954262) (lf 774704905868115996) (lf 135251876954262) (lf 135251876954262)) (node (lf 778319) (lf 119854821277786) (lf 778319) (lf 778319)) (node (lf 2105583) (lf 134150351650836) (lf 2105583) (lf 2105583))) (node (node (lf 720662262378037388) (lf 1135009371618508858) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 565315) (lf 6862999535715749363752) (lf 565315) (lf 565315)) (node (lf 13282160193960349040680) (lf 14966882372) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3227943) (lf 1098979471933243428) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9740061028098951421958) (lf 3342697) (lf 134152767569976) (lf 9740061028098951421958)) (node (lf 1044936279962468488) (lf 774698308798349328) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 43435743043599) (lf 981879283209945132) (lf 43435743043599) (lf 43435743043599)) (node (lf 1153054011731837160) (lf 1098953083654012936) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892706439) (lf 117658683621400) (lf 945870283305795640) (lf 13892706439)) (node (lf 16308986035) (lf 1080962874132037656) (lf 16308986035) (lf 16308986035)) (node (lf 47834326425623) (lf 102262634971194) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389615707) (lf 111060070252556) (lf 8389615707) (lf 8389615707))) (node (node (lf 954862087519248516) (lf 1080971124496269356) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 33539064487979) (lf 837755296893321244) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876131) (lf 1044909887320743944) (lf 1876131) (lf 1876131)) (node (lf 8657969217) (lf 1098959680723976212) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319067) (lf 131954482479168) (lf 1319067) (lf 1319067)) (node (lf 12027736550504854511682) (lf 954855485616947240) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7181262891) (lf 122607492366386) (lf 7181262891) (lf 7181262891)) (node (lf 3359035) (lf 1062958370958917668) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 115462680231972) (lf 155653)) (node (lf 1826971) (lf 138551552344128) (lf 1826971) (lf 1826971)) (node (lf 14430101703) (lf 92367030321192) (lf 14430101703) (lf 14430101703)) (node (lf 16040943819) (lf 882806688410271800) (lf 16040943819) (lf 16040943819))) (node (node (lf 92918464454789) (lf 3482023) (lf 753724) (lf 92918464454789)) (node (lf 90068884532266470469812234) (lf 7896017190651223769104) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131405666967755) (lf 9298239971626505338924) (lf 131405666967755) (lf 131405666967755)) (node (lf 7986913395) (lf 747672311108517896) (lf 7986913395) (lf 7986913395))) (node (node (lf 10035172900632860393480) (lf 131952334995480) (lf 1098979471933538360) (lf 10035172900632860393480)) (node (lf 31339638579237) (lf 113254932676632) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134423) (lf 102262635233338) (lf 14430134423) (lf 14430134423)) (node (lf 16980599027) (lf 134149814779916) (lf 16980599027) (lf 16980599027))) (node (node (lf 1237139) (lf 837765199141748782) (lf 1237139) (lf 1237139)) (node (lf 32439015923739) (lf 837755300651417628) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990891) (lf 9396019212) (lf 1990891) (lf 1990891)) (node (lf 3187075) (lf 9002902902068126203924) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3342663) (lf 11140825126) (lf 1335443)) (node (lf 303139) (lf 13087211616) (lf 303139) (lf 303139)) (node (lf 1908935) (lf 1080956277062631464) (lf 1908935) (lf 1908935)) (node (lf 132507057873069) (lf 1062957271447494724) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13624369291) (lf 3391869) (lf 13960298570) (lf 13624369291)) (node (lf 33538124898317) (lf 756690501989793816) (lf 33538124898317) (lf 33538124898317)) (node (lf 50033618214931) (lf 954858784957300782) (lf 50033618214931) (lf 50033618214931)) (node (lf 2007157) (lf 7231952413996934955016) (lf 2007157) (lf 2007157))) (node (node (lf 936836693155233928) (lf 89620667170844) (lf 115454895603772) (lf 936836693155233928)) (node (lf 64325524299813) (lf 1135026961187029016) (lf 64325524299813) (lf 64325524299813)) (node (lf 1126021967331868874) (lf 1080981565829988416) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727329235005) (lf 7453367388276404027404) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107144219) (lf 98966985769012) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311931) (lf 8855419025868775440412) (lf 68723839311931) (lf 68723839311931)) (node (lf 6778560549) (lf 1062972117538930708) (lf 6778560549) (lf 6778560549)) (node (lf 3457297) (lf 882798990016725028) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221568645) (lf 3359063) (lf 129753781469226) (lf 13221568645)) (node (lf 11745435815) (lf 79171279847440) (lf 11745435815) (lf 11745435815)) (node (lf 6107521035) (lf 8043591158634331406380) (lf 6107521035) (lf 6107521035)) (node (lf 7584210991) (lf 129757339058284) (lf 7584210991) (lf 7584210991))) (node (node (lf 86321394720901) (lf 774708755769425936) (lf 129757942218856) (lf 86321394720901)) (node (lf 15839109260) (lf 92363272028184) (lf 15839109260) (lf 15839109260)) (node (lf 8929206032956583854226) (lf 963869282075672628) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104664461493) (lf 8707773004689676255240) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14161436819) (lf 92363473551400) (lf 1044942872669552708) (lf 14161436819)) (node (lf 12416508055) (lf 756690505747988508) (lf 12416508055) (lf 12416508055)) (node (lf 8389402717) (lf 1135020364117311566) (lf 8389402717) (lf 8389402717)) (node (lf 1056887) (lf 91269397528596) (lf 1056887) (lf 1056887))) (node (node (lf 51129237020685) (lf 954865386523361338) (lf 51129237020685) (lf 51129237020685)) (node (lf 68723570745373) (lf 8855211866882985787432) (lf 68723570745373) (lf 68723570745373)) (node (lf 15638257863) (lf 122609506500646) (lf 15638257863) (lf 15638257863)) (node (lf 3522845) (lf 882803388063301668) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355901063) (lf 3473761) (lf 127555295051826) (lf 13355901063)) (node (lf 57727112241161) (lf 756683906530738192) (lf 57727112241161) (lf 57727112241161)) (node (lf 7315628101) (lf 1080958476085624876) (lf 7315628101) (lf 7315628101)) (node (lf 1657386792662171752) (lf 6567707497755597504520) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 5301723147) (lf 107213926793240) (lf 9003056040948131495986) (lf 5301723147)) (node (lf 1071952929991475342) (lf 1135001672419213336) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14295916693) (lf 9298140896832749518900) (lf 14295916693) (lf 14295916693)) (node (lf 66528440393833) (lf 91268860657676) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 99516339626131) (lf 94562496806956) (lf 115462680313938) (lf 99516339626131)) (node (lf 31339638497305) (lf 783712103512260636) (lf 31339638497305) (lf 31339638497305)) (node (lf 1585320401457348640) (lf 138546787582048) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 1958111) (lf 9002812830075578630164) (lf 1958111) (lf 1958111))) (node (node (lf 87971467526284) (lf 116553870237760) (lf 87971467526284) (lf 87971467526284)) (node (lf 1630403) (lf 810740298346299432) (lf 1630403) (lf 1630403)) (node (lf 132506789404841) (lf 1704031) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260715) (lf 127550328635428) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1106053) (lf 3473729) (lf 115454895603748) (lf 1106053)) (node (lf 2214830105) (lf 1080980469741125716) (lf 2214830105) (lf 2214830105)) (node (lf 14430036103) (lf 927833890268758056) (lf 14430036103) (lf 14430036103)) (node (lf 15772246187) (lf 107758515421244) (lf 15772246187) (lf 15772246187))) (node (node (lf 756683911430455428) (lf 3277173) (lf 108864805060676) (lf 756683911430455428)) (node (lf 102815948431499) (lf 837748701971038224) (lf 102815948431499) (lf 102815948431499)) (node (lf 8781650092566125297862) (lf 810743596881182766) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986896947) (lf 97865662087176) (lf 7986896947) (lf 7986896947))) (node (node (lf 1224996691971768328) (lf 138549404860440) (lf 1044942872669356092) (lf 1224996691971768328)) (node (lf 33538661834773) (lf 6442975256) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076798001593970114710) (lf 954876376337989696) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315739) (lf 7231952416195958210572) (lf 16846315739) (lf 16846315739))) (node (node (lf 1761431) (lf 954858789453594670) (lf 1761431) (lf 1761431)) (node (lf 94905178124557991190806554) (lf 85768349941788) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1990819) (lf 122609506287628) (lf 1990819) (lf 1990819)) (node (lf 3260675) (lf 1062963871201722388) (lf 3260675) (lf 3260675)))) (node (node (node (lf 872488965) (lf 3457357) (lf 8560118003799113007142) (lf 872488965)) (node (lf 1368227) (lf 138551552344184) (lf 1368227) (lf 1368227)) (node (lf 15638077637) (lf 9298239969427482083368) (lf 15638077637) (lf 15638077637)) (node (lf 139104396091565) (lf 108858027245638) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1140957195) (lf 3359103) (lf 134153975529546) (lf 1140957195)) (node (lf 59927477723173) (lf 837755296490422296) (lf 59927477723173) (lf 59927477723173)) (node (lf 102158438020456222074355730) (lf 1135002771931267118) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727597867061) (lf 882780298319200264) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3422724115) (lf 981891931620196380) (lf 936857587298123844) (lf 3422724115)) (node (lf 134702591025331) (lf 131949449314328) (lf 134702591025331) (lf 134702591025331)) (node (lf 9224371956382669815962) (lf 1135026961187029056) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658288700) (lf 936859782563315724) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361547) (lf 981891933230809140) (lf 10537361547) (lf 10537361547)) (node (lf 33539064438813) (lf 85769960816668) (lf 33539064438813) (lf 33539064438813)) (node (lf 15906676933) (lf 14965768228) (lf 15906676933) (lf 15906676933)) (node (lf 3178773) (lf 12348489764) (lf 3178773) (lf 3178773)))) (node (node (node (lf 882786900221427845) (lf 3539287) (lf 936856486041649194) (lf 882786900221427845)) (node (lf 15503532199) (lf 6198808649475800924176) (lf 15503532199) (lf 15503532199)) (node (lf 120410416439435) (lf 9297969755648862617644) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194343) (lf 129749620613212) (lf 16175194343) (lf 16175194343))) (node (node (lf 6346382602072256233604) (lf 89619861864464) (lf 9002839868166017318962) (lf 6346382602072256233604)) (node (lf 11142112669538808283150) (lf 1080956277062172696) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327672045651) (lf 98964100087860) (lf 64327672045651) (lf 64327672045651)) (node (lf 1135041812513849524) (lf 945830694713180168) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 46730922074131) (lf 92365419511843) (lf 9003056050843736145988) (lf 46730922074131)) (node (lf 16577355943) (lf 6641602571436743295004) (lf 16577355943) (lf 16577355943)) (node (lf 6241820701) (lf 116556286394452) (lf 6241820701) (lf 6241820701)) (node (lf 1007727) (lf 107762072190996) (lf 1007727) (lf 1007727))) (node (node (lf 85837127537679366701088780) (lf 981891933633462330) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516155) (lf 6862972514117985091624) (lf 516155) (lf 516155)) (node (lf 16577781959) (lf 14966669354) (lf 16577781959) (lf 16577781959)) (node (lf 3522847) (lf 1044932977064558628) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13745036271623) (lf 3162467) (lf 108863999754296) (lf 13745036271623)) (node (lf 57728185999369) (lf 756683910288834576) (lf 57728185999369) (lf 57728185999369)) (node (lf 1495254456089526340) (lf 927836087681400876) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 132507192107241) (lf 801715503818375176) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731956875) (lf 102265520603160) (lf 1044936275599523896) (lf 9731956875)) (node (lf 12550840499) (lf 95665565057048) (lf 12550840499) (lf 12550840499)) (node (lf 16443416773) (lf 1080962874669400116) (lf 16443416773) (lf 16443416773)) (node (lf 13872528070710259515496) (lf 7453250294686092181516) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 117108525670533) (lf 954857689941966892) (lf 1062964968028864594) (lf 117108525670533)) (node (lf 66524816023593) (lf 810733699129049116) (lf 66524816023593) (lf 66524816023593)) (node (lf 843877) (lf 74773166325768) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 828743701471100948) (lf 8658067569) (lf 8658067569))) (node (node (lf 778273) (lf 119857706909760) (lf 778273) (lf 778273)) (node (lf 6778691653) (lf 837761893963087912) (lf 6778691653) (lf 6778691653)) (node (lf 15638241449) (lf 778332) (lf 15638241449) (lf 15638241449)) (node (lf 3359023) (lf 114362363183140) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597573) (lf 3178821) (lf 1062977062656868388) (lf 1597573)) (node (lf 2214797329) (lf 1080981571400237142) (lf 2214797329) (lf 2214797329)) (node (lf 127007486173319) (lf 954855486422417448) (lf 127007486173319) (lf 127007486173319)) (node (lf 8389501035) (lf 891820484734795844) (lf 8389501035) (lf 8389501035))) (node (node (lf 5033517067) (lf 3375481) (lf 13154091076) (lf 5033517067)) (node (lf 8633913991695816810658) (lf 79171280175120) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8781650092016033906830) (lf 837765196256067630) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 13959757832) (lf 16443662547) (lf 16443662547))) (node (node (lf 88520417976457) (lf 756690503801831452) (lf 108857825738812) (lf 88520417976457)) (node (lf 64324987412501) (lf 113256140750872) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398278219) (lf 1135020364117164096) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846119099) (lf 8560117989505461846028) (lf 16846119099) (lf 16846119099))) (node (node (lf 31337759285257) (lf 107214061436974) (lf 31337759285257) (lf 31337759285257)) (node (lf 102816283967642) (lf 927827291588378652) (lf 102816283967642) (lf 102816283967642)) (node (lf 7852597349) (lf 81370236092436) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 9003056024455457079316) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409392645) (lf 3408207) (lf 1044926379995136038) (lf 1409392645)) (node (lf 88253503491431971867082756) (lf 783705503086870544) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1908945) (lf 783720899605282860) (lf 1908945) (lf 1908945)) (node (lf 1080994218402152620) (lf 122609506795594) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 3020038157) (lf 3539327) (lf 15839395948) (lf 3020038157)) (node (lf 11068532865973856059404) (lf 85768349646872) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 133604958691475) (lf 7822257255745224917044) (lf 133604958691475) (lf 133604958691475)) (node (lf 68727329169461) (lf 7453367386077380771848) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10134659219) (lf 89620667629596) (lf 936859786321412164) (lf 10134659219)) (node (lf 134152768102578) (lf 6420223628153316507676) (lf 134152768102578) (lf 134152768102578)) (node (lf 53332555816989) (lf 131949449314368) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719085) (lf 1044912086343974924) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698111123) (lf 98966986227764) (lf 14698111123) (lf 14698111123)) (node (lf 35738221977629) (lf 1134992876326813724) (lf 35738221977629) (lf 35738221977629)) (node (lf 7986815079) (lf 13959421988) (lf 7986815079) (lf 7986815079)) (node (lf 3326229) (lf 1703972) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4765048839) (lf 3490139) (lf 114360618549290) (lf 4765048839)) (node (lf 15503515783) (lf 7822122127965194256400) (lf 15503515783) (lf 15503515783)) (node (lf 1053962173196812426) (lf 837764095133827116) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943791) (lf 6124949611188743929864) (lf 16040943791) (lf 16040943791))) (node (node (lf 774704907278172292) (lf 89619862126608) (lf 7305793456577180106802) (lf 774704907278172292)) (node (lf 91277957943849737030778894) (lf 810742494416699416) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 64327135158293) (lf 8043735278220454035508) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147507) (lf 6789068428839538032652) (lf 8121147507) (lf 8121147507))) (node (node (lf 46731190542357) (lf 1080956280485314600) (lf 114362497597510) (lf 46731190542357)) (node (lf 135252279705766) (lf 7822194192156302082076) (lf 135252279705766) (lf 135252279705766)) (node (lf 794719) (lf 981902372954128470) (lf 794719) (lf 794719)) (node (lf 115457138689183988937637950) (lf 115458653700116) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663781805736230924) (lf 1080971125435793466) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11806492703664705601568) (lf 783718700582027304) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1908841) (lf 778300) (lf 1908841) (lf 1908841)) (node (lf 3309861) (lf 114361557778468) (lf 3309861) (lf 3309861)))) (node (node (node (lf 22541666230281) (lf 3178857) (lf 12348784696) (lf 22541666230281)) (node (lf 127555698237606) (lf 774698305040252944) (lf 127555698237606) (lf 127555698237606)) (node (lf 1495254456089477132) (lf 8855392013067104190508) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 141303419347153) (lf 114358336389128) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 11745222795) (lf 4496818200) (lf 8560172056890246201400) (lf 11745222795)) (node (lf 133603213615283) (lf 927840484519739416) (lf 133603213615283) (lf 133603213615283)) (node (lf 1098995421161226388) (lf 954865381221597242) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13872528070710259417144) (lf 9395732492) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 954848892909928580) (lf 94568939520044) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12416622761) (lf 8855247889082935050268) (lf 12416622761) (lf 12416622761)) (node (lf 1925349) (lf 114358336872456) (lf 1925349) (lf 1925349)) (node (lf 8658034785) (lf 114359141892116) (lf 8658034785) (lf 8658034785))) (node (node (lf 778263) (lf 6442999872) (lf 778263) (lf 778263)) (node (lf 1026937276495052932) (lf 837761897721184296) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742795) (lf 15838576735) (lf 7315742795) (lf 7315742795)) (node (lf 3277107) (lf 1098986069003108388) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 101166210285606) (lf 1597575)) (node (lf 6509830161) (lf 1135026965952036954) (lf 6509830161) (lf 6509830161)) (node (lf 15637995717) (lf 9298122875837170237480) (lf 15637995717) (lf 15637995717)) (node (lf 7584194605) (lf 122609506746436) (lf 7584194605) (lf 7584194605))) (node (node (lf 13624254603) (lf 3506553) (lf 13960265798) (lf 13624254603)) (node (lf 1417261) (lf 927820694518611984) (lf 1417261) (lf 1417261)) (node (lf 16174948497) (lf 1080959575597252654) (lf 16174948497) (lf 16174948497)) (node (lf 16846315731) (lf 134149546344456) (lf 16846315731) (lf 16846315731))) (node (node (lf 720655664502898824) (lf 810737553593761820) (lf 1098989367538040892) (lf 720655664502898824)) (node (lf 31339638464533) (lf 1080980466318344216) (lf 31339638464533) (lf 31339638464533)) (node (lf 138003407855819) (lf 116556286296128) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732019261) (lf 114358605021196) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10330428900450345598984) (lf 1135002774548742190) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1126002723126591642) (lf 8855392004271011168284) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7315693637) (lf 882786897200971796) (lf 7315693637) (lf 7315693637)) (node (lf 3326217) (lf 114360349671460) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630683653) (lf 3195219) (lf 108863060230186) (lf 4630683653)) (node (lf 88255274414894044026257412) (lf 927820693310210064) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1044949476048404616) (lf 810742495222071340) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1957999) (lf 122609641062482) (lf 1957999) (lf 1957999))) (node (node (lf 80999653353768227677749252) (lf 138551552344099) (lf 134154512400466) (lf 80999653353768227677749252)) (node (lf 15839109290) (lf 774711497837576216) (lf 15839109290) (lf 15839109290)) (node (lf 133605361344659) (lf 837768494790950964) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104664576213) (lf 9002893888271801679880) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12013723795) (lf 774711505823563816) (lf 114362363379780) (lf 12013723795)) (node (lf 134152768102548) (lf 7600815248872875294748) (lf 134152768102548) (lf 134152768102548)) (node (lf 68725718605853) (lf 963883576398102606) (lf 68725718605853) (lf 68725718605853)) (node (lf 140754468946156) (lf 891794094777729044) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 8043618171440365453450) (lf 102265520652346) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723839311901) (lf 774711499179786280) (lf 68723839311901) (lf 68723839311901)) (node (lf 7986798631) (lf 129757338239012) (lf 7986798631) (lf 7986798631)) (node (lf 3244315) (lf 15838576676) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 11945869362) (lf 13355786375)) (node (lf 22542605918217) (lf 6346436645261274316816) (lf 22542605918217) (lf 22542605918217)) (node (lf 5033730061) (lf 927836086473326636) (lf 5033730061) (lf 5033730061)) (node (lf 8855513644349823500462) (lf 7453115184498247565320) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1140973575) (lf 107212048367632) (lf 891810588928819250) (lf 1140973575)) (node (lf 96218677297294) (lf 954857684640038936) (lf 96218677297294) (lf 96218677297294)) (node (lf 64327135043605) (lf 9298113875234985246772) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023667) (lf 882782497342259212) (lf 2023667) (lf 2023667))) (node (node (lf 83418980840616371656237074) (lf 810742501865848876) (lf 114362766032970) (lf 83418980840616371656237074)) (node (lf 1515577) (lf 9297933718055750565916) (lf 1515577) (lf 1515577)) (node (lf 1827035) (lf 1135026961187078234) (lf 1827035) (lf 1827035)) (node (lf 2105567) (lf 801722101559345172) (lf 2105567) (lf 2105567))) (node (node (lf 720662262378037388) (lf 1135014320964337722) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 581699) (lf 810740296198815784) (lf 581699) (lf 581699)) (node (lf 13282196222757368004648) (lf 13288333382) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3309863) (lf 107756703416356) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9740061028098951421956) (lf 3285391) (lf 13153894460) (lf 9740061028098951421956)) (node (lf 127555698237576) (lf 9297933711458680799248) (lf 127555698237576) (lf 127555698237576)) (node (lf 12322920488879339946054) (lf 1080958476085887020) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 1085498367919587536) (lf 91268592222216) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 13892968591) (lf 117660831105048) (lf 114361558073400) (lf 13892968591)) (node (lf 16308920467) (lf 98964099989528) (lf 16308920467) (lf 16308920467)) (node (lf 12618104422856248672278) (lf 1135009369000771642) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8389615675) (lf 13959790604) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237015) (lf 94568939716652) (lf 1237015) (lf 1237015)) (node (lf 67624059232307) (lf 7600896313666168111132) (lf 67624059232307) (lf 67624059232307)) (node (lf 1925351) (lf 1062924286098661384) (lf 1925351) (lf 1925351)) (node (lf 8657838145) (lf 7453367392674450538516) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319063) (lf 8053588003) (lf 1319063) (lf 1319063)) (node (lf 12027664488512300269574) (lf 963862685005905960) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040960235) (lf 882803389875388466) (lf 16040960235) (lf 16040960235)) (node (lf 3391803) (lf 1098987168514752548) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155655) (lf 3375425) (lf 13959397412) (lf 155655)) (node (lf 1237135) (lf 963883583041880142) (lf 1237135) (lf 1237135)) (node (lf 15503843527) (lf 1134999473396121640) (lf 15503843527) (lf 15503843527)) (node (lf 16040943787) (lf 114361558097976) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731907717) (lf 3506545) (lf 15570108476) (lf 9731907717)) (node (lf 102816082665643) (lf 810727104206766096) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912858300559) (lf 1135001672419835948) (lf 114912858300559) (lf 114912858300559)) (node (lf 8255348851) (lf 8560036922513145774088) (lf 8255348851) (lf 8255348851))) (node (node (lf 1224988445433233416) (lf 131954482479128) (lf 909834881834975292) (lf 1224988445433233416)) (node (lf 31339638579221) (lf 116553870213144) (lf 31339638579221) (lf 31339638579221)) (node (lf 16577650887) (lf 1135009369001033786) (lf 16577650887) (lf 16577650887)) (node (lf 16980599019) (lf 801717703512834060) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642899) (lf 95668450885678) (lf 14429642899) (lf 14429642899)) (node (lf 67623924949035) (lf 9297996768450533867548) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925315) (lf 14966423564) (lf 1925315) (lf 1925315)) (node (lf 3195139) (lf 909808494763917332) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597587) (lf 3162443) (lf 127554489745446) (lf 1597587)) (node (lf 319523) (lf 138549404860512) (lf 319523) (lf 319523)) (node (lf 1630345) (lf 92367030583336) (lf 1630345) (lf 1630345)) (node (lf 139104127639725) (lf 1062972120760156228) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13624500363) (lf 3416479) (lf 13556744266) (lf 13624500363)) (node (lf 59927477723179) (lf 774704900767711256) (lf 59927477723179) (lf 59927477723179)) (node (lf 102158438020456222141603906) (lf 954858786567913518) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66528306159701) (lf 936849886690082824) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 936836693155217544) (lf 107212853215260) (lf 127550328897596) (lf 936836693155217544)) (node (lf 64325524299797) (lf 131948912312344) (lf 64325524299797) (lf 64325524299797)) (node (lf 999919527894007962) (lf 119853210615872) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 68726792364093) (lf 936856484028383244) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6107389979) (lf 98960543318068) (lf 6107389979) (lf 6107389979)) (node (lf 33539064504365) (lf 981870488727535644) (lf 33539064504365) (lf 33539064504365)) (node (lf 15906709733) (lf 778276) (lf 15906709733) (lf 15906709733)) (node (lf 3490065) (lf 114360618139684) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10000375941) (lf 3424599) (lf 134151828045866) (lf 10000375941)) (node (lf 96218610196615) (lf 1080943082922508304) (lf 96218610196615) (lf 96218610196615)) (node (lf 58829979639883) (lf 810742497369554988) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960527) (lf 134155385569396) (lf 7449960527) (lf 7449960527))) (node (node (lf 95117487743109) (lf 783715955024183312) (lf 134155988795496) (lf 95117487743109)) (node (lf 1433647) (lf 927833887449874456) (lf 1433647) (lf 1433647)) (node (lf 8929206034056095482002) (lf 981883680853590068) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664330421) (lf 114358336847880) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7748434236364146507923) (lf 107213658521640) (lf 1062957271447470148) (lf 7748434236364146507923)) (node (lf 16577405095) (lf 8855193845887406506012) (lf 16577405095) (lf 16577405095)) (node (lf 6510321693) (lf 981901273442500692) (lf 6510321693) (lf 6510321693)) (node (lf 1056879) (lf 97866467393556) (lf 1056879) (lf 1056879))) (node (node (lf 51131384569877) (lf 963872585778118714) (lf 51131384569877) (lf 51131384569877)) (node (lf 95509714816837451367415836) (lf 774711502937882664) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15638257831) (lf 122606687322150) (lf 15638257831) (lf 15638257831)) (node (lf 3359007) (lf 891810587452260388) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13356032135) (lf 3490145) (lf 129754318340146) (lf 13356032135)) (node (lf 31338833158153) (lf 7600815242275805528080) (lf 31338833158153) (lf 31338833158153)) (node (lf 6241689613) (lf 94566053576748) (lf 6241689613) (lf 6241689613)) (node (lf 1657395039200723052) (lf 9002677715489687502856) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 3154239495) (lf 95668450738200) (lf 882806686598266936) (lf 3154239495)) (node (lf 1466419) (lf 810743593928343576) (lf 1466419) (lf 1466419)) (node (lf 134704470319301) (lf 1080962874132398132) (lf 134704470319301) (lf 134704470319301)) (node (lf 66528440295481) (lf 8560036924712169029644) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 117108525670547) (lf 107213926957100) (lf 127557308317788) (lf 117108525670547)) (node (lf 66524279119913) (lf 783712105122873372) (lf 66524279119913) (lf 66524279119913)) (node (lf 12987084341976450695200) (lf 1135039055815180400) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1153058960071049438) (lf 828743699323617300) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 270363) (lf 116561319460928) (lf 270363) (lf 270363)) (node (lf 1663171) (lf 8855247895680004816936) (lf 1663171) (lf 1663171)) (node (lf 15638257833) (lf 1827024) (lf 15638257833) (lf 15638257833)) (node (lf 3375405) (lf 134148203708452) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 127550328897572) (lf 1138821)) (node (lf 2214830097) (lf 981902379597906006) (lf 2214830097) (lf 2214830097)) (node (lf 15503777927) (lf 9298086847040151207976) (lf 15503777927) (lf 15503777927)) (node (lf 9224444023324234301610) (lf 14966980668) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2885787659) (lf 3309941) (lf 111063828348996) (lf 2885787659)) (node (lf 129205167038635) (lf 9297996761853464100880) (lf 129205167038635) (lf 129205167038635)) (node (lf 8191291231262545068174) (lf 810743598491795502) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7718199347) (lf 101164197019656) (lf 7718199347) (lf 7718199347))) (node (node (lf 79724190736521) (lf 138551552344088) (lf 1062957271447273532) (lf 79724190736521)) (node (lf 64325524299827) (lf 131948912050200) (lf 64325524299827) (lf 64325524299827)) (node (lf 1761493) (lf 113256140750912) (lf 1761493) (lf 1761493)) (node (lf 16846315707) (lf 936849886958518284) (lf 16846315707) (lf 16846315707))) (node (node (lf 13745439023113) (lf 963877534318641198) (lf 13745439023113) (lf 13745439023113)) (node (lf 102816351084699) (lf 1080949679992602652) (lf 102816351084699) (lf 102816351084699)) (node (lf 8929278100447367282850) (lf 76972190040076) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 1098992668220751892) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 3490125) (lf 882796790993616934) (lf 1409359877)) (node (lf 1400995) (lf 702640708586242064) (lf 1400995) (lf 1400995)) (node (lf 14027366537) (lf 1134999473396580392) (lf 14027366537) (lf 14027366537)) (node (lf 139104127590573) (lf 1062958370959122502) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1140957189) (lf 3383707) (lf 14094565458) (lf 1140957189)) (node (lf 59926403915789) (lf 85766202163224) (lf 59926403915789) (lf 59926403915789)) (node (lf 120410953392339) (lf 1135002771931463726) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528306045013) (lf 114358336585736) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5570207763) (lf 89620667432988) (lf 891820484533469252) (lf 5570207763)) (node (lf 134702322573461) (lf 1135039055815114776) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332555817045) (lf 131948912312384) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672121417788) (lf 909804096717406220) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550643867) (lf 98966986031156) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860077) (lf 1134992876326617116) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443547845) (lf 107758515421220) (lf 16443547845) (lf 16443547845)) (node (lf 3195157) (lf 491556) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1105927) (lf 3359067) (lf 882798991627550762) (lf 1105927)) (node (lf 11745419399) (lf 6641530507245635469328) (lf 11745419399) (lf 11745419399)) (node (lf 1053962173398212802) (lf 837764092986343468) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194319) (lf 1062977062656868447) (lf 16175194319) (lf 16175194319))) (node (node (lf 702640716170477700) (lf 107212047908880) (lf 882803388063383602) (lf 702640716170477700)) (node (lf 11142328850567594852390) (lf 92367030124568) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51132995624981) (lf 1135006070465888308) (lf 51132995624981) (lf 51132995624981)) (node (lf 1103514964915290292) (lf 1044909887320719368) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 46731190509587) (lf 92369916264488) (lf 9003074065242245660740) (lf 46731190509587)) (node (lf 16577355927) (lf 6862963500321660567580) (lf 16577355927) (lf 16577355927)) (node (lf 68725718556701) (lf 1135023662652194900) (lf 68725718556701) (lf 68725718556701)) (node (lf 974959) (lf 108861583835156) (lf 974959) (lf 974959))) (node (node (lf 85837127663781805736280084) (lf 102265520914490) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516143) (lf 783718698434543656) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 1062972119015325738) (lf 16577781927) (lf 16577781927)) (node (lf 3178789) (lf 1098976173398310948) (lf 3178789) (lf 3178789)))) (node (node (node (lf 22541129293831) (lf 3195235) (lf 111063023042616) (lf 22541129293831)) (node (lf 101716168335497) (lf 9297915697060171284496) (lf 101716168335497) (lf 101716168335497)) (node (lf 1495245658788495372) (lf 927836089292013612) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 132507192107217) (lf 828737101985251336) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9731956871) (lf 107214866432024) (lf 1098979471933276216) (lf 9731956871)) (node (lf 12148170899) (lf 1135002771930857496) (lf 12148170899) (lf 12148170899)) (node (lf 14295802005) (lf 9298239976024551850036) (lf 14295802005) (lf 14295802005)) (node (lf 113643749955258445950943288) (lf 765688908641288204) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 117110136348821) (lf 963864889196724268) (lf 1062977062656868444) (lf 117110136348821)) (node (lf 66524816023577) (lf 7822230220953321111580) (lf 66524816023577) (lf 66524816023577)) (node (lf 942181) (lf 9127583752) (lf 942181) (lf 942181)) (node (lf 8658067553) (lf 9002839851673342902292) (lf 8658067553) (lf 8658067553))) (node (node (lf 221207) (lf 119859854393408) (lf 221207) (lf 221207)) (node (lf 11953940565910645915652) (lf 7600896320263237877800) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175145129) (lf 1826908) (lf 16175145129) (lf 16175145129)) (node (lf 3506479) (lf 107758314094628) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1138823) (lf 3195205) (lf 1099005860212703268) (lf 1138823)) (node (lf 4362346521) (lf 1135024766928781398) (lf 4362346521) (lf 4362346521)) (node (lf 8486466157489704943750) (lf 954855488033030184) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584194661) (lf 909834883244310596) (lf 7584194661) (lf 7584194661))) (node (node (lf 9597722763) (lf 3408249) (lf 127556503011396) (lf 9597722763)) (node (lf 8633859947400709554314) (lf 1080943082922835984) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16174948559) (lf 927837185984954414) (lf 16174948559) (lf 16174948559)) (node (lf 16443662515) (lf 9127559176) (lf 16443662515) (lf 16443662515))) (node (node (lf 114908697043081) (lf 774708756574732316) (lf 114362765885500) (lf 114908697043081)) (node (lf 33538930286629) (lf 113257751363608) (lf 33538930286629) (lf 33538930286629)) (node (lf 104575551798932480008470554) (lf 963886874261880896) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 9298289549712696230074) (lf 9002839847275296391180) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10330320810210796666888) (lf 1080959579020197934) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 137451504287914) (lf 927827293198991388) (lf 137451504287914) (lf 137451504287914)) (node (lf 7047258181) (lf 9932890132) (lf 7047258181) (lf 7047258181)) (node (lf 3178761) (lf 11140382756) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3457359) (lf 101166478721066) (lf 2483134469)) (node (lf 88255274414894044227608610) (lf 810727101253746704) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1712265) (lf 783720901215895596) (lf 1712265) (lf 1712265)) (node (lf 1135039063399415980) (lf 111057050501194) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1946263557) (lf 13086515224) (lf 16376266868) (lf 1946263557)) (node (lf 11068532865973856010252) (lf 1080949679992307736) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 133605361377491) (lf 8043618184630142189620) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676557187077582389300) (lf 936856483759947784) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10403094675) (lf 107212853674012) (lf 909834883042984004) (lf 10403094675)) (node (lf 1098979476296319124) (lf 6641584557038233780252) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6241869909) (lf 1135039055815114816) (lf 6241869909) (lf 6241869909)) (node (lf 1153060609606975724) (lf 1062926485121892364) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12550627467) (lf 107214464286772) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311925) (lf 6420241649148895789096) (lf 68723839311925) (lf 68723839311925)) (node (lf 7047274567) (lf 6376095780) (lf 7047274567) (lf 7047274567)) (node (lf 3424537) (lf 14093533220) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9597689991) (lf 3178845) (lf 1062963872678117418) (lf 9597689991)) (node (lf 8486285992611741450374) (lf 702640713149677584) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8634058124478159274122) (lf 8855274919476792344620) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 76974940848136) (lf 16040911055) (lf 16040911055))) (node (node (lf 774704907479523460) (lf 107212048171024) (lf 936856486578520114) (lf 774704907479523460)) (node (lf 96218744414351) (lf 837764092583575576) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327672045637) (lf 954862083492184116) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147495) (lf 9395535884) (lf 8121147495) (lf 8121147495))) (node (node (lf 29138736029701) (lf 92369916461096) (lf 1062963874557165638) (lf 29138736029701)) (node (lf 135252279705750) (lf 774704904257503260) (lf 135252279705750) (lf 135252279705750)) (node (lf 778331) (lf 1080981565830070358) (lf 778331) (lf 778331)) (node (lf 2105595) (lf 9932865556) (lf 2105595) (lf 2105595))) (node (node (lf 86322065875085) (lf 102265521111098) (lf 86322065875085) (lf 86322065875085)) (node (lf 11806492703664705568800) (lf 783718702192640040) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66528037642341) (lf 1826876) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326245) (lf 101161244229668) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740061023700435124228) (lf 3211625) (lf 127555697705016) (lf 9740061023700435124228)) (node (lf 127554691580040) (lf 7822194185559232315408) (lf 127554691580040) (lf 127554691580040)) (node (lf 1695823) (lf 9298113870836938735660) (lf 1695823) (lf 1695823)) (node (lf 141303419314385) (lf 74772964999176) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 13892706443) (lf 13086752792) (lf 9002893914660080746552) (lf 13892706443)) (node (lf 133602810945683) (lf 954862082686615576) (lf 133602810945683) (lf 133602810945683)) (node (lf 1761367) (lf 102261024358458) (lf 1761367) (lf 1761367)) (node (lf 13872528070710125199416) (lf 107761535320076) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 954862087519248530) (lf 107213927219244) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12416614568) (lf 810733702887145500) (lf 12416614568) (lf 12416614568)) (node (lf 1990885) (lf 122609506254856) (lf 1990885) (lf 1990885)) (node (lf 8658034753) (lf 945837291111677972) (lf 8658034753) (lf 8658034753))) (node (node (lf 778255) (lf 13087014976) (lf 778255) (lf 778255)) (node (lf 1630279) (lf 9297996775047603634216) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 15839518828) (lf 7315742763) (lf 7315742763)) (node (lf 3309875) (lf 909835981346619428) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204363) (lf 3162439) (lf 11140562982) (lf 1204363)) (node (lf 6510092321) (lf 131952334995552) (lf 6510092321) (lf 6510092321)) (node (lf 1712327) (lf 981877084186689576) (lf 1712327) (lf 1712327)) (node (lf 8389501029) (lf 945863680263340100) (lf 8389501029) (lf 8389501029))) (node (node (lf 11476787339) (lf 3539321) (lf 13288308806) (lf 11476787339)) (node (lf 33538124898341) (lf 981863890047156240) (lf 33538124898341) (lf 33538124898341)) (node (lf 131955422773392) (lf 95665565204526) (lf 131955422773392) (lf 131955422773392)) (node (lf 16846315699) (lf 801715506637062152) (lf 16846315699) (lf 16846315699))) (node (node (lf 7674566190327676371080) (lf 878300893853155356) (lf 13959397436) (lf 7674566190327676371080)) (node (lf 64325255864357) (lf 116556286296088) (lf 64325255864357) (lf 64325255864357)) (node (lf 120410684874907) (lf 1135023662652096576) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926889558077) (lf 76971988451340) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10330428900450345582600) (lf 1135014320159031342) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 35738222026805) (lf 9298113862040845713436) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315693605) (lf 114359142178836) (lf 7315693605) (lf 7315693605)) (node (lf 3178765) (lf 91265639432228) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630814725) (lf 3277139) (lf 13960036394) (lf 4630814725)) (node (lf 1368103) (lf 954842291477086224) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 7600869300864496861228) (lf 1663051) (lf 1663051)) (node (lf 7584211051) (lf 13959422044) (lf 7584211051) (lf 7584211051))) (node (node (lf 86321394720907) (lf 89619861536784) (lf 15570108508) (lf 86321394720907)) (node (lf 129753983303820) (lf 783718697226534936) (lf 129753983303820) (lf 129753983303820)) (node (lf 8929206034056162730178) (lf 9297996781644673400884) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104664576181) (lf 8560181037701221892104) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161207443) (lf 783718705078321192) (lf 1062963874422947908) (lf 14161207443)) (node (lf 12416606375) (lf 7822176177757792567324) (lf 12416606375) (lf 12416606375)) (node (lf 6510321749) (lf 981897974907617358) (lf 6510321749) (lf 6510321749)) (node (lf 139105000128748) (lf 114359141695508) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 1286173) (lf 107214866481210) (lf 1286173) (lf 1286173)) (node (lf 33538661785629) (lf 7600833269868454576168) (lf 33538661785629) (lf 33538661785629)) (node (lf 6912794663) (lf 882796792805621798) (lf 6912794663) (lf 6912794663)) (node (lf 3375389) (lf 16375513124) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208351879) (lf 3375457) (lf 107764085456946) (lf 11208351879)) (node (lf 57727112241189) (lf 6420223621556246741008) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315628107) (lf 954857684640202796) (lf 7315628107) (lf 7315628107)) (node (lf 1974385) (lf 8559919828922833928200) (lf 1974385) (lf 1974385))) (node (node (lf 3154255887) (lf 1134996725959720976) (lf 9002902918560800620594) (lf 3154255887)) (node (lf 130853629149350) (lf 94564442800152) (lf 130853629149350) (lf 130853629149350)) (node (lf 12544308438262509879316) (lf 963869282746941492) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16577781975) (lf 909804095509135372) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980840614172431630340) (lf 837764099630121004) (lf 1062963874825601098) (lf 83418980840614172431630340)) (node (lf 35737953542185) (lf 6641611578635998052380) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827031) (lf 1135026961187274842) (lf 1827031) (lf 1827031)) (node (lf 2056439) (lf 7231925398996240449556) (lf 2056439) (lf 2056439))) (node (node (lf 87971467575444) (lf 113260637044800) (lf 87971467575444) (lf 87971467575444)) (node (lf 614467) (lf 7600869298665473605672) (lf 614467) (lf 614467)) (node (lf 13282196226605860044840) (lf 13556768842) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3326247) (lf 111055640952868) (lf 3326247) (lf 3326247)))) (node (node (node (lf 92918464454791) (lf 3375473) (lf 13288128572) (lf 92918464454791)) (node (lf 1400875) (lf 783705504295010320) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339945998) (lf 94566053838892) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1153054011731837136) (lf 6789149491433807593480) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 7600842263877932630150) (lf 119859854393368) (lf 1044949475108126776) (lf 7600842263877932630150)) (node (lf 8929061900174174208146) (lf 1135006070465789976) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 12618104422856248573974) (lf 9298086856935755857978) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8255332443) (lf 9395994636) (lf 8255332443) (lf 8255332443))) (node (node (lf 1677910035) (lf 107213927415852) (lf 1677910035) (lf 1677910035)) (node (lf 33539064422427) (lf 7822257242551085383708) (lf 33539064422427) (lf 33539064422427)) (node (lf 1990887) (lf 1062972116733624328) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 882786896999645204) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319055) (lf 10939727936) (lf 1319055) (lf 1319055)) (node (lf 12027736546106338197510) (lf 981877083783823400) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846266603) (lf 97862910967858) (lf 16846266603) (lf 16846266603)) (node (lf 3506491) (lf 114362765885476) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155659) (lf 3408193) (lf 127557308317732) (lf 155659)) (node (lf 999887088542466190) (lf 113262784675918) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 13893165191) (lf 7822347321140702724136) (lf 13893165191) (lf 13893165191)) (node (lf 16846250187) (lf 101161445851192) (lf 16846250187) (lf 16846250187))) (node (node (lf 11342520453) (lf 3539313) (lf 15838576700) (lf 11342520453)) (node (lf 96218878664843) (lf 810727105817378832) (lf 96218878664843) (lf 96218878664843)) (node (lf 131405666967695) (lf 810743594733699118) (lf 131405666967695) (lf 131405666967695)) (node (lf 7852679251) (lf 93467615510536) (lf 7852679251) (lf 7852679251))) (node (node (lf 1224996691971784716) (lf 10939727896) (lf 114362363183164) (lf 1224996691971784716)) (node (lf 64325255864371) (lf 117653516058648) (lf 64325255864371) (lf 64325255864371)) (node (lf 14430036119) (lf 9298239979323086733370) (lf 14430036119) (lf 14430036119)) (node (lf 16980599003) (lf 9002812825677532119052) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237127) (lf 107214061174830) (lf 1237127) (lf 1237127)) (node (lf 94905178124558541550665754) (lf 927827290380304412) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925283) (lf 882782499154460684) (lf 1925283) (lf 1925283)) (node (lf 3219847) (lf 8707773011286746021908) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7158066364012550996100) (lf 3342667) (lf 134151559610406) (lf 7158066364012550996100)) (node (lf 352291) (lf 138551552344160) (lf 352291) (lf 352291)) (node (lf 15637995657) (lf 1134999473396383784) (lf 15637995657) (lf 15637995657)) (node (lf 139104396091621) (lf 114362497622086) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7453250302387237781643) (lf 3506557) (lf 127556905664586) (lf 7453250302387237781643)) (node (lf 59926403964941) (lf 783712100156669976) (lf 59926403964941) (lf 59926403964941)) (node (lf 102157552558725185994768402) (lf 1080959575597514798) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727329415221) (lf 828737104401334280) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1204243) (lf 927848736091652124) (lf 129749620588604) (lf 1204243)) (node (lf 64324987297813) (lf 8053850136) (lf 64324987297813) (lf 64324987297813)) (node (lf 1126021967331868826) (lf 1080983764853276736) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 114852675792889672658419804) (lf 882782498953134092) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85232590957988797898440714) (lf 107214463828020) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 33539064504349) (lf 9298140883638609985564) (lf 33539064504349) (lf 33539064504349)) (node (lf 16443580645) (lf 1826852) (lf 16443580645) (lf 16443580645)) (node (lf 3522833) (lf 93464662720548) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221601413) (lf 3473751) (lf 114360618287146) (lf 13221601413)) (node (lf 127005338443943) (lf 79172890460176) (lf 127005338443943) (lf 127005338443943)) (node (lf 99740291233317385788735498) (lf 8855247897879028072492) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449731119) (lf 1062972121699680338) (lf 7449731119) (lf 7449731119))) (node (node (lf 95118293082253) (lf 810737552788455440) (lf 134156257230956) (lf 95118293082253)) (node (lf 25841409253391) (lf 954855485616750616) (lf 25841409253391) (lf 25841409253391)) (node (lf 1744981) (lf 98962489475124) (lf 1744981) (lf 1744981)) (node (lf 1135041812513980628) (lf 1044949471886901256) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1220629) (lf 927833887449874467) (lf 1098986069003305028) (lf 1220629)) (node (lf 16577405079) (lf 756690507358601244) (lf 16577405079) (lf 16577405079)) (node (lf 68725987057693) (lf 9298140914424935563348) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056863) (lf 101165002326036) (lf 1056863) (lf 1056863))) (node (node (lf 51131384569869) (lf 963877535123947578) (lf 51131384569869) (lf 51131384569869)) (node (lf 95509714830349899516968988) (lf 9297933724652820332584) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16040911047) (lf 1062972118746890278) (lf 16040911047) (lf 16040911047)) (node (lf 3473695) (lf 114361155076132) (lf 3473695) (lf 3473695)))) (node (node (node (lf 7305658333200028598407) (lf 3514795) (lf 12348522552) (lf 7305658333200028598407)) (node (lf 57728185999397) (lf 7822176171160722800656) (lf 57728185999397) (lf 57728185999397)) (node (lf 7315431437) (lf 1135001672419377196) (lf 7315431437) (lf 7315431437)) (node (lf 1657395039200723048) (lf 747672307484622856) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5301723143) (lf 107214061027352) (lf 114361557811256) (lf 5301723143)) (node (lf 11289920812058490978322) (lf 95661806960664) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 117112149942421) (lf 98964100350004) (lf 117112149942421) (lf 117112149942421)) (node (lf 70926621122665) (lf 93467883945996) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 117110136283283) (lf 927836092177694764) (lf 129756331606108) (lf 117110136283283)) (node (lf 66524279119897) (lf 9297942725255005323292) (lf 66524279119897) (lf 66524279119897)) (node (lf 12987084341976450695200) (lf 630578720997998600) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105473) (lf 7231952420594004721684) (lf 2105473) (lf 2105473))) (node (node (lf 270359) (lf 117658683621440) (lf 270359) (lf 270359)) (node (lf 1728707) (lf 810740299956912168) (lf 1728707) (lf 1728707)) (node (lf 16175145189) (lf 14093639762) (lf 16175145189) (lf 16175145189)) (node (lf 3391789) (lf 891820483057057828) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 129749620588580) (lf 1204357)) (node (lf 4362346525) (lf 117658683703382) (lf 4362346525) (lf 4362346525)) (node (lf 127008023109831) (lf 7896161319033439420456) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941613) (lf 6376095804) (lf 1941613) (lf 1941613))) (node (node (lf 5033271307) (lf 3342709) (lf 13960249412) (lf 5033271307)) (node (lf 102816082649227) (lf 954842291477413904) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092566125297806) (lf 9297969756748374245422) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577896691) (lf 9127297032) (lf 16577896691) (lf 16577896691))) (node (node (lf 114908697059469) (lf 756690501989851164) (lf 1098986069003108412) (lf 114908697059469)) (node (lf 29140480991253) (lf 8053587992) (lf 29140480991253) (lf 29140480991253)) (node (lf 1753300) (lf 1080977167783411776) (lf 1753300) (lf 1753300)) (node (lf 16846250203) (lf 7748461250260765179916) (lf 16846250203) (lf 16846250203))) (node (node (lf 31337759301641) (lf 981880387217866798) (lf 31337759301641) (lf 31337759301641)) (node (lf 138001260109979) (lf 85769960554524) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876069) (lf 1062926485121916940) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 1044916484390486036) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483101701) (lf 3539277) (lf 1044926379994873894) (lf 2483101701)) (node (lf 1466531) (lf 756683904919994384) (lf 1466531) (lf 1466531)) (node (lf 1908933) (lf 6641611587432091074604) (lf 1908933) (lf 1908933)) (node (lf 1135039063399416036) (lf 1062972120894373958) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 24740957921293) (lf 3441023) (lf 1704028) (lf 24740957921293)) (node (lf 59927477723149) (lf 927827290380009496) (lf 59927477723149) (lf 59927477723149)) (node (lf 133605361361107) (lf 837768491032854580) (lf 133605361361107) (lf 133605361361107)) (node (lf 66528305913909) (lf 74772965195784) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5570453523) (lf 107212853477404) (lf 8707755023276515573828) (lf 5570453523)) (node (lf 134702591025301) (lf 138546787581976) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510321755) (lf 8053850176) (lf 6510321755) (lf 6510321755)) (node (lf 114852675792886373586534460) (lf 8707773006888699510796) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698127515) (lf 107214464090164) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860061) (lf 1080949680529866780) (lf 68723570860061) (lf 68723570860061)) (node (lf 1099008067021611204) (lf 111057050353700) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3277077) (lf 13153894436) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2617319431) (lf 3391835) (lf 8707746001783609655338) (lf 2617319431)) (node (lf 15503581351) (lf 6862891436130552741904) (lf 15503581351) (lf 15503581351)) (node (lf 981897982089117834) (lf 7600896322462261133356) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194287) (lf 1099008066416705644) (lf 16175194287) (lf 16175194287))) (node (node (lf 774698310208405636) (lf 963859940119330832) (lf 909824986230259762) (lf 774698310208405636)) (node (lf 11142328850567594852366) (lf 1134999473395925016) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135158341) (lf 927840485727911988) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135041811574325428) (lf 1098953083654471688) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 15944596496389) (lf 92365419733032) (lf 936859786455629894) (lf 15944596496389)) (node (lf 16577257623) (lf 774704902110019612) (lf 16577257623) (lf 16577257623)) (node (lf 8389369885) (lf 1080980466855444564) (lf 8389369885) (lf 8389369885)) (node (lf 974943) (lf 111060607123476) (lf 974943) (lf 974943))) (node (node (lf 85837127663781805736280076) (lf 107214866743354) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806492703664705601592) (lf 7600842277067709333544) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15503777959) (lf 14966734898) (lf 15503777959) (lf 15503777959)) (node (lf 3195173) (lf 101159096746020) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13745036271621) (lf 3309923) (lf 13960151096) (lf 13745036271621)) (node (lf 128105521160359) (lf 6641602564839673528336) (lf 128105521160359) (lf 128105521160359)) (node (lf 1495254454881517580) (lf 9298086849239174463532) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 141303419347177) (lf 74770817515528) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11745239183) (lf 4295254040) (lf 936856486981173304) (lf 11745239183)) (node (lf 16308936883) (lf 837768490630152216) (lf 16308936883) (lf 16308936883)) (node (lf 16443416725) (lf 1135006070466347060) (lf 16443416725) (lf 16443416725)) (node (lf 13872528070710259515448) (lf 97865930522636) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 117110136283269) (lf 981879287706239020) (lf 117110136283269) (lf 117110136283269)) (node (lf 66524279021593) (lf 8043591149838238384156) (lf 66524279021593) (lf 66524279021593)) (node (lf 106994141370981130044981282) (lf 828737104602660872) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067521) (lf 891794094777925652) (lf 8658067521) (lf 8658067521))) (node (node (lf 221199) (lf 6442975267) (lf 221199) (lf 221199)) (node (lf 15369674949) (lf 7822257249148155150376) (lf 15369674949) (lf 15369674949)) (node (lf 1080992019110461608) (lf 15570108511) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3162419) (lf 1044942872669356068) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 93469628776486) (lf 1204359)) (node (lf 6509830169) (lf 119859854442586) (lf 6509830169) (lf 6509830169)) (node (lf 14027382981) (lf 9298113868637915480104) (lf 14027382981) (lf 14027382981)) (node (lf 8389533805) (lf 1004413780731969604) (lf 8389533805) (lf 8389533805))) (node (node (lf 10403029131) (lf 3424633) (lf 129755526299716) (lf 10403029131)) (node (lf 8633913990596238000266) (lf 79172890787856) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027448465) (lf 954858784151830574) (lf 14027448465) (lf 14027448465)) (node (lf 16577880275) (lf 127552476479496) (lf 16577880275) (lf 16577880275))) (node (node (lf 114909770817677) (lf 783715955829489692) (lf 111056849027132) (lf 114909770817677)) (node (lf 33538930286613) (lf 1135020364117164056) (lf 33538930286613) (lf 33538930286613)) (node (lf 104576584825608357357961242) (lf 116554675683392) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2072701) (lf 882782497342455820) (lf 2072701) (lf 2072701))) (node (node (lf 10330428900450345598996) (lf 95668451344430) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 137451504287898) (lf 8043735265026314502172) (lf 137451504287898) (lf 137451504287898)) (node (lf 7047258149) (lf 14966489108) (lf 7047258149) (lf 7047258149)) (node (lf 3211529) (lf 828753594659684388) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3490127) (lf 11408998442) (lf 4630618117)) (node (lf 88255274378863047984037892) (lf 837748699420622864) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638077577) (lf 9297942734051098345516) (lf 15638077577) (lf 15638077577)) (node (lf 1135037413930598572) (lf 1062960569982378058) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 3020005381) (lf 94568939282476) (lf 14093615186) (lf 3020005381)) (node (lf 130303739125901) (lf 85769960259608) (lf 130303739125901) (lf 130303739125901)) (node (lf 120410953375891) (lf 837768493180338228) (lf 120410953375891) (lf 120410953375891)) (node (lf 112434528969722038816768052) (lf 882780299929878536) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12013707411) (lf 1134996726765027356) (lf 8707773037675025088580) (lf 12013707411)) (node (lf 1098979476296319124) (lf 6862945485923151052828) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8389369947) (lf 138546787582016) (lf 8389369947) (lf 8389369947)) (node (lf 1153060609606975724) (lf 9932406804) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14698111115) (lf 1135006073083625524) (lf 14698111115) (lf 14698111115)) (node (lf 35738221912093) (lf 6641602578033813061672) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047274535) (lf 14966030372) (lf 7047274535) (lf 7047274535)) (node (lf 3473689) (lf 753700) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10134560903) (lf 3277149) (lf 1062942977796309034) (lf 10134560903)) (node (lf 1384489) (lf 8855139796094808195088) (lf 1384489) (lf 1384489)) (node (lf 6241738821) (lf 837764096744439852) (lf 6241738821) (lf 6241738821)) (node (lf 16040911023) (lf 6789032397843495747592) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 1080953530431176720) (lf 882803389674061874) (lf 1171471)) (node (lf 131403384971431) (lf 94562295316504) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995510293) (lf 8855392017465150701620) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147479) (lf 828739301008506892) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801155093) (lf 1134999476013858856) (lf 1062958370959097926) (lf 46732801155093)) (node (lf 135252279607446) (lf 8855211860285916020764) (lf 135252279607446) (lf 135252279607446)) (node (lf 778327) (lf 1080983764853325914) (lf 778327) (lf 778327)) (node (lf 2105591) (lf 129752305074196) (lf 2105591) (lf 2105591))) (node (node (lf 88521223348365) (lf 107214866939962) (lf 88521223348365) (lf 88521223348365)) (node (lf 1597507) (lf 9297942731852075089960) (lf 1597507) (lf 1597507)) (node (lf 66528037642281) (lf 13154115652) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162407) (lf 1044936275599491108) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740061028098481635332) (lf 3309929) (lf 129754720993336) (lf 9740061028098481635332)) (node (lf 1044936279962468488) (lf 774698307187736592) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 61028197556295) (lf 963864884700430380) (lf 61028197556295) (lf 61028197556295)) (node (lf 9445818464107210014928) (lf 1044909887320260616) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 11745222791) (lf 113262784528408) (lf 891813887463702584) (lf 11745222791)) (node (lf 12550824083) (lf 98962489376792) (lf 12550824083) (lf 12550824083)) (node (lf 65426781003847) (lf 1080966172667019322) (lf 65426781003847) (lf 65426781003847)) (node (lf 2056315) (lf 108861046964236) (lf 2056315) (lf 2056315))) (node (node (lf 954862087049461892) (lf 1080958479508570156) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1531963) (lf 9297969746852769595420) (lf 1531963) (lf 1531963)) (node (lf 1876163) (lf 74773166784520) (lf 1876163) (lf 1876163)) (node (lf 8657969249) (lf 81370034962452) (lf 8657969249) (lf 8657969249))) (node (node (lf 86441664369572614215221262) (lf 131952334995520) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 56630687948871) (lf 927833887450071080) (lf 56630687948871) (lf 56630687948871)) (node (lf 8255266891) (lf 16375513183) (lf 8255266891) (lf 8255266891)) (node (lf 3178809) (lf 108857825738788) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1335435) (lf 3211591) (lf 108862791794726) (lf 1335435)) (node (lf 10805813393) (lf 131954482479200) (lf 10805813393) (lf 10805813393)) (node (lf 15638077639) (lf 981877085797302312) (lf 15638077639) (lf 15638077639)) (node (lf 8389500973) (lf 107758515617860) (lf 8389500973) (lf 8389500973))) (node (node (lf 13624270987) (lf 3187075) (lf 129755660517446) (lf 13624270987)) (node (lf 24741897609229) (lf 9298140877041540218896) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 1135002771931004974) (lf 1728595) (lf 1728595)) (node (lf 16309182643) (lf 9002812823478508863496) (lf 16309182643) (lf 16309182643))) (node (node (lf 936828446616682632) (lf 837759151358033948) (lf 127557308317756) (lf 936828446616682632)) (node (lf 64325255864341) (lf 1135023662652096536) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003407855771) (lf 981902372551442496) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329366109) (lf 1062926485121630220) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269787) (lf 837768497676632116) (lf 1269787) (lf 1269787)) (node (lf 35738222026797) (lf 963856088607408156) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852564549) (lf 81370236551188) (lf 7852564549) (lf 7852564549)) (node (lf 3375377) (lf 1044926379994693668) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9463472261) (lf 3293523) (lf 11409260586) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 963849490866044944) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107553867) (lf 7822230229749414133804) (lf 6107553867) (lf 6107553867)) (node (lf 7584211047) (lf 127557308317791) (lf 7584211047) (lf 7584211047))) (node (node (lf 95117487743115) (lf 107212047581200) (lf 15838576732) (lf 95117487743115)) (node (lf 129753983303820) (lf 810740295393411096) (lf 129753983303820) (lf 129753983303820)) (node (lf 8043744303020015894674) (lf 927840484519837748) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 134706483601589) (lf 936859782294880264) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12013756563) (lf 837761900606865448) (lf 1098992671441977412) (lf 12013756563)) (node (lf 12416606359) (lf 7895963154052764991516) (lf 12416606359) (lf 12416606359)) (node (lf 68725987057749) (lf 1080977167783559246) (lf 68725987057749) (lf 68725987057749)) (node (lf 140754468897004) (lf 81370034765844) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 15944730714125) (lf 927843788759089210) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570810925) (lf 7895981175048344272936) (lf 68723570810925) (lf 68723570810925)) (node (lf 16040927463) (lf 1004410480183771174) (lf 16040927463) (lf 16040927463)) (node (lf 3391773) (lf 828760191729549348) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355835527) (lf 3408225) (lf 13960101938) (lf 13355835527)) (node (lf 31338833174537) (lf 6641584550441164013584) (lf 31338833174537) (lf 31338833174537)) (node (lf 6241738765) (lf 963864884029161516) (lf 6241738765) (lf 6241738765)) (node (lf 62129856946281) (lf 8707493781512778776584) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5301739535) (lf 107212852920344) (lf 9002920932959310135346) (lf 5301739535)) (node (lf 130853629149326) (lf 1080958476085461016) (lf 130853629149326) (lf 130853629149326)) (node (lf 14295916741) (lf 981883681256456244) (lf 14295916741) (lf 14295916741)) (node (lf 2023655) (lf 114358604824588) (lf 2023655) (lf 2023655))) (node (node (lf 83418980840616371454885892) (lf 94562295316515) (lf 1044946171204436042) (lf 83418980840616371454885892)) (node (lf 35737953542169) (lf 783712101364776988) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827023) (lf 131949449314400) (lf 1827023) (lf 1827023)) (node (lf 2056431) (lf 7305712375291212873748) (lf 2056431) (lf 2056431))) (node (node (lf 87971467575436) (lf 113262784528448) (lf 87971467575436) (lf 87971467575436)) (node (lf 680003) (lf 7822230227550390878248) (lf 680003) (lf 680003)) (node (lf 13282196226605860028456) (lf 14966931530) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3162411) (lf 13959135268) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9731907719) (lf 3408241) (lf 13556596796) (lf 9731907719)) (node (lf 32438747504683) (lf 810727102059282448) (lf 32438747504683) (lf 32438747504683)) (node (lf 12322920488879339913230) (lf 1135001672419639340) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1153054011731804368) (lf 747672308961034248) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1187857) (lf 10939531288) (lf 1098992670636671032) (lf 1187857)) (node (lf 1482805) (lf 102258876825624) (lf 1482805) (lf 1482805)) (node (lf 14430134471) (lf 9298113878533520130106) (lf 14430134471) (lf 14430134471)) (node (lf 8255266907) (lf 127552744914956) (lf 8255266907) (lf 8255266907))) (node (node (lf 1677910023) (lf 1135001675037114412) (lf 1677910023) (lf 1677910023)) (node (lf 67624059232299) (lf 837755299040804892) (lf 67624059232299) (lf 67624059232299)) (node (lf 1892547) (lf 122604942032908) (lf 1892547) (lf 1892547)) (node (lf 17249042672) (lf 8707745989688981749780) (lf 17249042672) (lf 17249042672))) (node (node (lf 1269911) (lf 13087211584) (lf 1269911) (lf 1269911)) (node (lf 12027736550504384708614) (lf 92365419708456) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726091) (lf 1062972119552196658) (lf 15906726091) (lf 15906726091)) (node (lf 3178813) (lf 111056849027108) (lf 3178813) (lf 3178813)))))))
set_option maxRecDepth 524288 in
private def p37654 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a361f687e111194a2e3d8888ca513017493f8254a50f16ac1f952858c42189c2c65283836e05e2940c0650b9e105293fc0f701e6009a1f6c3d907d9006e2bf801b04a949f62a9877b0ac949ee7aa908303823bf27dfc1b51f7d49e63bd854102a6498c8ae926ea4e70e8493952778e0e1ce2260c3e7098149d61db92738a8249b2938c0ef236949be10783a1034207323e1c8110f8549b610e924ea4d71c241ca5209a412072a2b4c5530ad149a632586490b19499e2a987730aca1bac932c861112f226444b52638aa608442a08564a4c3031c0f0525f8b8a17ba92ec0590082022a92dc7ef102549661ec803b02ba1efc1f644c18d3e1302926d24d126948fe91f8b8f17060e7c5ac52578efa18ac39b5255a1323d6426890ba8983050c26052538a9614f45d552518efa47b42e6858ca49f154c3bd856523ee462a926c9ff0742275a925c3e50c16163291fd23f18ca0e8462b52498272130a923c017011549162ae850ea487156c2ae84bc8b9b17342e48764a4830a141ca42e784520b9a91fc3ab076e33e291ec2af1da948ee1f38139098148e63848396a3db1df48f6523787ce1302412c8770f33216c3cc47eb904a1faa345c0dd05a116ee2dd868b0ade09043c98870a46b1c241cc5233835a077a918c60b014a0a5a917c7690d561caa916c21f018e0482915c5950bb548a616e8f2d8cae194c2c64f29844e02341414f239e463ca479384591e693ca67918f2d08ae3ca2797c59507d93cb622e8f239e5e3cb42318f22a3df1dac395514588be116c8a248658d221a541ca4819844e024c14147e190b620623d8c85b0f611efe40d87b390061eca19ac77b0742083c0d283cb10ba217c43288ad114a219c3fc87bf101a47bc0e6916f05ca051c1ad83348fb305640e647a384361ddc32183cd01ba0ddc42e8863115a220c3f587a31102489c16881070212199433385b7009e02342fa82830fc222443ec8240a44f190c1e680dd059d0f4e3b683c9043a0ee41e952258ede0f422b3c5530eee159a911c0c701821cfc02e8026a3bb166401791dca4431f7c3e6428181260a023f7c89f0fdd049630d861718fd047e09281fd023d453691085a10b3a4532910cff10b323fca90fc143098948763cb8814a3e70f248f9521b87c6017c07d8414a433009c8ca82fb06a9485e04d844ea42b06bc0d5844ea427157431c80270352081a908c805241f22b43f5520d8aa6159c0e5915d90be44f645287be9e631c14381858c81ab3ecc810825b1d250346068800d01a9095611582549e57026c2284f25a16611648514ec99d9244f479291329d933b2422d84591e613b268ae84671e553afe3038451089a007c385858c9d6b3ad476484591d7d482e2d385eea41307bc08352078e0e1cea902c1a30a313c9623084591e49480e3218666891f157c07d848ea403026c22951ff8e1612bc29351fd8b4a17fc31951fb81de047a8fcc553043a47cc2b391f7901a47d64338864a3e708741ea51f1808a468c01351ef8e0206941c351ed8c921d920f1c55b0e261d920f0c1e103f2078a8f5c31309b604ac0af51e98b2e08e28f3c5bd00a60ffa8f2c25b23c708dc8f0c07511431f3c3cbc8a10f2d477e327867ca3bb088c8edc323055608ea8ecc2230f9a204c439823907da1abc2ed51d78e121d928eac269046d474e3c18812a3a3088c191829d0475473e06581d503ae081a3c6c78d11161ae28e6c6e103160d528e5c66f0cd61d928e4c69d0e260bf28e3c4d3025a057a8e2c5a1064e08ea8e1c21103ee15943e288ad10b947060af91bf8fa21ebe43d87aea37b060436b819b0de646ee3dc8867113546e62778174a36f07f40fd82e10ec20d5a8dac64f05c105e6383852682eb05e40078174a3670264065468187ca46ca33dc67b0eb21a028d9c60b014a11428d8c711072946be2c6865b0d221d928d1c1350266081a3ebd1a30fad123e32c848ea35b157c32c8492a2eb0a947d3473f83aa075c0608207026645d239ec73d0eaa1cfa8bac22b019a009c0ea81d722e91f762af848e8f271e4c3ee51ab8fb6208642d8820a353468484651a78ea6199c4558825915a21f240ec89f10491e0e3c1881ca34b20748d1c89f10e520ae441882aa33f0f848cf47df913e1f7a8d0c45d212520f63c6883c90eb16d41fe47878f0e21d23f9c78d0fe5207e3c3881ea33f16b427883f2a33b227c3eb47f78fae227c3fb47f18fe222443f0519b82164666431919791061e8a31cc1850312009a31ac6390ae618d28cac1870306009a8c9c707035e149a8c8c0dd0211463e30f80b308e1463633e85a50cfd462e1e483d28d9f01f404180268d971b3c2ba86caa3133b9c1569042a30f3b547dd82a71f4146161d28cf2a30707ec0ff81dea30306ac0d78452a2fb0f941f0917d223245fe2339104a2fb118422d910ca1db07f410081de9fb3440c1918fd49f9b3f3478f8465224d3f3623384631e3908de111823686030c047e68fd89e0b3c1476c83111e413f368768fe5060643427dfc75505160e62180cfbf06320c0418a8fcca2f345e418c83151f7945ee0d68396a1db0c1c18e8fc0a1973eb4188905a9fb343b47dfcfd9061a0c8c7df4fd99fb20c2486551799f560c8c83c50ed9f9e432418890eca2ef0d7c1b08908a2eb01841035173808e0fca8b8c2a505563e828b7c21d07a1) (ReplayFast.packedGroup 6 0x1cb49b2c871100d4d8e10c80b326714d861218357040a46d29afc5692532066a9aec777256e4aa29adc2db05c2194c14b53598342073c89e885f0ac54d5e3ea881aa6ab46642b45353a41e1e7a9a8c701087e14629a7c2890c194d3604180c5023d4d2e077835b2696090c0418270a6970d6c12182db05c20a1c3b09349a32a0d5a9a3c0e908fd4d16389852aa68717b433f52eb842202bc95492eb10c607bc8cb8106a68318a42c6533f818a02fc01352e58c824b9299ec0dd26714cee02280cca673462c9798106a66f03b409153318c864cc299ac0ef26670a1416f5331a5f64cbe96c8664a60b185c3b5854f03461be421f872d260a1462996c1b90a514cae39693298f8622a2993c089023d4c962f6867aa64703c40915321834a1c041c4531f834a146298ec27d05794c6e077922ca633016412a531781e2124433f8427884e048a98ac76d0a86187c95c530199964c045f353138b8a0952988c18103354c3e0d78528a61b080408e530b834614ec984c6f90a314c1e2128122a60b200c4535303895a05e2975c21125d54c0657d837506d241ba97fd2d50cc91d160dc87130a5119a6201848c8cc719a43a28662a5fb084495552fb841e4bd297cd2ed25ef20348fa8568a5eb1de48c552f38f4a2032978c55d095a464a977c0ef05bd4bb63bd918aa5d74aa48ae81cea5d303bc96452e7a3ee4aaa972c0df08f94b8e43d8666a5c306840e752df8136034a96ec1cf22ba4aaa96dc7070a514b664078886a5af02e430d82b4a5ab4b3c2b452d38f722032429c8530212323406b80df050a0b7c32c8cd0a5a3190433352cfa3ea2212966c8310f3d4b2e07782852593193c16f52c78cb20b7a962c64705a14b0e3d987c6a58302a495fc60f05791e9e08487a70ccd4af637c8516a577211427d52b9a5564ade39692b590e2217a959d2a923320422958c2631f714abe40691f524f94ab60d78ce0a5131e4442e525180aa015c103478f8f1e1f1291ec5a50bdd466e8cd92a8a44b07dc4365223820e19943d3c7a7110d48363268490a40b005404551f98b4a497a8f6c6f9112147ae7d7859f1f7947a63b68547255547962678f4a8ffb1ff43b6854723ea4aaa8ecc49b0cf5474632782dca39f050c34f82fca38b21c439751c38e5616643965191845649428b7c045244545162cf91d89e5f01148e743358a660cd275fc553238516ee11285ba9167084490648b1805e4792457c22b251115963b98564915b0f248fc48ab88c24512452c0311e5d228e38291ec913f0aac91e468b879a1a2a44cc3c924490a062fc828091231554902487587b621d2445c0392389220e2d091d09103088c8f4486787ca3afa42dc03b23d508ce111823287ab0f241ea42cf879a0b3a141c2270505111e1ee844690a708648c843f987b60fe21ffc3db07fd09061128240847f089411f42d1879a0b42165c3cd05950b4e1e682d2859b0f341664239844608e211ac223046908ee111823a85d308a41744811879245ba1e8c3c907a10f3e1e483ce87f70f6c1fd43fd87b60ff2200c3db080112961ef84a489570f7c25544a787be129a28ac5550a2914662aa851888fb156423e47a990221ea2407c811101d1e9e40887a683ef219c0fb47c190ce1f02416c867105920de43388369007219c42947a590ce1e923dcc8670f71002640180088fab200c3ea479b90061e6a3c7c85b0f1d20fe42d883e90f7220c4404835910620d23f4c8830fd1210644c8840908b22644224871914a228a427c8a5109d20a645288288ff722943fd47e7914a1f9a3e5c8ad0f951e464568790826322b4098484d915a2132421c8ad108520c645688308ff322b43fc486f90f6222a42bc87b10ad200643d8800834f22440d347c9913e1f223c0c89f0f0120e644f88388ea722cc3a9486d91621d4a435c8af0ea51f2e45587528adf21b42b747c990d615ba3e3c8710add1f16437856e83ef1f240fb47bb8f8e07da3d4c7cb03ed1e463e281f6834f1eec0d341318f5204c2004c79100111e3e3c780088f171e2c00447898f1200223c2c78500111e063c08008a3b7088c2cc91da87170f2c1c5438787960e1a1c4c3cb0711145e2aa851689f7155c27d44fd8aae13f223dc55908f511fe2ac847e89530f7c25452ab8aa615922b0c5530ac1158e2a98562a50f0f8494352838ab64a0a93ec21d24f905e62ad8178a2e70f848b9524b845a492a924c3e724914aa610d8566a3e71dec8f948198bf2206290ac3e52429485e1f29216a43f1a7c90f520187ca48028e4c22f23913cae1f28f2aa3cf0f6c8f351ff8ab647fa249c55f09250a461168290852b08b414a4293845a0a4a953c3e522e5148e2ad852287e70f841f9445587ca1152227c3e5089d11361f2844c891b157c246448b8abe122a248c55f092112f61f384bc852f08b414b44c587ce131225fc3e7097d142e2ae850a85fb08bc17e4299845a0a6220ac3e3082911461f2845088a70f9422944c387ce130a295c55b0a55149e2ad85268a4b156c29245298ab614a28c0c3e523014a061f19280a4870f9c9215231845a48c28cfc049233d4a96020924702e14a8e7de84db1f5d4a86214811ea53f193c33f529d8246017412a529b832e4a6643087b591321ed294bc03b07d94a560af87bf07d94a4e27786caa52315f4364484990ce2122947c2850725)) (q (ReplayFast.packedGroup 6 0x4f5e2b985830d994cb614a82910c164cb29eacb750e7e42041db8ccaa7a72dd49e98ceea7670a2c9d953d38e7e42041dd8ccaa7a3083c66553cf8e7e42029e6c84510c14b36966847ca797101c24850559f4a0aac82a4e819d8e39cc12e8e80a793054c0e553c7a5564f168cc937aa787213c42f53a380e604228efd18b039e2bee3e0880c950f037c08342af950e1cfc4da89b319960abc6248de521020edc1dc839f16ea33bc65d81ad0e1248d491c8afb013248a414a93a30c9e1df48ef867f0eca1a642e09284a7471cfc1578c4919962a1c84083b716ea0e7c65d81ad077233bc91a8afb2452026467580cf0c3600a401f8047008a42cc7d98e93211e3d4431985a30b4a16a485890b504d2220426d9357a6ae0fb29c2c641255b037c91152298c02338685982ab1f652bee39f8c4901663bea157ca8715f60abc6734cd98c2e4e0a157c2af018203240548ccb270a1cfc4da89b30ef642bc2a193a30a7a14bc6778ceb19b233840d7817923fe12c401392ad21664e0c3168625056e32342c6825124514ab6857860f08c61cf4272908e855f339c39f8efb2102332c1578c8d10a632ec1d18cef277e14f429792ad08ca078466c8ce103f2423c2738178a77f1cfc85742af8e7e3bec9c282af19d64efc3be862b0cfa4f063af873aa77f1cfc6778543215d33463be862b23bd2bee5ba8ccb0e7e42041dd83a119de32ec57d8c8d050a48d410081b9036a0b7c67086530cb21154668843f21452bee5438b7519962bec054938526f6465c4318ce70ef64ef62a292aaa7771d7c9994afb8e7e2dd40588efa8e7f1cfc24d8afaa773210c42e8568a76f09349d9c2f7004d4eb60d481ab0d9d4eae1429234a73f03bc4da89b301524dfc65d9335050a1d7c16d8399048a06c499f52138186484a9b7c27d269706849b74be780d2066a57dcce715f608746654afb8e7e33ac67393b316ea1ddc57d8c490c364eb439f821f136a26cc44291f5255614bc9568ce1017a030c087855b035e4e7a57dc73f19d6339c9d98b75043e332c3bb89b51366031c95688ad275632349a58be706d22bea9d7c1a90356009a9d5c73f2756190c3bb873f255622b442e8863241e21ec33286670c1e4eba9d9cccb0eee1514955924f10ba218c1d083b7241e21ec65d8c490eee1cfc9d98c8d266a0a1431d8665276b183c15d53b399961ddc456873f0c861994333860f275e4eae07493aaa76306c410353af8ba60d6c16782d104fa08f413082bf17ce045413c52ad8a5e4ab29d6c6650c824eae24b8cd0a6df0ebc9b747bba32e1eea9d4c84f106521f643e8664a74f06b491a53a5835205940ee5299a53206729c3c64301ba2174431920f232e21ec9139387020d4e463ab875d0e754e362f68678a6c71dbc1dc9362a6f31c2439d4ef98ede0e8c99c48879dfa3bd422b8ef890a70a1415c473f950e4e149bc89b51366339c4438ccb0ef6214c39f8c49271a4e3c677877d27224e9429e852f19b233842ad9193035e1c1c9038529095e1884795928501f617348da53a58efa332c3bd9385136a26cc6f6908325560e7c4318cbb232e06b43849239020e1cec39c80d70d2a46d42e69284a7231df46248c8d267a0e7c65d81ad0e1248d439d80990c420a529c7c5430772420a39fc85319ce4de44438ccb0ef62a1c9c289b5271e03249d18ded255622b44319197020e042c9bd80d7191a46d439f9390a747150c2978cef19c24e863be862b240d4e7e8ca8206a71f214c6739379271b36149c68efd0a8633ba429ca8710a64e3a9c9c27f206d214e054888710a633bc31582c290a702a45438ce7110e332c3bd93850a86420c95588ad0746218c1ad8cbb232e214c16180690ce22bec1b49392a73b1b643b2539b887e4e66323847ca72f1c341cb93958d321d929aec647059d221e6738a87270a33ac443877726ba127432c80fb05c22bec2b4824310c62f9c8cb807302154e4e13d8be6a7233d540c98afaa71b3bf49c681e0a6bb2a1c9ae938f816631229c3c2a70cc94d760548a87270a221c6758ce726f212742af865901f64ccc65d935d19de332c0f09387271b14f42978cd919c2138c8c95387815a0a6c3bb92a9115a218c43d93870cca198c31f8fb704ce165c119938b8bb64e263c387cea70f183c233873d233e424a9aec5430c2e1bec9ae83a319954dce0d69372a70b08646654887910e323295fd2bf08ca117c84652bfa126116c85252118e220e62443cceb150e0374673877719960abc0839383267a1e7c307920f244e09f415282bb18910abe66587770c8602a495f8c49055e199443e8887241e203c91382a325d90abe15782a725da484491352bf8eee4afc2b452ada55a077a95fc64310ba218c907887b244e199413e92bea70703743219222a7030a14999820124694dfe0d083a1039d4df61dd876f23154b369668106a6f32dd46738545150e02c4106937919961dec9558863232e4dec646864f041a1dec9558863232e4dec646924f020e0edc1d080d718924ccc65d537b81ba041a9bccb7519ce151454380b1041a33ac24e92a910c6465c665924f020e0edc1d080d701ba312465d8c8d0cb24cca9bbc76d25554dd6431887b232e217490780dd0c86480c345826302114dce142933326e31d7c1cc536f8df60e229b6c60105254dae10e877b0ad14da63b79367a316) (q (ReplayFast.packedGroup 6 0x148aa91c6010c6554862ff8450aa3f182c229551d8b6a01441fe551b8b6e4ffaa8cc5b50bb5545e3ae87572a2b1b0c39b55138dc250f2a88c03d0475543e01a802f1cb1543614581b507251fce01c837902560a0c3f187df0fe61f34174856d04755036196940caa1700740695509a9fa1bbaa83c01d019d54162d0868904720b9ca81c7ef0f99477e10791deaa0304bc34684a8a96352c44364007800e0ba2a7fc3a3187553f6407889ca9f708541ea54f98eea1bbc44e880f07a953de3ba83d4a51b4a3435c54f58ae6160c36354f38a2612a2a78c35b06653be610c8ef88f271e4c40d47ab8f021eaaa77c19324b153b600a80cea9d7003c00e80cca9d30ab411b54e780ea20942ec54e58b6a1762a71c693246d538601e9357046d487601883ed243a01d2a6fc59f063a52f601e94bca9bb0b0c15c86010531536e2bd8636a9b31e64a6354d78af618baa6ac835108d534e27a850ea9a316a436385830c5d533e0c09437299b46ec0cb54cba9061fac34554c98bfe3caaa5fc03d297e08e2a63c05100ed5316263850e914300e40c982651141530e2c186c8a9831a4c09c84e9246d52fe3e78787245552f69ab8238a97701440c98076a9730a6415d52cd81320a6243ac03108ce11642da80510f9a1f4c3e787830f321e1c43a807700ea176410980df0cbe4b32a5bc60b014a0a622b7c56f0bb552d62fa87c8a967003c1f9538b8b2e4e2c44054b18ab203a40fb51bf80720c6c0c991bea95f17fc90054ad802a0332a55c4810d0152a62da83f8a94f1a4c36354a58bfe18ba98ec0a926391fd624c81228d6f1a2409582e70fea1fbc3d8888902ba0db435b54a382ba4a2c35b54a1874232f2a4fc693293b169c366549b96d62da41d18b76a933026414851bf82ba46fc44054978b6a525602883fea92700e40ae91bf047148ae2da922aa92313fc91d548f89d2523609c8176a91316b42759488a91721bc3e8548980860fcaa43c6890d6d52163499248a907190c332520d89324832a40c3b5113151fe1e586fb0f9551f63bc933984324ce2a3dc22d04560b72a3cc4b90a154e5634e9394a8ef1bec3964f699ed243fc1938fd2a79f009c93f93cea8eb1aec3608f2ca8e70b7c1708289048e1632a38c6010c5d4e660749398a8df1d5c3b08678a8db1b5c0c084fca7d3086c06f93e90ad1228603b88a1047151ae0c0877328d3085ca33c1970f6a21842b4546583721c4c29353e58eda4f92a31c0eb01da009a979d2f307a90e1e0d086fb070d518636f8358a8bf14bc21f915aa8bb086c543545b8a8e073aa2cc1810dae13eaa2bc54f265551561328fb8a8a7168c1f65451a56a1cba995c3af2655513e746907504d23eaaa26c86110c6225c43d86f30e9a1982a25c13d004d51268ca802705da0d52a23c2f1072d47c604c822d23e1511604c80d2a87f50fc0928c7aa88710cc13d54418422068c29992dca87f049430f8d60a5a3175c968543d8316142aa1dc531157150e637c92b8a86f1b5c3775435835207628b0cf23115644d42339160827b050409e8206a8671bec98a54318c36185c642542f8a8615142978ba6a85b2b8c30b8adea857187c30d8b2ca853150c2a28ab8a84f05b40ec542583be48cc0d58296a847125c3404fcd9f9a4422a10c5430a8a14f45ce541f8ee64d7e10b935ea83b002c00a80d2a83708541da876f06be0f42a0cc1ad040d4f2e07c864d2795505e0d68398a82b1d543868711231a1632a09c65901f612423fdcfad1de60a7c81b438987121fec403541181321fa630082948fcb190c1cf827f05661f943f4920f10160b3c0f492f4a5db0874976531f8e024c7aa07c1ad2471503634a86cca81708649138779241e20141ea4cd9841a1dac0588cd890fb1f2c43e51e9a3d250268cc8106a80f06b49d553858eee086c9c2540581ee093417047bb8f76041aa01c21b26aa0422944c55303024a242b454018b521b229ffc04f04814f7e32c93dea7fb0b6c9fdc20506b14fe620e8492a7ef054410581cca7eb08448f453f38df21cb29f8d3750f454fbe2a1854f17554fb617e91c90d3e149a9f5c18306a14fa623e93e7906a218a9f2d2ab256a1caa9f1c4c509e54ae63b692b8a7c30f9c1f28524a7bf03ec17053db83e204229ecc01702e14f5617e8354a7a706cc10353d18eae1d649df5329a652073a995c1a10df64cac0e751b3808a46ca39fc0730e7d032e02280caa79f0a1c16f456f8f0e15ba980c24305ba0b6c3b09300a77f090c9cfc2e1260308141ab52c7850a4a6607d92c6a4a31e1c40a522983c243b40ef811d008201fc9d74cef887219fa675c047250d339e0209251004d332e928808a99774ad49554c4981d209f49ae4b758402048a4dac7b5136720241ea48ad8c5619f239fc21102a64a6493142af855e22b410f873f136a26cc6f2908116ea312466583b9073e33bc65d81ad0e120e5c91a8ce7017a030c914829501de048c10392510276009a673c21f2465323609b817696eb0abc456873f018e2dd408f48ada7aa22b46734b7581124c02456c73f26020abc9e98ccb0ef62dd49e885452556218c43d885f227a22b41ad93cf277e02fc1d08cbb0e121cfc4da89b3273e32349ec93db19d618ac99253dd9e4a423a9edc6430cce174c13d53d98d9e06c417b8396a77f2dd439f8efb038e4efa9ead3d51891) (ReplayFast.packedGroup 6 0x445aab8c3b725f5475601791d4aa37098ca8d55298c9a54a2a87c03d2a1d51e636c9478870f0ebc1c3549189c652429bec20f26f922961ec88a49117088c44548118ef62042a08c2b7282152162749484a41b03c490653cb892a4f2a8c9c55b232555be0fc8201024155b6ab6956f13b20e8449b556f87460eec48f556d937628041d78922a5bf011c96f483d89a620f2914c21f245155ae0208176a487165401e9242aa2316fc2e08764a9e71a5419586cca9670a14a9854558132025416f447fa5564f9c23f5451895a50f2a20c7770c2e51449fa543d835e149a9e9c7610ebe1a8493453b983fe07ec0ed50e38bf616942c6405f80be081a86ec24906ad3e4e13594549f07087c07682069ebf3d7c188830f1f053d7e7af832721b93d867c990e3064e3d827c9c311061e3e4a897d12f22621c7c896537f84064e5417e52958abe03c41035245842a065a8e0c22b07c6173c798511789c250f247dc533255523e647c88fb0b194416882846308b2445a882d10908ba4412704ce09238233040a88b04a38305640a98af09c132ab45b58157171138061ce83a116e137fe7c49005064e45a26fcc6510b1937d606e94092551379606f864108fd375634a86c69ba3026414b4dcf8ab64f4a6e6c70905d60e5c0ff83509b8f14bc9544dc5842207326dfc20f26fd36ee3b994369b5721a440791f29b5352cc25f483d80720c9c41e4da78ee6085c9dc94589b0b0adc0674d81825a53ca6bfc6950d910dde01c91c1047102ee05d8dd90852379205dc5d30b2a369c1bb8d811b0a099c6d58d7f017600cc0e09245025a0c5c94a4d859b020ddc6d38e2f0b2a491401d812d07da206c3d987d51b6e36ac6bf83171b7536061bb8dd11b9a365c09692451b4e360419e803b0b2a0fb440d87b31b5237146c28dbb1ba936a66bf8dab1b5236ee0e0815e908750dc42188929b6f0c6c11c4da79b4e0dde1bb8de89b4f38bc6d38df51b7636dc2ad94af08ae36c26ddc55b295e369c6dd803b0b2a49141f68813107236041338ddf1bda3744a80833d1b9d36ee01d8595248a0fb440d87d50f6636042ad8dbb295e36fc6d48dc706360c8419e8e009b77165401d924507da206c3ea8d811b7608e418d830f1c120cf46ff4dc79b62115c6db4dbf825a057c11c8dbe9b8313bc2874da79b4e37346cb812d1b8137161878dce9b871dcca204dc19b9a365c01d8595248a0fb440d87d50f6637046d4815f1b7e54441558dd49b830cf46c04dbf9b6e07146d54da99b7e36a41908df89b7f0c3c1858daa9b4f36fc6e882671b4d36fe2ca92451b9a365c01d83ed10361f546d38239063637426c0cdc51b8636fc2ad855f08ae3704a9a92171b8e11a46c04dc38852370a910c68905cd0a06111888b24420a02922c4c7248955a6a8e956790421f4aa5dc02d297555561929554aacb16b48b951bf84d2165c18d91bf000a2282aaec81307d913c62788176aaab0714391883ca96b09a411c52d3a91608e292ec7970f59490e13382389c5310642148e28a337310c622853316953ca62c185750c6d393e04c82949c8f1e6c4114e2f9b2e373627792449b9713ac6754da38436466a6bec2270b2252d26aec35f032e4b4c1e8479d9bbe11746fa45f18852362a27bc16d01a111562978d5c86ef138492140bbaaba54d4ab38dbb2aba37c4ab28dcb2ace368c1bb80bb09ee391a1bbc55d0abe16dc2da8e2e817702ec22a8dcd0b2e088c2ad855f06ee17c422640bb811a11546e680350b2e156c2af879d0f9a08dcaaa91d504ae097417f8d7d1b8e010492e80ff017606f422783df803a05c21bbc3df0fbe1f24794868d0d0e0ddc6ff95531c9d22c602788b0aacf11a46f64dcbaaba11546e54dcd855a0a7c6e65565aa6a5572ab1c13702e108fe2db804f04c608fa8eac59723a938be71792811b8d55863008296aabf0f7c26788a4a55f08743bd92af07a955766f6955d08be10a4719555d9bda11946ec45db8b2a09a42ed478b87ba5404097878aaab704dc17e555980924a1aaabd2cf0cc955562cb8035047554062899500aaa71a5409b832d05f94a2e2d19510a38f07045b643fd80a616f41fe483d8d0e4a2c8e3478b907a1e2aaa8c2170ee64aacaa7d2650de5536e0c082170eda4a6c95551bd86de46f2a59c5752965496627292428f1b1e3440b52258ae2536a27cc59f24b113de2ae855b0abe113c226801d0b06131222ac55b0abe0294305845488f31a5417e447789f213dc23c84772449553607180e70f01552e44b86f2aa934d943945547809213b40bb528ba5161ae2591c35506ae0bbc590c24b0b192ac655895471642151c59155478a6614ec594535d81d24d72aa2d21f09e5550ea9e92aaaa83126c33f553f825a1a1c3c752e3a5c60f52a9ed2cf0ccd54ee3bc83cea5c74b8c4055539a6ca1caa956c81b0f364ab4a6352438d26490a90fc3e7243d54de1938238a55b20543c3881b0f36204c3c185b52a3a01442ec80750c82084c95655358ab6157ca99c5ff08991cbe3b6872eaa631c4c0dc8398aa5f0eec1d78afea6cf1dbc37c9366910f4afc443552d8a861bbc93292aaaa5708ac1395529892a1242a1dc5530a7e1aa42b2930da4ca1bba558cab128762aca8ebc77d23ad39ae0fc930c9cc7014c11f4e619cc60c441898e609cc7398c1938e6aaa4f10bc13d55258e0e)))) (q (q (ReplayFast.packedGroup 6 0xd62b50c20f07660f42b4fc22b04e15a7625a86a0ad3717b413d5699843615a2aecc3612bb15a5e21c811ead2b15f42c1865aab8b082cae283d08a9b054c10a83bb0a9a2264ae2c809101a1ed43e095c4ad270d7c15756918ebe1d6439c568f908a516462f4b4d969a2d2c1d08c38969b0ecc1ce8b4cad1b1b24180568b86aa0d4c0c38254a2df0e548b78396ad134734287478f836a0a521fbc3f70f1d5a1e1028122ad0b0814090550986da506c3559508ad07143462f5681a3aa559ca4b567f883a142ab35c7692cd559f60a381caacd70844b35567b8b0a196a3ecc1a1074e1f62b3cc04502e159de0d6967585d60e5ab39c08904f159c6115822f06a559be93286f0acd70f04b35566d84164aac430885f0f6a44f4ae2d5c5032d59ae2a386ab245e4aaab34c5bf0bdd599e044827aaccb17ec3194df98caa37e2b31c2f3072d59660c596592a253c7e88c8f1f221959861e08b4eacbf12bca1e51bba3764912b2ec6a3286d596e0ab86af2999596634f8358acaf01140b9560f8062583ab2ac75f0eb21cdab29c22f07ce1a7c2c651b7848646dab28c43304e9238e47088e30b1925f64bd897d0b1925d64b989750b19593e1778354a60f1074983564d85f20e5ab25c1811b4e50dc2699466ac931c040d28516ac8f1a7c27955a3845a08acacb419d82ae175c3b886af03391d0ead18ad315b6056455246f58d261b32378c6f50e861bc2b22c6d70de5590e3b69642a5cf150c1da92e71131590e2a18560a45f218442f889710e21bbc3a4922eac83027414a563fa6a24ea69d4939aac7b055c0a98b5cac77217c05c913d25c11ace35982aeac73002c00a821f01a558de2869280ac6b0ee41b68898ac6701a41fa843a997732eca3b560d912e21c4b0656278d56589aad4c36d2b515836355960cac631db49af562fac5e0db41b08ad2ac5f2b5c1b38c3aac5b04b41bb562b87762d52b14c49b0bce19eab13c7692c494a7698c929cac4b150c10b961298ef143463b41d181720ef40a8854503a1588e0a981d0ac430dccb0c54cda99a1bbab0fc7730ad1587633d961b886a09ea94dd29b0ac557e60a883670ee657e4a33561985d64732b0bc18b06b1585698c8e790875584e65d872ea6b71f5c9ad55a3ac26568c5a5561382a2054c61f561180d209d27e5c24304e53d8610b821314d13d067b08f411f964052b07c051292e1e26723807483cb07943c4560d8e521d243774fcb86260c9c7e5560b8eda14fc955560985d60ce2b03c21f252958162a383bb2b55580e1b9833aac03090caffc37304e557f60a384f2abf70bac91c55f983da22caafbc2eb2beb48e4af9c1ff06b157c603a87858f2e1e12970c21107564b82af7c3b12b6157b63bb85689ebf1ddc2b04f419ec23d0279dcf5f1e7557ae1d995b0abd30ef45c655e78b6a4e2a412c051104a5392af2c38d040d578e3bb95950ad157862a18c74abbf100c32d55dd827e081a8e2d1c5100d576e8dd819aabb30eccad555d798620db456844018b7a1002aeac1b90362130aae9c02f23aa01448f055d1833646ec37755cf83160d5aae6c03d0471572e3af87590e7557268cc81029cc716f473155c7841e3a7e1dd88989ccb213c4034e6183464ca49f941e59cc239941878e9e83a307440f281d2aa2b00e411b41e78ebe1d64a8a419d8dea226c3dc8199833a079c0cc55c583da0732adad28124360b6aacfc1b10d9d3fee58683671a653f161b78b0c9e773fec79d83131f894c3604d80cea003567c8008ff108ae403a73cc06504a91f5e07995b4847f16dc11f87d70bb11e267308e78834f1aac986856882ab1aac3b480df0ab2084c377889b11261ee441b81f728fe1f2c0cb819b08fa04a404886f902a2055403581a70f11570e3ca8074ab831da435586eeab7f016402b8358ab7b1dcc10b8568ab770d7c5dd47db8fb620848f34ff588c211f27f3cfe708b23fd2adcc0512439552e1e8954b101156a610a95a8ab6f185c62555b581320b6aad9c19703da0722ad8c21d2b5156be8d18170ab5b081408d55aba4fa47dc40855a98ef64bdc4084825904a01d2ad3c659093956966d38c40ab47055c5a955a189061a02acfd59f1fda11747f4559f88b2118c7ff559da4ca15a2acdc617178d5666631861718cd565e07782daab2b218c43d8660ab270b5c32d54ffa9fe3166ac983b5073a3162ac9cc4d0752319aac8cbbb178e0e8c5dc558f9e32116478b558d81de087c0914f1f88b63c7aac5c099019d1eae3d5815eab13125c32d558783f2080408d55858732505c0da80d2a9ff312ca7f8c38ab0700fc0675581843e0762abfcbc30c3e30aaabec3ad17d555ee0c0935eaaf330141e18b38aaef087c08d5221825648828b7c0a105294516115916e8f170f648a2422984521e2aa77c59529dd1fce18587f28d6f0c7c35b53cfa8f64f3aa39cf2d28e550563af9414a513085c94453b7845e4eda90cc589243155562669554aa0b0c44a82543b8ed250ea43ac59b10e950e62989438a997190ca6554bf8b2a52fa450c31b1141516e108945aa6631de4998533d84324cf2871c5bf21c54dfe09f937e91f7084447d4df5843637d2a5ac597296953a601a94e89b6f00e46db4d81899a3602abac595252d4e6e074939aa6a306949a8557384324dea927c21b249d15962a98564a1bb061c86e51178dc2) (q (ReplayFast.packedGroup 6 0x1ce2818d5972e1e40c28c8c6c32f35006e3af87630ec2006c8c8579d8ebe1d6439b81e72f371af4934578f87425e3aaa1cbff16860e845f8544b8eee550a7cdc65124025bea740cf9b1d0140c631c944a9f3740c413182691f3540c6803825b20615e6602791e0af2f0b5cb6651e1805e478411c55dd845e577280fc051009e407ab93c69f2e4d45362cd914caf235e445c5563b9a5a2e34108963aaf2b0844bc4576b9f660ab477d5589a2e25622b7ec6c30b5d45c68b89043053a3eeab6cd76b2db1562681b908705423eb29e0c7592b124f02b3dd67b092e5bf2bc9c7772a794d661089358af2333d41d58c60af1f06848ef563bac7634cabc4c7772f115e3610a836d2f095b66b7896d8ac775be4b1d57598eea5d641ea47e58c361f9262ac59d11612d5e62a8b57073e2e02bc5c011003e034abc4c61b25fd5e1e10e977f842a23fabbec1a30a663712ac4d5892efe5df415c82d7011259448fd57858ef20f52bc1c5451df95e0677f86e91e055dfeac4977d056e090cacb577dab1217ec32786330b4a5802bbcd0a3211e115c857550582565412bbac7790cc95626ac4866b2ee947968f28f52adab3d7c967d2cf0cc55626bbc80892b114bde97b91f2ab1317ecb6a9588aef704dc0b95779adfa17ec3b097790c5a0224b438b22aef317ec31985a52eeb0224b63563b98c62e34bba963b19ed5dde3bb92feaeeb15145c65773aaae158a9e4c20b27915dc610e92f98ef64be2bb7d76f16fe0e7c5aa4c55876e0e8462a576f876e0e84629576d8876577c2874b2386e659c45914b2186e659c40c595cf2c9e2c823c7d26b0f1e48e208ec1fb040a0472bb5d6f1042a083c5595769aed20e8c1dd8b7eaed334141d08bac85e70a14179926aaecf02a415c45178df2068c29d8516aecb0a1415d575fa6a234a2b9ac6572ebe1af4b9a42f58ebe1d8401397350d7a0bd419c81390d415d8e95584712ec320a442f575f8ebe1d6439b81e70d7a3cb2684c39d1a115a8606482c297075a841d183bb17055a865d983a11a1147161da91c52d415d762d48d7eabbf171caef5757aeae52020d3c773034d56763b9959d1b754b765278a98a2c3180c241844ca26f086c96e4f2384221ff49a548ab9e464584455846908ca44da9f3d39b27ce158abadc6ab2eb2506a96ec0b125b947162a791c4aeb353f43785757a9fa5702baac22d057105561b386d703020552120d1cf2a25014e0298240abb70604aed9436aea705b40f0536f8ff24dba527ca4f14a20ebc54457518c2e51daba7c4030a155d3635e8338ae970e9c1d48b90ae930ed41d48cf88f671ecc43c57198eea5c62ba3c0df01ba3282ba2c03f01995d0e04c82ba95171bec54541d382a2074aba0c27b068609d2527c3a30776293ab69d6952da61b32b9fd4fd286d3e361908f8cae7b101c21d573b8bf618bab0fc21b2c3d5ce620e9512a1933d94864830f1f9d5cde10e8568897312cc25c850eae6b17ecb99c62d0b195cc64388726abbb577401352e7843a1dec973572f886a19eaae4d5c925555cb63af96df0c56079c934554f8ee6553ab95d4eb2cf15ca621c8270ae4f050c2615725ae4a5c9c54b836714715c9e1af8361148d5c961578a7f06da28d2b60c2eb2d820e5a200c053080111fe3b6847eae47104403355b384160544ad957218022007c066571f880e019ab8ec3bb2d7152b600594acae37058c0ec42d381d20b4ab8cc7691a615c5e1d38cf89977151c65d571585d65432b89c5a90c5d5c4635e82ef066557763b1813b2bb9567e0da959eae130d54136835888ab1154b84570f8b02161c32d570d8eea0f42b7ec3e32df95c2e5c58cf5075e34c2b84d3ef1ac511569f78454ae0f04e40b957058b5610eab81c5c708295c068ce951aadff185c95c566d8a8a59b2b7ec3e52cf65bee078848c96e72dcc6648cf7074e2e32b7cc7730eea34b2aa5c7752a955bde0768066ad671d7c3b084b32d655bd63af83972dd95bce01791e2974715142978ba2ade30874108821715595bbe86e9448addb181414c56eb867a09d2b74c21f018e046ab73c01d05f959b63bb966c9ff73fec66455ad83f656b2b72c0ed030e019ab69c5712da55b8e00c8015001609248ca8066adc334d45c683af19ed5b7e35e9256a2ef437490c48f591ea45dc157836d11d123d64d389ff06ce23d2b6ec22f0b1a0bec99f56db873a0ecc1da8b84ad0f07ecb4356d99616082c5c556d7845a0af20e9c3b32d422bec0e956d58b7e172413a56d38ae6196aa25c7630ec2019c28583e728952dceb698b73074232e2b69c3b3073a2e02b3dc57f2cf55b463018450ad9f025c04a8206ad9b181414a56cb8142081ab64c1d501a55b1e1b9827aad8b126c9924b7583f22dd2b61c2eb24725b060ff8354ad7f011406996bd803a05cab5dc7690a864aaab5cc36d0a8a56aab5bc5d32c2157163ba836d2b895a160fd96848a9b0db42a6529b8a824a6ab5ac17b06b15ace35d86a09d7f14cc0d18ebead630f9ca328a1aac7758ec95552dd8a8a4b72ae2c3b702a6152cae256af90922032b2dc3672cb55ab6349813906715aae1ad8352a2f70bcc8bd56a986b609c2b53c50d17f55a962a0966caa9f587c36b954ea7fb08b4115822f27f9594e28787610316594ca8983e31e5a08acb51c22f06b1594e32986570ec20f9cb298f2d0456) (ReplayFast.packedGroup 6 0xfee02883fab01f1f548ea57d989da5562173c68d05cd478e01780d3019a0a6c07f91e2a7ff16dc409919d27fd4f36af693cd09f9547e2a383bb249d541e07497d8a683188c9a051bd842601cc8de4fc3814a547a7c8c00f2a0d3d76008801f019d3ce679c832706223d7279ccf3906263f0a7c3d80f05b93dfe7c88f7f08ae3e1a359c6a90d656056340981108a11a5e34d86970ec91b6636c87650d36142ac09d5210d02604607982deb01f03cc14b580d8d221a3c3b2573f84321dd4b9f83d4b01708341e180af039d60261dc918ab00f058c0b4927ea58b03a4962577d87765df2befc77b2fbd601640691f52d31600e321868ab00326d40cb57338c4a5ccabffc6410cc94bce10c92f2affb086403992f3a5e604223d9c7b302bd5fee0c086d70eea0f5440487b5108a225c922945909a61bbabfcc7772d314c5e20194128dd71dc4b4c886110c6225c43d86eb204b1d34333426186da47ca03dc53d255d01e632684990efa087c98b400180f6000403c425d84ba409413382611f295fde320932eafeb172c3b257f3a8f6009c93f805905c15fc610c96de8fd708648c542d18c8619943f582d0afb3191c9cc97d905a15fbe9798106a6731dd499c5185a11e42bc26b8f5098a34614bf78c3f073a3142bf7c3b1073e32ca8c2cc5d230a3302bf6d7bb2126430426d8f54afd7135c848425da0ea09747d557e9a12642dc2688f54ae3707f410080c72b025c6c0b49462aa730ed43b7953928355f9e303844cafcb1d7c3aa8678afc717842f38f30afc341a4839846320ed5f7e10e92f6afbb1d7c3aa867cafb74d749cc97d9906e1fb22f4c5e30bd23cc205dc0bb1be14cbe3bc932f079d05862d184d1025a524a0adc1610006056abebc5a50af617babeac43f0c821dac30b85370df219844428803106e14640f7847cafa70e8c59b57d18386071c7a457cf8b5618baa23c0a5296e511c01357cd970e33c41d78d12af972ce460283af17d55da61d18bb0ae175da4b8557c98eee1db469a57c79aae358429d8ba8af27136c17a576d9dfe0a7c8205593a12a3bfc22d90a6907b168441e46058c0a564a809c5a320254536307914cae331dccb8c56f98ee25be2b27c6db2c9d59663709658a68f191c9a354b5805e52d2a74c59d29d1597e385965ea2f71c348bd55cf8e0e4c3aa3cc6e12b9d39e62e78e78830b0614a3c44778ab211daa96c7692a59594ebc995eca04b409412c8fb8a783135c839425d84ba406a818c36906d62c7200dd6910d8a006cb29807f27821d8481895cf0a1d3c362328f0ca31310e433d5187a30e5db48c4829f1e015f16301844c85e70bcc79657c38b7e196abe0cfb305ea423abdfc5a50c655e8602c97aca4ab14e42a28d449f47085cbc44ee99f460a741548ee8a06340c4bd64fdd9fba3b628f2d7a123ca4952bdec465211d5eeebdd8f5909aa3d2abddc4d909ae4262bdacfb32162097481057ab9f5a097480e5653a782006c03f96530ec25eacb485653af5a5a44818c6c30d7a1b14b29401ba062006cbd8c49b023d555e1b58b26a0672d0c9578b389ebf1ddcaab8f5e9f3b03bc08d4e839d063e74134825b20655dce3bb9772af571b1419597b4a0635eac00d82c32f565ec481884970bf6006cbdd52d9a5b25e12bddc7612b5a0ae4ac98356af730bac93555958eee565495557b1af56006cbd882c2af6f544c28757b5ac2e143abd9c4df07e55ec63af87592f56006c15c85fb023e125cac997b106561ce2bd8c01b2b5a5e463b08358ab271724ac9502ba0563a3272ec59700a24782729ce5d04c2394abb7cbbb15760db45e2576da30e0a848c4529b8422054c94d573da1863a641348fbaae1f5dbcbc856dfa5ea4b6696c97749f473e8c1518edaacf731745a983a118a13f767ed845b1fb958569419520a6af062c2874e839d0639d412e8ecca063006c08f50158b5659927ced00d04c63e727cfc22d05750bd694585a3007a4d5a0f3c59f2029006e9e0875f05ea193c24d8f9f0c565b7c92b81e716ea5a1c00d9030a50b41a483b845920d940c63b080bf06ae0cacb7a82ba9cf7099473d4f9fab960bd424d864f0c964f043b08b752d0e40c494297ad07c23e7a942c49b2d0e19ac327864b27821d84b0a843b07c63e7a818c7631f0650727cfc359045e0bbc94242f58eb21d7c39d93c12e1e5a44b3497ab018a1b141f980bf056e0bd4acb967b1f3e125c0878117083a40c42874f9f8bf65db217ad3c12cd21b1435e822b0b92594cb3d85fb0cb60bd424b973c9d530cecbbd83329d0b0cec73ec33d067139de2d090c69ccf3e7c73e8e771cce09847364e7d9cfa099c12c8e849cfb39f47544f9fa05609ac12f82651f3d40ae8158f9704c63f5a815c26904b640aa809c59b0b2a404abd7c5970b3a168c8a457abaf56572abd6c5c904a95eaeb8796649cfb097473e57a989c65c1a8f5d1eb0b42168c84c57a78c5a079abccc25b2f315e9634486b8a563142c2874e97a5623a5cb1d8e68a5635e949588f94af4b09a412d9024af473a5c1338e68ab733ec4adc8faeaf435e8492a4f4f9e9e3d5422b8f4aaf43134c26d9090aa17003ca85563b84d2097473d4b5796ae58ea817c6870d7139fe8178eb11cde097473f502fa05e3f8c1318f98a05f096c134902eaf3f42cc150903caf374104842829d1f715c3e3af87590d86))) (q (ReplayFast.packedGroup 6 0x27b421f90a8b2272594010858507ca0f9cac490a9052e4d1421f89ecb22303bcb74843524594e8e10993a28f4f1dc406f86410bae1e9ac87c0a9039d64361f183e70302642ea898a10b2131864a3b5907a3325172c82c21b2eed640e8b3913b08b2456ac7fd8ff144d6406a898928b1ff14cc50d51bd8ee2175c8de58fda0c243041888fb6b1f700842c2875f0e120a5c16f58f987ca0f9ca9258f78c825dda495c92b0a76151c50b492b925e14c449558f3b1e627d2c7ac0b1039d27a61f183e70dae544c4f458f3b1be277c010801307ca63bc06698d713da14bcc78c43f214963be1f083e5110d63b60b684f2b1d7635c4f658e985d60ccac73c52f03d163961d79476b1c7465c43197f8b1c302c46d158df8cb20f8c1f280fb092563760ff81fb03b945d61f183e50c9a124a82bd05722ea403a82bc29d0556415ac6dc27f26a56366326848ab1af06bc9f0535d87c20f944555353a8ba4d4c9ae51ad81f646b2c6ac1a902c60772c69c6172ee56346bb78d06adb70eec9ce54a1a73a5b6ca5058cf86de0dac58850ffa1fe402418a9120997332e46648ced319b0e8cad5451b8eca146cc6458cb8b5262c2c64c6970985631e1758374b18b126433d58c38efa4892c60c2eb29b962fe1d19476972f14bc2a2853d172d4ae62a38211257162f62a1853d182d3e0628d84f29e733ce47c058bb8bf617f43b258b986ce2f6aa6bc57129ad53862d194e0b14b193cc5253b185aa4ec4ab058b7980662d65f983a3185962ce35e94d0b1633cb42c6860105bd57961a495e4b15f0cbc1ba4121a75e087c1038121017a4652bb4d11d220e119478d56e18bf618049774d0797822eec5989605178d2e06b70976917020eec683576987425da2bd7d3df2da25ebaa61c573298562b60b18338af5f1a0416e50138d26130a7f8d7af20263fc42c88feeb1574f7c34058a9878233eac53c609072d1bf630086fc9bab375419858a58efa19faba1c16301995c0eba182c2a97b1d5c3b0867e8dff18ac15d400786f2001c14146fdaac20a4c04e82e08a2b168ca5e447b8c9a5c0a1fbc0ef05c1039e078864d09321f72071c43f0346224405c85150e961bf437f846d039611c4251847d08f6166c01d80e301ce0fdac51c601056e3742a6ac6d70302190406f847d29aa13ea44fc89f1f760aa478056178dc2585a7c0cf811fe5628620184973061627e1468711073553667e19299089d4346a6c87d29ef31e0ca8e4f5b86220c8c1938f5a9ec73d8c187832121a13d8e7bc83091ec5627612182e0aceb44a426d9108a6df1c4cb3a532b841a02c49c147bd8a9e4cac0e7860f0f7a4dbc15d55d387424bea0e7c1a1075e073a730c53b1cc1104632684110921090612091cca93709a4ae9539da9365b6cba58b788abb15749ce589b84fa4b02c4cc4c702ea5fb2bd3c5750c5d0bcebd382f290a316a431948358172477a0f4c43f0e0206949a8851910a207a441a847cb12f062c37091cd06b262561218374a9471a1c09694a2836706cc2588524b12716b41f945098a121052c48c61b2ee9042e10f81dc820b04140f4810aa04b1dc4404880b112e21ec81286f2b11f07fc1cb588d8ede068c29d91deb11714bc21f8518a7871b6c1ab835905de0dd228cd2ab278614628d0c45923410e261d092fb03420e22c44d3f9091d621e0f88106a4a3494445256638e1a598ac42c3131f795d463b59750856b02e430f82b4b107013cc40c59524394b3e96792a8ad970a4404e96cab0ff096412d8e8c9cf739ec80d587d8ebe1d8c3ac9511241561ee321953d8eee54f4bfc53878eee4e1cbfc5879ae4e544ac3bc32906e926d60cc821513690b9e09782e6aa0704bca8182e6b0eb3bec847845b214561ce3b097a106ad61c62ff8452b0df0854bfd586d8eba0e5ac35c5870af218daa42d727290a0ccab6bd85d2dad3e0679c90d9061e3e02c34c5a30b2e43ca0f3c59503cd619e2d298610c5d3f161b58fc4b0cb2cac1b48d329aa3186c30f8d50b0c750c4640861f1ac961862bd85730bdd617e2bf85770bdd61762c385790c5d616e2c285770c5d59161768350a3771dd40c091bb2c8961669348678aad7468cab55805842a086452157d18ee660129bfc38f26fd3b46be88ed1038a3bca969c5a125a640bab06c76f06c22264404960d100d584e3b69612b0af16aca5258558b2e09a48ea93892a31614e2a3821127c947debfc91f72f096146a0781ad246607740228c8cb09f055c10b8196b09b195c3b2584b843e031c0ef5849a4d219fac23d71b245960e60db9838b03b00fcc0e43f98f060fe2994d3290e5561163be86c6b0871cac9b2970cb06b60d424858418e1616342248528b07f1a44349943ca9fb06e4389839683a70d7c0e946778b52169c33b46eda9fa1bb2c1ec5790b161b1ac1dc5a70d8d22361f285a9111960e60d98026b06f101432a8490b06b0814285534583724d12385c70b0e1e1632c19c5a109961c8c191902eb06303c4248582f8146114ab5ec00d2d7960b62ac85530a1a34e2c15c04701360332c14c5fd0bfe148a446c5ff0b1920fe41f888cb04f15642aa80930bf2111ac12c57b0c65608e00b8172b0434774705581f864e52d269dc5590aae154c69d581d8136009ac0dc09501361f72a54c5590aae52a26dbc2671b6d60662aa8557025a129ac0bc783292d) (q (ReplayFast.packedGroup 6 0xf9c49a83bb0a8e248437b86f90a46286238dc4770eda1a8c1f283e70e36148c4d387412de249f4430885f10d2225c438880f12d224d450c83bb13bd25a64b488df12320db4377496987763a7c4ef836d11f91c6e35186f70e364f844d3892112d2455446f49698d461bdc490876d042e4aac430889722aa24d448c892b8dde249e1b6874092330f8c1f386d732011c6e3af86f70eba1db42a983e307ca0f9c0cf81ff0402142c249871b0a8e237c49a89191252249c10b83cd11b7060436b85188e370f8c3ae83e703fe142c37b86a312421d0493e83bb10c2237c49a8929112e0db46dd45198c8e52c223bc4770d46150c38d851911b649f43a048dbb1ae1db442f886910e2203c46d82170e820ee4b1a89df1431236ec6b88fd0df224ac395471bb1ae051c3b681e124c202a446d88fd117e1be410d93e52556217c4318871232e1c9c38d81dd03fa1d04ab983a311ce4dcc47648db8eda085c9558869101e218c8cb885f10e2218444b814703c202a493098d712d207744b881fd0e82286446d89df2ae60e8c4cc937313ad25a63b682172556217c43898d7035a25a486f4971842e0784054926131ba1db41f183e703ba07f43a0836d2e1a567437783a30da2142c4e388d126e655cc4c64969842e0f841f291050e3706b4c6b871b13f2272a38dc19f0eda1c6c0d682010c2e622c4b489f913a525a68ba89f913811466c6b81470eda16242bb80210b0a15fc00983e311c625c410b86f92556217c43881e10e4e185c0678979241a087c4b481dd087e067c28c4477898e11dc0b68d990a863dda7aac3e307ce533ca898a0c9e7f5cc442f4d9985fe24ac2a183e11efa0bd479f492b87721d0223bc4ef08ed2486c2993e5042e237a23bc76d07c60f941f389211ee23dbc6cc8f751eee151c49588df27c2148c10b819f03fe08043ae86f70ebe142c249892908ee249a490c921134e3d52490c3e507ce4d144fc892122ab0eec3a0514f83d2239a895cdf511a10ba634682e8a23703c424950df8e4e1bec37c89ca93270f241e681e913253c1e320864319a3281cc6f899295f71904aca4a0388b6446a4ffc3bb27ee2beca0d49f987461d024fac2a905e927b6321977293d302c46fa49e5887e47b20e6c20f034607324efc6f90ede1caa40cd0df1e0e116c86c420384061d923f8c5a32b990ba6097837905d21fc440c4827835a0e4a255c5570aaa12aa223c009104e111a4deca270a6e285a4c3d6db2941259600d92ee928b0bac1a983510eba623a492d817102516f62d1823680a716f402948cd8eba1cda448d5131429213e297963e8e8323343a0883387c60f94668474192ca280c4a289df13ea23344b28a0303d2261c01085850a5e10fc9cd963f106620c44de884f10ba1d0449293a7035a612c14a474191221d0447d48cd93ea259450198f913da27a405481e913ca27e44c388cd0a5e37d24f4c9f5119a086c0f4898713ca27e4321935d0c1e5dda4f2d8ef12ca280c466802100260334067862b2256279439e86a30d8a27d44ff89e912ca280c1f295cf13da086c29787732556218444b88f50ddd44ae1f289651406573c4f681e9130e27d410d912b0a6a4f9a895d12b13bd36c610d810692cb25944fa8db1124a14c4c754965a29e183c4fa876d1b6224940f48965130d44ae32683e507c644aa4b2d8d726ba27b40548965119a086c6fa92ab13f2217441891552bc925968a78db1124a031c30f8964a29f27d48a789f91b6224940f4898731ae27b4af292cb260957961f2931b28be277a98dc3e307ca6362982d64313e94b2e42e883122ab4e6c24a89dea29f19744fa8db1124a1c5cc6b89ed0a62616c85f4db18e2e36c4c2d83e307ca453c326912b892a122a6d8c3e32256453c6d8920d13f1453e4fa82110eda153c0f4898707ca0f9c4ef92ab10ba217c418913d10e24e6c9cc89ed268a26f40e7846131c944ae0de802107c2004c1f280cd115536c60f4898707c60f9466c88cd19a3125cb7d423187c20f8c1f2914f225611648aa41e9846207a44928a0319a227e46d892cb137a1bec30b92b913e94b2e6d881e90462280c66889f931be277c49283e507ce4d1498289ec9b633344c79823103d2280c4928577075e0f0c4de8965266a5cecbb24cd183d263cc1188a03124a33441d783c3137a4b2c4b24cd1846263cc0f4892513ea0844974827d14060f941f38f23137a4d1496589ed12ca1be498a49a7925663fc49c41e9928a637c4ef98f307ca10fc0f489f90936428a0f4d8df13be10fc4d38231124a27d429982110c1e15dc2c2865d0c821ddc2b3863303d2217c4de8829050a5d9c23849a784622494c6f89df31e600841f0801307ca27d410889a712ca034c2a28ec9093627e4320861b2ee5269e4fa98df13be08c449285452eca26f46d88cd1134d36c6c6f89df046224942a298f32eca26f424d89a793f219043bb81e9128b63e44f64231b1e6087c11880c71f3a10d498d4231b1be277c2bb858512ca08c450186370c3e644a118c5770b0a269c31998f301de63ec1f295cf13da2594c6f89df043e00842c2864f24e24ba4c4e8297128a59dca07843f0461269ec7980ef31f60f94ae789ed12ca637c4ef821f0042161421f99150c9e49c4974989d052e2514b3b940f0463269caf282311b616456c6f89df12ca27e430d83e52b9e) (ReplayFast.packedGroup 6 0x854bc240b58436587c05993c4804b4694a8c402180360fda009c013144600943a0877b2e6e21a440780131212085c8c591f306b623d4362886b06660bac92640138a1a00843b98013004a63e426385890aee16141f0857f07c623e45068217016a284c07183d70876174cc2f852f04ae56f442f882910662814320843f27d208c43078afa84630f841f283e30876174c4198a05087e44cc76482311d6a02a402884a10c2a4872419c3e307ca637cb7d898d30f623421ebc21731f22834ade886310f614bc509877307c20f8c1f283d70c1e20cc502849d087e2bec07f8ec122a244d42eb960e9067637ca41898c894314bc238843f094228121ebc52f14260f841f288ab01520f5c250d8df106644ac4c643d787ca63c450240e3886a01a400980210b0a15fc2bb858911f2085c01298f9141a0f8c1f295bd10c6465ca2f889d2df6123446880d7021102d60108013004a63e450683e5016a10d407140b58042004c01298f9141a131c1f280b501c74c6ca2f8a04816b0f841f183e5092a10cc502852f087e454489a8ec11126457a010c4a100270094c7c83e307ca02d444a889111d223f446f88bb106221344808533042222e442f913d1052004c00d8021223623da010c8b50b1215dc2c283d70afe038c9a8939b11c623b499a88e68027237c45f80b1117e63e447e88df1172218c8cb82110b1215dc01085850afe004c6e180cd11aa238c3a095730742239c42988ec91ab4dec1db914e91770094c7c88fd10ba240445cc77311f5224644887b51012249c3a0877529f5224601288910d8a06041f083e7124e1d04afe9244912302d44d788f51121225605a802510d623a447a802510d626bc448c18107c20f9c3b982172b3a519c35195fc90d70f841f386c531d902d617f80b512020094c7c88fd0a5e1d0447a92ae8ddf087c0638f9c816b06041b386d70e821dd410a80b51366065e1b387b5112e065c19286ee816b08543ba836707c20f9c1e88d5d1012051c44b86ef0d4613ca012c025016a26e4515890d06ce22442c485770d920f841f387410eea085427981473001204610d93868d6f0ed41b08810804b21ac05a88f5004a242448086b72b82226c8fa87692cd6237cc6b88fd0a621582012c0250e81224e49288a4804b009405a886b11ea16242bb86c9076a224c44a8934804b02d42c485770d92009244ad8d71432288c29895aa91270ed4355876907c20f9ca848025042a1d2448c984331ae13cc0a385371ea921ae05a88e90e8202d4157836d135e36ac93e85312c0a26acc6b891c804b00941f0801307ce06f40b884f28e37203c1e746b78b1215dc2c2857f07c60f9c36b951311f116e61b1836f055d128e81a8fab053e3bc20f4c2172d750656077989c81cb151c93640e185d60cc205ac0b501c224bc07298d7142d039607080b5125e05b45138a23120214440f48a1f137a0654497874112020f9407280e7140e10fc9308a270b1215dc2c2857f07ca25d431b861f07724462072c6a3124e289c3b488d501ca5ff4b018950832b249c37c85550d6e1da44c986ef112622543e588710e4e18743098195042a1d020cac6b70dde226c424990d11720bfc26395d1299a00b40ca84a18a1a28420cac3d728b213f425184a10b7206520f4c65d03d11ade1f183e70dae642a0f4c0b501c224bc0b68a1f1e0e289c5118769132624041f083e731ae13cc2868a170d4628440f486f90dae21ac44b892a88ef08f496241e98aae155450640e1816a038451340e581be037466840e1816a1d041dd876f041e153c4808a2306da0f4440688070f8221c407088bb139d03861f083e507ce4d1450b910527e502d61f083e507ce11dc07080e503d202d49a284f3028e1c6c50c971d0e8102d60f480e101ca151c3b682112556217c438913d10ba1fe40de84c70e820eecb0296b913ae1bec0e7838724de24848e180b50d6d22ee1d781cf31ca183c8be489d87c60f9ca898a048e37151c3b682112556217c89e977d0e8107a607080e508ee151c3b682112556217c89e83e107ca0f9c0f488bf31ea02c4476934511fa068cb3e84f283d307a441988f683d3151c3b682112556217c438913d10ba213441887f907ca0f9c4f288fd268a23b41d781cf26966394ba8827d08c224149cc92e911cd039623b83e107ce0394c7688de81cb11dc1f083e701ca63b449a40e581ca1ed443095bc81cb11dc1f083e307ce544c49398ed01c90656961815e81cb085c1f083e712520604afe819681c324344488a2b0ee6085c45d84770aa60f5c1f083e307ce13cc0a3816d127225a4430885f0f6a211489e889d0e36072c46d8197032a0db41b7802b03d22674a8983cd142a3afca2c80e101ba039425195f091230f8c1f381811121236e44e83e307ca0f9c50d96b127c2148c4ed81ff04021d7437b875f079649bc285849303d2285450488db133922760cf81a327c2286a38dc545127111de3518477121a28ac10b87730e36635c50d889d0a5e4aaa44ec861112e249c44e471b88ee28ac48686a312721c6c3a049698ee6085c9de489d87c60f9c44e471b8ee6085c1f183e706da1c6c44ecdbb11211c6e44d889d23ea203c47d83d12d620e844ed44778d4611dc38d81e9043a25a44b888df12320db4a96497187ca0f9c1dd96050a8e24841b686f70df2148c47e496987ca))))) (q (q (q (ReplayFast.packedGroup 6 0x268a4a6c0ff2eaa25e4b90492f86e608bc198892f06652496117822b045a405c1bc9018922f5e1c4f8821711e123764c089608203265c080896112fe25744b9876f0746154c10e92ed101a20140e683cd045e08ac116901d206e416c16482c7070651fc0fb83878da25ad2080c99702020e1c46e8a250746273246ec387124a25343bd956d039a24e42a188dd01ba245c485494d870e55b4116893905721dec10e81cd015225341d193c7119125360e693c711b924964ab83a3127d0e1eab6822d140227c43b68543124904061c381011402248c4f8854314021db411689258572073405480c7119603743e1c21b0e5b50249554101870e040449b8a252eaa02a4395c77b039a031c99e88dc82030e1c0e6822b0ede1cb440688070f4a21c439587c32eaa02a449280c70a86234c06e82190202407412d8fac924b150c49647c38a862532396d18b25da5dfa395c76f132e08b439593b50e591cbe0b683388e571bec93689cc870f265c0de956d13320e1c0d089bb01ca27321c3c997037a55b44cc83870e562034453937d13e21f0c11689bb13e21bec3b6945b25822352395c7c1132e06f4ab68999070e08b439589f12ece516a395c7c1070e08bc116937d100e21c439589cd0a8e516c6e280a9028e0b04307872f0d460ce44cf8f5b124a3f02395c54f13390e1e117896112ba25cc3b7937d0df606842a3880d100a201c3e087f910e237141c3872b028e0c4c351833912b524a61168928933b4df440388710ede068411698bf2582477a4ccc997037a55b44bf899913b1266e4068837273126664cc81a1140208b4512877b2ece477a4ccc5451449265e117822b045a0e541c9875d2be526563079382932713bcc1e499184b63a3a4c7c5d70ccd2636362873c87030e043e5498b845e08b44c4d05f06f240f20e6c1cd28f61d849fe4985834244da4c1c92d074227324c0c3a312b925c64b88915074225724b8c39f076e247a4acc0df123125464bb89f7073e274249ec36b0bae22e2495c9a3136e0e8c4cf491786d25ff237cc21d2dbd073648b81cd12b208b449086f92b11248611687fa8df307342bc85870df218ca48bc1cd12b226141cf83b9130624744cd46f9839a2614117801f0b0e1be448b986b1eba1e3c03c898313222624228877b043a573c4c781a50e02622a37cc1cd037a5e2a0e6c985045a1be448b820f039a266c3b783bb05722394054898f11b61ef44c141cd926a0732472c22d05760ae430780a91cc1231603981988f871f0c49046f993221be40e685430a5e266c9d0898e8df325e44c181cd130a08b449c88c5043226443bd92ab10be21c415d860f0c5662fc4cd41cd932226140e68917132a1be449588e5042a08b48fb8996925708bc49541cd92a21be44c2899b127a245c1dd81cd1302263440688050f821fe44b8898f11b6260c1c3898b124b051c189892492e326140d1853b13fe23920e6c99b130a24f448b83bb041e1be411789711d3e20343e08339028e262c4c188db131e14ec0e6498b930a0eec10781a1039202a4baa49718df208bca78493d8df208bc49e892b86b624ac4c2835f11c924f64cd8995127a26044c2822d12e22664a4049718c2e25e44c186fb130a0e8c3bc880710e21cb42a18990927b25e44c186fb130a0e8c37c89950ef208bc30b833902da23944c582151132201c43885490e591be64c2893d13361be41dd83a3122e25e44c146f9932a24f44b8899b0d4626143bc822d0df2245c4bc89830c2e1bec39488a9101e264c44c89998432265e46280c70571264e117835b125e0cc237cc995127a266c35189850ef2083c4cb898f034614ec37c8992932f26141078995127a266c351877911b6260c0d086fb0a9e264e99480a92dad25c64c88985133626041da86a312e2245c4bc89830df6263440388710a8647ba4c6c985283623924bcc22f045a209a4b8c985133626041da8547288124f649e891712a326544a88985132225a62a2926c927b26544a889850ef224e446287eb101a202c3d2887b127a08ac11682bb0572183c05486632d6e041249ec985132a23143bc87eb101621ec115822d127a0aecbd5860f0cc525464c2822f045a49ac4c183a1122e265c4728985042a0db449c88c523ee264249cc0c72ea924d611686fe925f05b4c1e492b86662602494d85d0575249e3b59908924b08bc7b18fe4924308442a3886926ed236e0dc88da923b08bc116926a92331dd497947fd84161ff41c342f380260bca486d8ab2b2d24260099846920b0e5c1c986091c9d240610e864111711fd607887f491fb026c99d48fb8cda19ccc0648f98c9e61ca47bc5a30b2a3ee247ac1fd04020772476d0cb211123a6768927a91cf0ebc66648df8422083c1068a9291b708bc1168713073523562a3872c91a35c84baa48bf917e0ed41d98b9c917f336c1dd8b6c9177304c59e8bf92c0a305a45cc77925c522d62d2862e913b167c1f648958c365b7a449c21b2705224610f81de90d74ccc100928e906b1dec97b43e38a860f8a419d87f1cf51e161dd926c8e83190c2c4c54331a5161638492568aff42fc8d090a48aef4424267912289431d7439c43e7803619f21f2c1a30a720edc41a43e3b17e4ad493e401387c60f9ca89801287c33c5c22b8f1887af441488c910d08ae449a009c0130a1d08c63c2807681c7) (ReplayFast.packedGroup 6 0x8bc116810124d6224c0fb872f039a15e42c3822d13a218cc13f90548e5f07dc12c8101112601ec117822d24d6007c2c3807908a2573c39789cd137e517c4e4489380f6065c117822d020249ac24d89508e5f07341cf89f113ba213c4f541f7832e01ec12c822f045a040493581cd003e161c4ae897700f225cc4b384512b9e213c44941a583c2077c8c088ab233e1cf20cbc07b1272096205ac0f10fb901ee03d81970e5e02d41cf88a90aaa06944688219039a03741e6822f045623844bd877506da0f5440681f70302585c4b648a9832e02d41ce839f020201ec3be82590b1608bc011822b1126481c93b91930c56256c3629617246d224e468896e816b1cbc03d81cd13e223444b080b513f91cbe0cb810100f608b4465839f0dfe230a0cbc22f045a040493589d5045e08b4080926b032e23aa38dcee7053a3b520cbc22f045a040493581970eea26ea0cbc71b045e08b4080926b032e232238dc22f045a0404935836d1375065e117822d020249ac1159617138a1b5c0c0821304b2065c4cf89bb2e7e5fec351872f1385065e109822f045a0404935819710120f544dd43818166186c911407b870201ec449838100f608bc116810124d6073446489d1133e086432183b112ba1c6cbc2836113a9224e0e6822d073e0e744d688c712b626c447288a88ea71ddc449407b80f60e061c089f680f708bc116810124d60734115807b120e236451489d50426190c1cf897b0e365e141ad83330e57585c13bc6c50a1d01ee03d822f045a040493582770ea623044a9872b127d1d4e00c822b0022022c74b472b84321dd40e6822d073e1cac2eb8753127509de3ba822f045609dc45c88bd042a0db4bc28809112e585c1b988cf2cba0cca45cc8b906b654aa45cc1cd01ba08acb088918870308bc116810124d627c44dd88cb11e223944f881cd01ba154c32183cd045e08acb0b89e72ff227f494486d707022172454c21d0ea75d5415d80a9132909de50e877b045e08ac481837304ee0cc4034814714520db44da472b845e08b48318379208101ee2e981cd045e245c395833306b61d4c03d8643117101ee117833306b6096419c816d143a01ec505472b8ba61d4c35189170ba60734395975906da23fc45e987b12051d4e0e689f1119661ec4fb472b839a288446c987b14510966395822d0202096437f875284b309644f847538e56096411682bb0c1e22a212cc75304b208bc116810124d607341e6822b1306154c485877b122a236c48f893106fe190caf6885d10d21f2c40786d12d5647ca46dc22f045a04049358753130624543bd890b039a0e844e8864311b6183c97f491591a21caa485c21d0422248a472c77b0eee27da3a9c72b04b208bc116810124d6073447289f1139a24b44688a1d0c861de4ae9880f045e08acb0b8a0f0aae08b4080926b139a07341e68a210dae1d4c1c2894c91cb1cac0e688d111b6183c454821d24da151449888dd8c865b7a454c1cd1152248a46dcf9f0e55234649a81008e570964117822d020249ac0e6822b0e56257448a897303420844468894d203a0e1416482c70f7a2582468c22f045a0404935897112c11ef62a981cd079a08bc115877b25da203440281f7070f0e1c3e5472b84b208bc116810124d6073413f891f0e560edc4dd472baf16248212cc7bd045e08b4080926b0e5604040e6822d0576183c3158259124627c4454c9f7042222a212cc101045a0aec315860f11a2236c0e6822b11ba239410e83a1126224443218fa1202e096496c48dd91b608b446e48d191b608b446889f111bb24b41d0903691a31ef446d88d102020734115822d11ba5d5415d860f0c56242c49189f70422190c2a295950ba609d408a90529217183c0e6822b043a23941d089310c86262c96c81152d512396116903691bb1ef4117822d020249ac39548d1845e08b4080926b11a21cae395896091b71ef4117822d020249ac4ae891f139a0844117822d020249ac0e682bb0c1e18ac4e888a98a8a27b23dec22f045a040493588a90f7a26ea454c22d11520eac81b48a9853608bc116810124d61cac49147bd853608bc116810124d61cae4b890368203040414d822d30d6562238dc80b10f620343d281cd045a5dd49609572820308bc116892f0e3625fc08088dd07760e4c0d6891482031cac08083730e36162c2bc895b0d922394844472b8e3623844bf892f045e25ec3de836d12b6419c1988333077660f40b689148e3724bc080871b0e5654aa3dec58b045e15e417f968c8e5717b4494471b804600441b9871b136e1cac49b83b302e2264c485472b936e5d54054897913b20e743958a248e370dcc3de89790e360ed4495471baeaa1ef406389790ede0dcc1ad822d0576183c05488db11ca246c37d87290e3622a248dd755018e25e405481cd267a2322472c22f2195236e0e6899f118e037477c47bd8ede0dcc1ad97550152260448d820f11ca24cc4d488db0f7a267a499c22d057608bc865876f0c1e471248dc3731302246c2c585790d92255c4994981876a0eec48d492f820224bc4c0499382a23d224c0c22f13020dcc1988993066526064d18a010b1615e44fe86c912af1aac844494d845e416a497c961020208b415d9755140224bc46580c730ba55b449188db0a9e52bc4f580e731e22772497ca01129a26ecab683a9125e)) (q (ReplayFast.packedGroup 6 0x391471d85932aaa38323cec4df085233ac6c547638f3a17c6a9a85f08eb716ac319455b8eb628142af855b089a377a3adca0708ae1d8c3ad8a0c940b1d8c3ad8a0b140a115c506ca0d1c35283e61386ab1849281650285ff141638ca506c42f0cfd282e50285ff140e377a504c00b29d9281e21484571bb128163ad85f1140e28145048e3908ae3892504c46308ba385a503ce4308ba38ca502c5730b0e160c215897a8be3156c2af9217140a281c23485f0940f28142148e42940b281471284691b11281623184651b21109e0788497084e1242500c543255d27fe1b3975a915b1df445649fdaa5e2aac1d18aac91ab1dac1e1861911a927e6006920493ef4a74b1c825491131df431589390cf91f7e09b832d02ed001e34485990e4217d435c88890fbe1fbc0034025a92e09ac01249f1863e064ca5149eb8b4600f4267928c89cf139caac49e98a8614dc66f49e7815e47a24f2c469212d277e3268495268527762a1926c93b71dac30b948293b3417c85a83111f65275e76a8eef06223c0a4eac61725b1068e29d81a293a715144f449d1901a47d4bfc49cf9eb23d141888f36939b06042ee49cba27a602a4e4d3a9118d017e031805e938f1ddc97e49c58ed61aac1b0872926ca54ea4e1c1b926dd27060dc871328ca13041cb49bf8a86159a4dec0a50c160a524ddc1ad021526e61cf9770936f03ec32c9888936b125c05a48958c8222524d9c0f9004d26c60f8819a935f0edc93649ad93160a34a8b858c9357032406086389353575491c41a383464af473295c6934f086c95949a3813236124cfc5a709d21a4c19786cc933b13a4a4f40798136011c06792df0b5617fc31b80790c6512a609684a88b0316042e285c300ce009a3edc3732b5d0b4e32382d28bbf025cb6445dd8fb6014a272c69309ca48da2b5c5df0ad617724ccc5c72fe9265e1b097568027004ca234995802662c2090c0130241264e00998ca9317004cb99498380265cd24c0c013303925fe00998408e17004c385497b802661624bcc013307125de009984892e7004cbf949718026484a4b7c013275d25b6009971a8bd3004c2f4496b8026601a4b3c0132691257600997e292b7004c9a04957802657724a9c01323212546009979c929b004c591493f80262c8249cc0132e5924de00993b2926b004cacf493380264eb2498c0132dc524be00996ee925b004cb6e492b802637e2494c01327a5249e0099228924b004c8714923802651d2490c013279d247e00994629237004ca3949198026512248bc01323e124560098f2c9217004ca0a490780264eda481c01319cd23fe009933e915f004c45748f1802649a2475c013228923960098f3091c3004c8d748db8026465231cc0130c711b3e00986ce804f004c013458d8026163246cc68129b25f14c0848d7b10a3ea2469c5d72049234605a8414919f1d7c33f46ff84221bfa465c21907a923261d68926918f14dc4f248c387766232460c25f27fd22f63838734917308748fb45cb81325bd21bdc58b06f50b262c582c88b7b00f42de45098b961422208c0f90821079e2d181e6916f165c6db48a9843a6012449c2192f0920ce0c196448fe71decbe447bd80260b140e6927e8f23085cb25478b8ed248ba397c21b2b911bfe3b68cba8b771db4b124387842e57e21c2c03d0f150e0e7cd983083a708540e9437b8db645da0cec36f03390de614e87f285931b6c90c42c78a96495212cc2691cb907de1ce974a834b03e4b8f4197a53256d2080c8331f2a3eac12f8e6880f75e7c7d9401f839a08b403d81972726069403d82590202007c03c81f712e6230c10d92f912c107de08089350349007e0d28101045a1bfc08082590b0e007c22895cf00f6259c4b7843f20fd069616381a504b224e44bb807b12c225cc976880d23ea087408085790b0e18cc2b3853d0a5e25ac4b792f103ed0b1e11681a504b224e42bc85870e5d07de12c81010b16008c8c981af246e1cf4274810a834b08b40d282bb0c1e0ae403d81cd045640dc80e82c903ee235c46596df043a234a0fbc1f7043608644f841f7845601ec80e822d206e253405481f7058e1ddc3bc89f0858f27dc3bd8a1c83ef07341638197070a0b241c1807b244627dc3de8a1c834b01ec4a681a5032e07341e6822f045608b4461897712c2037432182190ef24bd481b8dd3100a0e0c1c283870f2106960cb807b039a08b49c94197845e08b4080926b032e06944ae807b1eba24820d2c22d057608bc116810124d6065c464807b039a183c31589d10c865fc44dd4197845e08b4080926b139a0734117822d020249ac0cb89d11376190c12c821f00f6161c10e96df0c1e186c0d280c712b9065e117822d020249ac03d8259003e161c03c89cd08a226ecae789c90a5e49b203dc197112622dc117822d020249ac4ae81cd03ee190c32e807b079a15e42c3822b0c6622a445c837b06f222f408a89610ef224947438fa11b92410c027825b0b3a184449d85bb04ea174c8d348bd832e04042c3857903ee1974319825900f6087c0d248b9832e161c2bc81f70cba18cc080825900f6087c0d288a90b0e15e40cb81f70cba18cc117822d020249ac449895d00f603fc08a90651f52249462a8e8a9153065c117822d020249ac449898b12b9224e0fb865d032e15e42c3822d0e5f18ccac441f7832e) (q (ReplayFast.packedGroup 6 0x3bc41548faaa637188431388e523e1227e44f8fad1de60ab484353059ab23504681963f19510f9e3be83e6a5ff1df400d867ea5fb1df43138976a5f3247cabb52f781125ec297ac35525e21d5c3b0918c9cef167473b529782264a5a978d19306a94bb6a8792d2a5c7169431b52dfa7f646d2937d26f19c94b2e8c98358a587028414b52c189365a5a95eca2b24154ad603f9336a5672fc437d8c26a55b1dc43795297821a28743674aa7ac7a2a9c0ac8ae4a51f169c57d86c8a51b43d47b5528999ce18ca93fd2190bbf01142ef41618326058293ec2d704e149ee0b38026995b1d7493d4c93827a13124b8c0bd12e12d966548b65195a3c8c649527b8c1a464a937cb2502a22ea2934c77d0cf149762e8858ca4b316a4a618630a4ab2c84069523795f6500234bc697246d49363be801b2a81233e3aa88cea45f50bcbe35229a4322c840dd52239b1222aa910c50d0829486608b810f040d484e6d38a84a40b542cb3c51f7858a07348f8d1930ec90e1e2a28386a3df34c4689945f1a5547b65a48c05159e30b4b5c8c26a3d308441068a68a3bf08841a18206a3af0514013470d8bfa1c342c6455d8aba1b742c651cb8b060a5a8e2c4090ba1470e24d8220a35f086ca1951a7842e28e28d2c50d032e10ea012c6e90049468e385969ca3431a5c881c13d246d000692e8000a1eb440c26b84d921e9440e87884db2205465626a8f6aa3271b7c36d858ca32325e4294517d8a0a4a028bbc6070ec945d604180d2a2ab13cc287514f803a55828a2c03f13451bf637e82dca26f18042c6512b827a13ca893ca35150651ac542511b81425582793c5151e4d4466329891522f60a5a88ac09d01f924d600f893507311c0e31b87030b19443654483ad1531441639c875d0ba22392871c5070875437eac39580a19710ec27f850ea18b10cc08f50638d023b2282ac099120a0a42821c01f0efa257439b5041a55a22924a8c01f0efa254433c5037944e0d2c673858c9ee33dc4883502583fa07727c1c0470c9e51547c190249447007c0778a2313294096067958d01a5406628693e29f3f3e7c1dc83b71739288e32792e916ea288cc5150179eba5b843ad4917822e245a7f2c0c3120e503a7cfcd1d07862e22030c09900c2032a7cec4ff250135763279455007e25cc00f88db1ab93e6e73e83749f2755e41db83b9169127060dc91ff1381288631998a50c6d245e0228d850bbe37b2030c0991442075c03089169f07126c7ae4f2d8c4e1df447d87311e593dd69c4856a9c87390c8904f71a23a115c88a4f6f8e662bea7b1c49309393d7602380ce9e63007c7984f5b808e562a7acc593005a55527aac04f0b6e539a78cc03f00b2026478c82909e63242c1cc4f2f9642033a796c5cd0b193c6600f802703620bdc4824e7b826e009a392c71f0e4a422246bce7b11ad293678c8a4d146a05645164a4d82a6055c5264f19947a2a040a88a529e0f0c6c18f8fbc9df30c6c7d94eef8c8e4fa2773ce8b06ad3b46bb590b29d7f25e42934eb59f663bec15490809d3f029c0134e9b8e16148a745c7570ec219f273dc3271ec50a867db903f054242fa730c5a1007254da72ed465296d391677d8fb3053e40f2721c3271ee5147e28f82029c771c2c2944e39a39e1d1490f4e3386420c8c7ac43179f560c5c79b4e2fa0ce0c847a341b5836a38a60d880269c4b1694a524aab9556507270dc1830289385e1db8ccc9c1b055c1af877b07665a926fcc28f036a4dc416f4df18b5626526f6c06100ba081a328c201242a460432884909bd3136c01c889d10261fbc9104ddf84d21452509ca1310ed37661c682069b8b167c94b485b862648823dfc4db10b61efc44e4dc3803a05da6dbc4ef0de935d60208d749b571afc4c94d9981f654a26cbc0a1040d1bc62eb836f0de1364619397929b173ef486282691d3524be1b9892e9b13114422786070a4d361608b891680eb0b5cb76405f80ea017a665c07519951f6e03a87da933301d44cc48fb80ea23ea6bac0752b5d357603a93b099cf01d4c5d451b80ea146a668c0753191048603a8120997701d4b654c5580ea6132591c0752ad51b6603a86d8964301d4b67469780ea1a5a57dc07530192aae03a8f82945701d4a884a2980ea475a513c0752729289603a9418922f01d448b413d80ea04f2481c0751205288e03a9396944301d479748a380ea228a2e6c0750b9923ae03a88ea943f01d48e548e180ea238250ec07523451d9603a8764840f01d41034a1b9f265e8a50ccec11d66119472d4079813601e4a9041bf80ea0754ad74129825206fc0af4a1786da5f7a4f5c68713d5285661d95ab1889284e01e87e128a528463e7878729c928362ba85ee941700bc9c54a07948e0dac51c4a0586d62e0a3cec253004d1e5601b83ec8ec7002c9ec45f1918222922afc0412ac501d603a8dec8a6333146638531199905c602081708ab7310c6228531189511062d083112f4908960c094688177160c2ba863280eb17c403a80bb086638ca05dc457017601d42198e1a817710bc03ac5f11bbe115c6ec8e2900ea10a42188d7480eb1d8c2f88ddf08be37c42ad879d017638bc92c80751b96362a03ac02d04c6089402883dd0abe127407f80750f2a1e0ca8e84410f0204b46f4479d8ec61e74bec8d968f3b37c43b185f11bbe117c3ce8429005a) (ReplayFast.packedGroup 6 0x2b8c56e83b528290f8e1ba828f0fea2f1c33d860f119e0d6c5dd8bc12c0a0f8cb3b8b309ffb2eecbef8bc09f4b2b5c56e93c7282933be94f8c4493233f1c8018ffd1f4a0ba47ef45d98bb24e242de497d8efa1cea4bacfad132240724b0c6930289238e9d68c608b17028c227428f851e095c24d858b023e238c327864b13ee0a3c24d858b2d0e511c471c77d0cfe19f42f0801f2635162e12b828f0b16006c32797a10872095c1ba825c8b170a3c3be858b022a33ba2c5c28f04ae126cb42849b0efa258433f867d11c617842c5931a92c3006c1ba88f891c7126c3be87f50cfe19f48c685e1263618844be88e312ea285c4b0428f851e193c24d941b023e5a1c325825713ee511aa24c6930671511e32586490ec2095c1ac93c3045e3a5ca20c5e70b19506e21c849b051e193c12b941aa8670bb41ba428f89360a3a7c1c0bd0186009a147c28f085e3e0a9eacc45055e56945694f83a7aa5f7414785e10bce3e0c5ba943325d24f74918964d249550ce14785e11f065a1c08f8b751556095c12a80d4a7ab0a3c217828f0bce18dc9a4c5ff2ef13f3e5c28c709f0710e4147c28f04ae126c8ec811f16ea5a1c74b8fcf08763e0c9128aab04a93f3e12b828f0936476408f8e970fea3a1ca27833d16ea233c73c92e928aa0e5cab04a218a86319a147c49b0cf6489433f88cf0cf6095c04297b526324ba4b709349051e628c12b931925d219ec46780852dc24d2414787f5003e01fc07781210ece3a1c51092310cf615d42d485ab2d0a52f433d9561003a3f3c1ba93d49f9f5b6404288cf00d21fd4742814702e6138c29597692e1650bc95588610f6a06647e78ad69e0f45e48338f071e91506ebd097b4a83306244b85415a7ce56aa107c20f07a9314e622839d18a5502657d949c96970eec5a553ff86d25f7a9fed7df18f9317ea3c8c5ea7cf150c5714519834214629e3cae307462b529d6d62b18fd4dbe0b18169004d43ae3ba876f19093f3e57183bb15492d6e1da83b316b53ac6aa4918a9d433a847e78fe304ca3ac27e7c26704d639ba750d0eb1f9e09a475043cf8eea0f3a9a2c4ed09d63a1294fcc3b189658145a54f558dc2143a743ce8718ca0da45704e8786d60dbc56b43e397822eec5dc876d07c53576b0b8e792a252e1629e95e0944733cc1d58b888feb4eb43fa877d003e288c33585e12635288e14d8a2309365a1c9fe93ad0fea2dd455586270efa007c9a2929f12ee4f1c9e14a239aba4ffc9fe81151f411fd69d687f50ce22e1433785a527fa178451194111f424eb43fa867121012e163fa8d5d27fa4eb4086803f0b4a19c403f9081003e0a6c31b85fd2b0a04845c247f5a7ce4ff400f93ad268a0a6c24d88cf16ea1fd430094111ba203bc938958d1f060e5c21d85cf067a3ca417589931d0e4f3c7c94e879f5a41ec833936f21111fd69f3849b16ea233c9fe93ad268a197407f92e92f360e647aa8b85043e030c3fa94c9281210ec2d58e8707e5502620c97789eab3eb4747933f0b2e00bc73c8f5520394f9e9f38d5da7fa044c9d6829b2822357493853e780fe4ff408a92e9278e4ffc03f93fd022a52f4467810d022600fc00f93e7053656145c253ffa7fa045484053fd89363ad2147c397051e241a9fdc9790a494fde7f08eaf04d24492151cee105463e9a776c2a9053a3bb29f9c7fb16d60ee45bb4b418a5e15145a053e987562daa9f3c0bd01864f929b8cb3517b62afc15791ed2e3a2f8a824d46d17f53c762a19370996b16a43634cb1996a32dca2f8cb096d30e7c1db8b68853f412478e829f1fc14f9646d8027040e04fc1ac53e392f260ba7eacea7220209a47ea53e1880a483259ec5450a7a2cf29eccbff184a2fc45a187752f1d4f4e60e853916854f3e50d944e983730b45678c05182e306c1b6986ea78f4eb49a2829b2f5a27dcc61867ea76f2bec36353718a9e2d0a7b4cbd917ba2f8c5e4884f17c116e67b4937086cb16e49db835d06ca2c3a9dbd3b7055d4f1636e85d0a38b1b748e253bd9816517c60f536f863a0abc9db936f0d66537a9dbc36f06d62bc2786cf0d21f512ee25d8178a76b41a4836845720e541767d79099062241729d6c49b275a19ea9d9c6a917f14ec61ab98c706b13d561318f54a75f15c42be86c693e300b44f853ad88464834217849b27ba1a04ac453a986de0da45c753a1a4b60b9a7dacfb321020aac8594b859f6a2e145bc83ad17214e6e00f8026a72f16348c98a272d154e563048764a727555c585538ba0ce3eac1559076a2ff45fcac75387984e5dc4602517f88c245fa9c1cabf15860d845665371855e2f6c5f195a9157d4dbe5f48acf06ce30b26ecc18b1bb247329b2c545255d4cfe7d690851d1e09a499f535d9f5a42141348e8ea6a3062c37082eb06b14d260508297052a06c43278972970b0e7c1dc8b84a08b27f455c503ba17a41cc37490c09f6b0edc1e183ab19f53d66125931a9d0f137c27584ed1d0e39a479b8fbd1f6e3d647da4e87853a3a1c822903b064609629a2c49b268a3e8404485ed04ea5b1497b824328214d1624d9080a6833d241939088a67f3eb48428e8f20fa165c0178824a67b0224b4d4f19a97e3bda6aecd5d1e31385e1e18e16a66f2bec5138338a6673eac14e90349f433ecc14e903c8ff70ec41de83bf17211c6e3fd871b05520a8c7d05329a0ce)))) (q (q (ReplayFast.packedGroup 6 0x2d7c64f87fd15cd2b1692691ed2db23c74773946926ee21749078831158a2f2c169c2d3273209f421e860c97972af459987fd17952b165628bed0ffa2cea773cf1d1dce56ac5f5935916713b9e78e93d880eb104c5b28119045e17842f3807505f21634456c28d057501d608c88f9017e08bc06288db0a56104c24d8e8b06ae2d942f380c72ac6473c2118241057601d44568d7f085e4552484c119017e08bc06288db022a2424773500386da2ce2295c11911f208bc19e8b65200614ac17688ff08465b92496c5e71259400e19e8341023202fc11780c50226045408692b527c92d9620991d892ef30545fc836d158d23e620982c3023114ae2f1837488270464314822f0c46464c47c80bf018a236c2f182b725d214ac9068e7906ae4f0c1ba895b05da104c47f452b91f2046411786290c46464c29582ed05de23fc4ad88f104a6178420685d08a57046447c82b725d202fc11780c511b618a431191930bc60dd41ab85b90a5619cc336921926fe1d922dcc66b0cde17149cb452b823223e405f822f018a236c31486232326178c1ba835712122dd415b80c72ac618acbae94c90c1e233c81193cf239e14ac2dc4909845e044c0868059278e081a47cc8f9241a126497b48f9a00623e408c8629045e188c8c9866b0cde19c4513968512b617141ab48f9893608bc08c88f905de256c17590030c52188c8c982e52d0a24244bb8357049e04642f1823d0ece5b6431582b904fa4dc49de939328e6420450289f72556217490782d316ca0dbc57353bd823218acab788cf05721a04833970b023218ac294942f20e54dc692691ed1e3a447247cc49b20060464314822f0c46464c2f19685023e0d5c47c80590572021449b9371124203bc12782fb13294dc698c82990afa5b9a2dcd24d0b7247b49b894692706589c9de547586d60da45755473962a344c5c38cf10ffa2c0a58ac36b06d22c529c9d39306d20dbc697546997fe30941b68ac8a8cf3f4ca7090ee8783331c1e08b8aa8c72eb469883b319d14cf668e83c11711400e08c822f267a19ac3378a2720054cf619e833f023218a411786232326178c9e1895b11e2174424d92f7884a047a2f1c11925ee031405f801f11b6031c99e83730bda022424d96c516ea233ca5e85e306b2092c124895b11fe516e25c8e1b23721a82a27d6e511fd178e08c86290c46464c05f80c5067a513c13a85e30cd619bc513895aa89f044c086807d27c9511e6ad8d43195658fc682541b8ed2610aa0accdf199e322cb1f8cb692cf59c44b353c7827e23fa584cb0915fe2c2c573884f160533166438caf198a331c4278cbea6270d9c68d52ff86c20d7c58e4c119e564f72603c13f040d2fbe08c828925d12f465f78c11180e2f444278c12a5cf1b644ad52b7a85e4f4a811c8cf20454a7e00694dc92db25b4b74524da53e4932700c68105712dfe5bf8e01198e0e9c67a4e019c020ecc65b4b7f971638045bf529faf960eec1d08bf4a49b2d24be98b38a257152c2a78d4ca1d706c447f502396ea0e62801c5e112b5286622f8a188a331bec28c40e996c603a45c94f598ede552444c4f3fae2e0aba473c8e7195d07de0fb98a89d871a0415d4e5fa96e598c9254e5ba256009a683c14111fd1fd62a187f499df33e4baf8d1098a750bc0d9942097cf2f9c72d84591cbd2f9e233845b1d852ee6050829884b73a54811825b1f6d2cc609e8cd093ff5f7c4fbc5430a8a2e423fac76d256e590a1c3c76d1e7e4aaa147c3b5178d046614787f502320e1c2f6976e823304643fa8387249a242eb178ae12d2631921c3c49b070e41ba08cc11924e20a3c3fa890b04865dba485c11924e203bcad1828f0fea126c121824d278e341a2aec8f10ec905ee56e8c7d06da318208cc1190ba60e1c14787f5093617842f6893b17762aec5e38bc51782150c1b698cd2aa227fc5dc86d1176e242cb60411989360e1cb33867b023205ec08f922513ed05ee33d8119244a4c6208cc49b070e59cc14787f517762aec5e290eb0fea0e1c1478bbb06da0854a5e83d510121ed41ab817b17ce5a1a088c1190222081a1c3c49b070d0f9e3be822b1eb10f8e2ae876487372d6c677438787c60d6c3fa8b3107ce09b413796c5023e2dd446792ff314a02a4a08833d0736400c1c38c6118a642021c3d29f2fbe2b5c61d8387169d4a7ebef8c64a0070f8c1f38b3104de0cf41368b752d8a047cb438aab0efa19fc4ef94c904564bf47c196b319d65de21f3c3e3166208ac1ba83e725fd2efe94e9313119e1732598c3e306b64b9c1ba826d04de5b1408f88cf0c1e0cf41219411072a1fd45988bbf188a318410a9002977f2efc94f8c3b18ce3164b13529fa53e56a25dfcc65177e3212973c37307c608ac1ad828f0fea341c10f92b525ce03bc9e3d58d010a0482973c3e326264a74912867a977f4b9c15743e387c617b45df4b4b98962d2c61d48d7828e235a5dfc37507c62efc2f687f5051e24ec1f3c01b0efa126c2f0931b07cd2efe3fa828f06e62aec5dd8215178e2f141f185d306b62f04ad4954f07462efc9a88bb898af32141d18c56a75b4f1c56b43e387c609d414787f517820d6c9c4d7df17754a7e62c8c4b074630e25adcb5b2cc2319a37fc3af0dfd400e6308c7d200631fa1f1c49b07c64bfc0448374a0070ed4b0643e381120f8a598cad715a6) (q (ReplayFast.packedGroup 6 0x16cb0b4055a8c6015c01f808b03f227e436c829b00aa016e1958d9080ab015402d95bf06721d84270849129a73624bbc51e78f06534c8f34e5fa8f2143a02bd463007e022c02a8057040e397c287805900b6585ca899727035e52b236cc6d928c5397e72f84c728c600fc045805905fe545e12e908f2a2314547d94e5fa8c600fc045805700b24f0c28694ad28c600fc045805500ae081c02d8e5f035e1314279832b2b7e1d84248858b2ef1542650e8176a9472f64a518be2a9f71a046c24f538c0611327a5cbdb2fbe2f8a598cf4b09923d4a28fc51f166153c661d8ad306d22edaa76c745239d539e2eb8bcb2b79536e19094da93cb539c77a89e52125539ea73846308ca3c02a73d0bf08ce3bf21b1c68111550d761b1835d15ad536e187905aa9b33eb4a70907aa99f0cf482f5177ad2a2bea301c60322ed428614d92f690cf5b444334f4d9e9a4284192907ca99b131ca7054b1a9865c4aa51cbe90dfe2cd2a50c50d167d527e7a8830f20bd520e1928fbca90356ec55d4ef99df23d42a3dc31d216936468478fb3216a36447a8538386ca4e0ca3d947f86da5a4aa3dd8b9180538be7178faaa8e351c415c5341a6823eb24e7cf51064e42d246bc8d7139d4e4e9c989bca8c710c4a3154738e964da2a34cce70c5d3a7e4b78e9ea8c710d4a2fcefb2f7a42baa29d7af26ed5136ab391e6a7c7182c14c94fd1f85496e34082be90cf219c3b2485ba4b6216a831d063057d4f863b8932aa78f10d40734ee785123b9a9ded299246246b2906c03d241947669de8acb23b230029decfc530c94e4ea098680a6ff06b45dc53779f8653f4a5b53598ec21d7c350892aa63342247a484db20f54bde4de9186941b15f450652f187462fc2974cac107462b3a968d0691e8e134483852c180365cea95ac2b92513180445a4b9d96fa2e741d18b88a4e35f5cbdf46318aea18c2931c92b0921491e48a82e0a41b00dc76a51efadc24bbc00d862ea3b30db46144921a80a24828ddc02705da0d628aac2eb072e1d749d8512b8b521ccc94450aba53239e2094d08f20be42d40948f50a0db151c596472b86561caa811d6170a1d264e12789929fd314748ef4f738ae26092773c24f0b193b768c989669d0f160cbd34e5f801e491a4c9c2d51325065e73c85cf032d37e619e8a27161137c684c90ab08b63c0a22fcdf11bf23fb422f8eda9bf3115c22d8ee09be33b747f484651ffd36168368ef108b641a268fc2eb07292da600f8df096b7043c6c24a0b84d2282a4f8c4d313e1001e1868006932b007c4ca4993803e264a5a6c61b2b6d1efe3df8b4c8ff71fec5ad47bf87622da2094c03b0f7d00ce019812885e724741794983803e260a15ac3c3056933be1b691ba927f1b8449f491b803e246a079c0f31bf1314e3b992628a1300f4a29406380c614225f7c08701024e6a5f6c6270c42111e00f858c87bb0f742234bcb8ee251323c8c7730f211e2e355878a84c71dc4968423f84c608fa49bc22f126d249e00f8926923359c448c4bbf89c2529a5b2cf4720d23eac6c89078961318a400f895b11e21742562c2ef12b525ce895854917592586a10912b173124b61778330921350a44fb85450a860da45a448f986de2a5a07ec0fd040d1ff67d79097055a3bd236cc03f29da022a2f1ce872edd126e0b6933a8783448488384db1ee50b4e34a89608283518c1e083b507762dc208cc35d06c62c4203ac07506be0d74564407595ee0da45f140138936178c009811905a60adc97480c5017e007c46d80750c4618a48c983591cf202141ba81410db210ec9a28cea8db301d408c801305a60adc0a08b75072602fc2f192e9018a007c46d86230c52464c1ac8e79241a5484042837506b618ac063866b0cde287c2f0842f0e16256c99b86d9028e3dc4b85942f255e5f348f78b0928be536c68f42d382320aec8ec842f0232004c06280bf00ea126c74585e10bc658a40a08b752fba0b4c24c87fd06e90b4e2f180750232004c06280bf09320dd400f8bef0c9e501449082d30b1914ae23190ae884f34c46978769084d1466b8c876d1a6d12661aa967111b5104e9c9946883633b9c8f64141802604340898119018a02fc00f88db040e031cb6c811500d201d42f184130c56188c31482b725ea464c974835b06ea56fc9f29319004e25e49f18bbf1cf24f840d88141026a1d9ca898e850d461264b858c5325562174434884d101e47ccbe68b0919de517caed8d1e893310c47b84413802604548c4401380265ec2042d2f104560d42009d2c100ea178c08c8413093601fc042956f2d0a52f4467835500260d62235c46b2ec24aaa009c22b08625de41ba80130571109eb6c8b0b1a4232646978cf51a1a2e2c69886d703020f3428c4413a58201d42f181192b464ba49388bef0c9e093c143849b23b20214ab79685297a233c97a895b12e60dd4169d6ad0d4262bc70d40e79df6423c23390b280eb046403a85e3241a193420998c509323a2c07382d3084e39e45f780650b8624b447c442786ae07ec21342d3867a0cfc9ef93b1296e0aea03ac49b023208bc47c807505da23fc062891f017e236c209852b12122d942c082eb05de031c05482e50bc65f74745888906ae08f412685e711e2163433e8767158a0b4c83747fd9cbe4f72169d6d9272651cc2b4885d241e20c416994751922) (ReplayFast.packedGroup 6 0x4f3c92683d68b2b097c00f85ed0b2a17842f3866b0cde188c4ad9397232647c434e92de8b2b097c11f801f270610cc21188891d160d5c102952920c64e0c1a982eb2ba2040415d924d0d023dc212fc59504f208fc00985e328f2143c26385b704be28bc0598eff1caa3b8c2f88ef48b6f165413c823f28f2143c9c185b7002602a47338bf50cda1254068816d0bc6104c9c1894506761bf4362899b235e55f45eb4bf584f2131c9c1882585fe17667498fb32162377c84745b78b2a09e411f946f0cf612542f18357040a46d42db92f7115516de2ca823f04f2178c00980d104f251e42879149270516562f68595047e178433785a50cd619c400f89450dfa4d249cb45958bda10cc211823f0bc6562484793931e4908fea29823f053640ac32e85b6847f514c2ec906f092a10748158279002619748348e8d203641d4778906b0b2a00ac412823f058a116c0598bf48bb34654837849529924ed22dbd069203641d47d588f70b6e1762a29d1950ce241ba9cac0a528a5465687a82790cf61254815938b232a0aec7fe51958d024a1287ac43320dd3db607c97229ecf43d47b391951ed94ba69ca8dd09e4f150c1c34eef94e65f7c53b499baee24ba41b698b4919758347778a69184a2f4c6048bff2e32266c4654eef94021db45318bcd1dde2fda770cf271dc1589e5398a7906da28c2b12c09f040d583661397df180946fe8df8c0507622fa2593d60d2c4a2c9c585562586ce0d7c6974bf5978a2ed45e08a5b17ea2ef2b01d4172a625f9a2c5d2352a62162a886d10d0772580a12fc25f11f125164a2938284bf02cc12f561186ae07fc1ab81fb03bd58361578cc706da2bda593c361164d580e54c839f151957f61d683b919e157e60b295f383aa017c01355f1896250f28dfc3bf07722f6a8d7c4132ee228bc5f591af270d45260b682ff098e399c19d98dd09c20d5c3ae943d242e40041eb8515055645247bf91bf1d7157965dd977117810ea65ed8beb07523012af0c21b042228b2606c2af17ba2f245f18a5f17eb1dcc7774bd797ae2fd45368c0d31b6309aad2d5a516220eb457f50f3a1e63a8c1348fd0abbb1aec360858ca333158c8cc95db9b62517406e8bceaba303240608966a063088459080cc940f118c839497792ee40c4582836f1a3523e6503836911f1573658a8b02875f0ebc1b789fcab93193c49055c182c623aa822c06512cd2e0e6128bff06c22f8a580c34b066127f64fe904516220e8458043af97060ebaacdc0172b452f0eacd8bc2ab7f02e40598a52a153115c85455798b6a282aa78d45d23325a62789cf131cad45e68bc957929e24222789cf1304d23b5a28fc51f040d56ee7d98e9304ca41baadbca2b0b193b968c983569ca702e40598a4a85c7196407d82e2945f28bc535836d14c5097e729826b04be3b92adac5151cd156be7db82651d2956961dc839f1601568e00a81bb1bd949ee8c983528f4f01cc10987a6a1fb05bc93d4ea5a1fa3a941348fd2ab3f0c8c873558f8c3641da98bc497262d562e1fa93ccab0b24ac4da557f8c865ddaa78c31d1f59520609d82fc86bb53c41ae9480aaf345e4833556d8c3655fa786cf0d21dd555e495848a9927324c279533da49a2e04ab685d7075d38a6bc283d52df2357a65bccb7074633a21d7d55719f20ebc69b4cffae2a38a41c948bf917e4cf466046c7b1661b1a318c5830c612e7667f8b9d1a3a0ebc679556f99ea0ea4698556da49a2e042eb8b828d8f16a448a86c70c4a550225fd4fd097d3e361918f8c9c87390c7ef4cff973a0eec1d08cfea4bb2454171828923264972ab5cce71169436686c8fec858f0b1c5cc55679a223274694963f19f143668a3831121ad2d86321864116c1068e5b88cdf198e068c6744f9f86460c2486c4b539f3e31d462e83bb16a5555e5c18b8eaaab0bbcba6554985ea3b7c2329004aa831ccc39891f0aa6f5c4ca8bc77f19cd0ace05c82b2a907123c9404055887201529f5ca1d02e54e8609d8338a523135c7db505997f25f7c6094cad8d024f7202ac43100a904f609d93ea82431d84656408b8ae24a4203fd8790a1d0156090805528c6022c03f8113021a031c6ba8375270641d48348f470b2a00ec00f906711fe04f409d92d120e241641f6830b2741022e02a808b02411b6684083211f650976a418f368117518c01f808b05360dd49c19069295a518c01f808b00b2545c7a3907309ae0974a708faa8243048402a86d928c604549c1906e82430dd402ac121003e518c02a810d022601fc08a8a1d13025de2603c639084a142a09dc13b180d54b6009863482430154a318121017e0434089807f022a00fc00f88db11fe373ca9b952d27b954dea31805502260434090807f003e23fc01f80bf11b6373c08a94af2ef154b690b84250705048602a807f024254b4a318113022a00fca9b801f28c6542c4c093dcaa6f007c009833b06620bb40138b21069a54d68958634aa5b015403f812128c6044c08a80132a5954be2129512aa5b007ca31803f2a1649544c0833f068e4f7431a912b06710486a31810d022a00fc00f812080ab0154a31803f011652b4a8bc03f03aa075c6654055886a01524fcc5151f550156a31803f0116015402c82ff28f2143ca31803f01160164263951680b714ac859405580aa1b6414d9463007e022c02c80578a1e))) (q (ReplayFast.packedGroup 6 0x59450e8487172f55246f680fc890f18b420e849d090e402425092b086170c2ca6d8fa8917f341c15c8b9729623a1c86b81f72a6255a445f8c93067a0e4a649c20103f214346495569808a59e4ab181350725435e19e82b905362e5ca6b94b12cc2235cb15956921ad58ae263962b06e9396e08781171cb559860ba876328b6131c8d282552c57095ca6c545bacf25cac099813524312e5e6838b97067a625493591d58c1e0d6c5af51c1a3823eda8bbc73322ee1b328e0c32329c242625cbc2b923aa2e5c683c27506e92e5e00f8b9706ea470421d850f06860924a898d0724314706312862d003e10748e08065067a173c5ba88ff2326516c4c54b978c4a18b400f9193067a0dd41258249172d55a6b1c9634972f23fc4c595dd09664e72163cb97058d44268848eca858f58ac16351d58536420424e841d08ea41f67d690851d1e41f4ab491d4aadf143cb309022966f2bc41128cc2873b0e7459b448b891a122c07c97acaa9310ec94c833d312e4a02a34c4ff09814fe666095b119a937b6b2e843a81fb37b41a180fc917f22fc0fb95d523c94e764c588e50d414be6c099874a27f5f7c2b48b39171a55245c7485ba1123d24842907b20b6164c42d83eca2173b54a708ef4a19f090c13a50cd893a3642825d3f9093940b6779907b08ca420a7f1d75d29864b2a7eec20103fa07627edc16502d64be27ccc34528d13cf67d990b104d23a4a782d4e11f653aae7db90bd04d23a52737c09f2a4132466e1817711b604dc1ac486590ca50023cac33f06820e3c10182068f2732447558fe31f323f6c737951b0f261e52755d50f22963aaa4c3d5310989239e1858f3c83ef239c9ce898703ed239e4c388e72739280e7ee8f05219a116c5018311219d32e638a8cb70eca32e431d8f5e9dbf59c476f9106a01703d42494fff965e151c55b4fc98c8621b27d3d7df171a2d865b09776995755bc65586431ac10ba67ff8fa71f920ba480549b3a0961d9207ac0f513653fae19e86a09dbf40b47f584651dbd40b6a708323227d3aae11b94e10f9a442c81697011d5559c689d94e120092d7eb6c8b5ea2731aec89c849cacd7538478b90cca7a759ac5a14f9f96824f4a78bd4e11f3d3b66bef8ce52c5e322a648ced929c23c5a5afcb7316fe5f7cbbb8643190e32441d38b5eacd729a46118bd327c23092b31d5450671448e3ac85d089431d5c2505109a2463ddc2689108ac2b5854a99532fa65e143a9e2c40f27892f3e3218641179d0f8e2d486250e621af424e892b07c5529e2e6898aa65f16a4b0b95130d26529c4c586250b925502790c643265d280e5018f209b8700346e15661a72e544a825c5cd0cb52646abe899129c2412ab2ec4030a1d59365878b2f07762adab25c3292c2d59164c5892b0ba13226515923c95032a046608c8919ae0864b17564395ea330450b8cd48a635f7c298510f91ca1ce2866cfdb219a0c448875107a20e53847ef438f840e0e3ca40563d91b60d62941c707250605e429188db12f20694a90514b83ce16842cb914aaafb3f7c17a9106aadf55bc69897771a6955bebef957ca26b2e7486bc9611d974fdc760cfe129c24422744cecb1d3a3abc74482e91d81413686b904d22820ba489a4ba78a9615245a445358a92152c29a8ba68aef15dc8944cd38a5e334a682ccd50a8a2db265bccb72ade0ed41ce8d04858f2e5c1634cb7996e331a978cc2725e22ffaaead5312e4e5752b1cc53d0a962dc2aeac39507261a6caea5635acea3ddab17c64325b1457e2eb86629e67450c799845b22bd480e2eb9202ac5714d42a58ba0ac53458c8b484cf2275576e4f48ce8ab9b06bc292557da5b23582aa4c5d71795468e50e8207234606eaa29c00b3045512629e853519bd4e5eb939531239d2f265f28be314be2f243219904a68f02c4082479583ce1e528d5c5a90c4a248caa0513992565502029d1ab00a544ce35d873121ab26644c5504ba096435489982e922714bde3ae876107c546be2ff982ea0133dbc3664f8d93321632261d7272892130a721ce431f1a40241928f3ca32b0dac55b4d1f8e22347a637cc6f18b60e8c6275149a39a143403f4af3855e2bcc1b68cbea0c7321c64e836715cd2c5658a8d1106de5732815c0d102d2406e0eb8f2ea01b0994135900c9edb2f6459a83a117b53c9604e82069dc710740334eb198624d1c62d4d97aa621a043a24bf5967202c453148e397ea238a607ca7701622d525facbf51a620f0c5c54bf587720edc5d649e78436279a5ebc09d1b2d27c6374859313e12c7658e8b0506c22bd2517d0691de2119483948f991f228ba533cc1514ce2fe4b9f8c0e94c310cc073451b8a02146a50ac8f10cf9251620e8b089113086c2b1885f10c620a48cb84712bb636c421e80d70fb91bf65ff83b5184d0a3e8df8bb7051e2eea2f8cc672fbe31fa2dbc76f1d6116565368a63074629822add089210e1c7c841435383123db212fd4ff0ab6285211fc01f047e097c2ca8279270651e42db86230c5218ac8c9835305de2c244ad850f083a10142f8961127060bac20989090536131c9c182ff279e4934aa491088be30d4c1758e672ba23cac9268f708b6f08fc2ca827904be4e0c2db946f06ae08148da835305d60afca5b88aa8b6f08fc12f859504f24e0ca3795d106ae08148da835305d609e44a882bb296e) (q (ReplayFast.packedGroup 6 0x10cc8574a839fb62a0a804d51329da01fa7edd21314693416b1c8d049f7b1ef416d4eb7985a30942a38b469d0f095474b4e5b85725374a5b809d209536aea52904a99ff3adc17a8e7499730abc6458b7119ca4f845424cab93a62f52649d09908ca43023c9cef30b8f41ec22d907e8aef424484c84cb212512fea41843a85e70bcc9c044b5a5323f0c8d64489afd21334bf544879d2e49343c940e9ab0e3f6cac0405780ae03a415b811f092e1a04443440d861a3ef20f1c339049a43f2074c40d0876078c07480570c02171c32d8489096910360f18057056e56844434251aafe3322074c40d00ae078c16b827501d2180414d82512e26121a128c4c704a20dd2243c275090e0dd2206d5a703c703a402b877f081a12fca5b80a51f86078c9f1440d81d210342bb850d0876015c15b822d05360a141438c93080a101c07d93df312a36ac87e8e849927131c94082751d2e0b841ba820103fa509c540d24d220d15de206843b00ae15dc25fc4bf081b03a402b840d014a3f0c54094b727c61dfc0f1c34103c52a0602b840d295603a43009713014a08b4bd78a81067a324ca02989521fa0ce2649c37506721dfc28795130272146a540c057081a029412197ae91773ebc84a82691d211a866138c05185a285c5674535a9ae127482580f904a904eebef8b3681d304ec21d80e900ae14d42bbd65d0d01121e24390228a6b04ec25fc057096b0adcc3a44878652364209dc057093a04ec2068fc308960dd413a8243067a4f8a206c05707c70adc44342d18c5a08b425f939c827712743168057056e08b409d8b970d7a4f7c495828b07c6412a09dc49d01d218b402b813b07c60b449ef43e39f86270ca5b42d1883a3f0c116850f2a2612d4773413b856e04ea145c22d04020274a6e923905e20ca402580f48277107424e91ad1502080404e95fb29b903a614d84c701d204ec128c2ff2f8104ee074862d00ae180415b822d06ea464c13a824304960cf4aee939d09c6012c0f0908119260a2c8ea40e9898e18b402b8601056e08b414d849d227203a409d8e9727be464cafb910b296e4afa09dc41d093a3a14316822d065205bc0b384e301ea5a442508493273a3f0c225802704a24f8a074c22d0c0218b489c849d056e0dd48c9827504960cf4472898b0d42138c25c84af009603d4b488fc32095015e24382b9003e0a6c02b813b017e031406380e904ea3a5c20682d1098e0f8c46d8b7522aa4934a6c42d186b622ec5d394d123ca0b44b1a43e3883a007c05483e32dca396a206c35b018e3a5c13a80c5003e0cbc19497a9081a2dd421d8393249a3dc4a64840711fe059c45d8ba70aed103606380c5083a043c08b8cb927d50f8e1ad832b2e2646c40d8d24d03610b46aea924c81d3015c24383e300ae0ae409d94d7018e0314243829b065e0ca4bd480e916ea10ec1c9853125324694a6491350a4a14d4b1440e9857204ec063801f018a5ea402b8487065202fc17f829b092e043c08b8a1d11fe05cc1b9877f098e0134a6496d9047a183c1ad8345049a339c317858f01d253649269531256e3a248f18fb681d33aac4ff8cab27de153cb7c8ba916c603a4168413b80ae0a6c09d840d19fe3a5c6c88fb3211e5334a684cff881a0ae409d8e9704ea015c243801f05361074a6b849d1d0e11d483e8cff0b520cacb89888d2e7646c482588f5249933fe00f833905d60cfc176924d034a22fe06080c9004d103615c813b1d2e015c243840d08760ca41978045003e0a6c4c880c1315a075caf9440d86523a5c13a829b083a127423a907d20460ca4022801f02da52b467f924c8277015c243813b07c70d14a9b8e8482770ae424395c1117d015e243801f0c5a189402b801b2a820ae424383e300ae402409d843b0672007caaa82ed1316103447f413b80361894316801f083a043c08b813b2a820ce209dc13b289d4026243805705720f8c197832920121074b4384a106b14026194801f204632e60b3944e80af0ae41f18487003e0a6c02b80c1019232e421d90091b221cc439986bd21a940260eb81632be532e620e849d197232de194816d2045015e15c83e31d2e121c14d8cb71322015c3628d90932353ac17f8045065223f4bd49657098e264265bc2b907c6121c20e849d196e32e6312862d003e55548c99644996f1274a75801f008a0cbc47e80f515035a4482543e38c5a121c15c801f172e0f8c8f785310876125c087811729923a1406380c5003e0ca4bd48a1d24d623fca9295a287c70ae424383e3003e2a045cbc7310e661af4a534a81ab823a121f1c4870572007c14d88bf07c610ec2e7853113164a6435e90cc87c7007c74287330d8a0f8c28748bf808a0d0c818453186e639e2243cd07057222fc06380c9018206f414d848729622e5c298833d025114c63078e8729620d6c20e849d08ea4a64298833d11ae2a02298c01f0c1e0d6c1a2833d0efe0dd4673882711ae09244b7802720fa386c2588cb70a6232e25cbc0c7018223ac0eb8135027205945cb8ded883a5eda243c2b9117e0324060801f090e37b421d85cf00ca0cf44c5896f004e12e470d4ded8c4a18b4063801f083a127494c833d1bda44e49974ded818e0324060801f11ae183c1ad8c9315035fb45404c9389e60dd4124824b004e12e44c54487857222fc06380c111d6075c09a81390266) (ReplayFast.packedGroup 6 0x3b5c5e4507f9792296414d8fd32f8242d484784d5215d3f4e7e990ff06320c747ef4bc98c5a45e483f860f179135665d585391ab12e9e5d38960a27f107c2494325a7060c92792c2ed05de3c9272dc41323b255fcaf6886310f6198c32b85d7157b51d464e4657957a2f541b68bcc869b08a48bc834d1cb6619c114865706763d2c879c055279d40ee682903a9cb7195c1a6862d04520cec9c180551fb2396a7a5d3831e9527ae2a298e08caf0d3411497d90cae27acc33972b27064a9489f8f139faa43cc2328f12a27f4e0c7a5960d1e3a3c5283fc0551fb127ae38b86572fb20d34114860f02ea138c28689ea9fe7151489f49eba7065cac0a3917913d5396e8bc8f4a93d75b6415784bb13d65be4058913f16e1195e1a6822906660bac995822906660bac7f9813705fe5f6414d801f0cae131c0b797c12d22127420e907f1cb5449e89388869fe708a4199834d05d63fcc995d86726554e7692691ed1e3a43a2995c055256b4f3c80fd24d23da3c748414ff386660bbc09b801f1e4a05bc32b4fd9a79e497c0804fd3a1fe567c7e94f258c5a2454490434d869a08a48bc41a5810209240c381a49e2b3f648744ba58a8a14bc5d24f0b8e1a0e621a6c34d003e08a4787860f1e163fccb924f0fa03e4c047e593d10eba1d8430085eb23e13c2e52c906e9daf10bc218827a869b08a419d83331dae1dfc1758f0b02de08841a6900b20620ae4a6e860117723c92785c229256a3b5e114801f2e22262c2f2915a869b0d341a4956b04e527ae76b8f151e1627ac78752dda326253295ac33b1d52011402092b504f5471e3b886608caf18b431291932d860cecb888ea92d7a262c02294dd0cae093c9cf515b849609ca80fd30104860a1c1388357010e236a805cfcb04865ca27f9c2af151a1dc465c932b1eef418c1b68ae499732dac1b68aa8951b33241b68af8864b05d4546906720f20c947a34a8da0ce41e47788f4720d2136c8e34a59886a510a2e1c54f0b85293e96e8a4f151a0e8452c41ab9eee3f841939128814f06ac0534b6f8682339a334c52f0a8a2dba114c057085e08a2245c48f1cf2122a168c0f512561f72114c0570b56402c317860130ae19a402a82d1098e3fcc7ca841909be32e47a88e93207a428c85690af068a0d04016901f012608a482f500b8cd20dd438b805505a23fcc02b8f9505fe131c7428e971f663d4485a803925a6137c8564f958852015a421cfbf004d13f636b8181108613f27a1cf43064e3e52334d00b0cd2015a805c2d1003e015c2d5833d068a092c65c84df27393e9e01695049973545c3174669886209d2168c2d100ae16ac6758ff328e20dd4b0485ab07e60034675801f0c4a55548c98e8529ba262c48a84190ba10b4616880570b560fcc0218275001a33ac19e824328e2503ca6e4281a2b64014829916905023e22168c0570b560fcc021827519d60dcc121824b28e20d1419e80571fe60d6c30788d70b560fcc007800d19d60ae4a6e93e305a248e410084290cd223a4b6c8fa71971105e00f841720161272129ce9b0a4a094c4bc538186523232997c42f00ad3d8e20b8f62a57f0ae495ed72b256f0594475528389424e728a5ce931f66426cb4090b09fe75f6402b4fefa296079c7f985931fdd147e28185010a3d435e0b3813302ca435a909cfb129c2422a8f7c0f50921479e84a94e11f7147567a890ad236313448474fbd850e3ef240cc3230612206289cc0872e862fba86bd5632e113c160bc82c696471a04c3a41d99646076202bd0d700ae0a6c21a85bd80aa09b412b908f2042426c7d98f050b7a131c8f387cca26b007ca758980a26761d4893cfc305713c1612b8f048113022402a510b8e6644ca86bc42500ad32deacd8254851742d484789eb2159015e65b8057051622d414d877f298655ac37084330a1e131c86a97c09ab7075cafc4cb780ae0a2c1b998668b8714e46ad44bba24e0aba1c1d3972c2d0be6b2c850e85170e0c145805705f202fc062801f23f248f446d85c32dee12ec47f49918e621ccc95e44bba86651821c1c05704de0a2c31285a50bca0be415b9597003e262c219842316ea5a1cb7b88ff030a12ec1c1865b1ede128428784b305f64e7217cc057218a0a2e02b899105161c24a0b82b705f247e491e85c123064ec217cc28b003e015c13782f88517015c86b8a0d0b4a59a48fc84230866264400f828b196e442ca649778a217555c883c4910ca2409265bccb706e90a2e86b828b06e9435e4c8801f00ae09bc2f2898b0866435c15b80c108460dccab7965f30e25de286bc057086609bc15c8fdb30e93b7e4b58fdc93233b7c4c88057247a17048fc95f706e9435686a908085f318942d285e505f2262a86ad0b506463eca17cd19305f257d24c8cedf06ea3b7c00f862500ae169414d91f92cd2550414582b70866364406a89908517015c91e85c323f20ae41458fdb093a61d283fc8fd20150a2e15c85a523f259a47ed93df0516124a7edd8ab296d3b7e00f80570bca18947ed82ff1dbe5cac86a95dd20fd43567ed82ff1dbe5cac02b826f0b4a10cc72190cda9e6408a83fc4331c853b7e00f80570bca3f6c83f86252bba131c12b829b08663b7a83fc2ff003e17944c5826f02ea012c21982ff02ea007c8578e43058e1a4c9414fdb80ae0dcc14d8fdb098e10ccbe04fdb9a0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35d4b6c805f01a2324c02a92710c6a183c20e97a92d22412c25a87070896519439c9561277a1d9c38d8e5b1dc241f47558ff32e1d12d6b6c92711ee6183c25a98711f86396c00a8e87166d35d624e8171014a05b4649805f00aa02ec31a841d0a1e35d466ed5cf19b935d623a927102da55647f7816302d202ec00f85ff090646049868d750896077c01382091c863c1445d8eab09aa362a782d4051dc3183c3f48e5b0e363ff2721c97720b222ec755920d07da11944098ef71caa3de477f4d7582da33769249512992710cc6494cd3816229d23c7c6010f1e4db2658d0fd1d51324e05284352d8d23b625a94fd277920ae56b97df15b905c602f88ed24e205c4052882b0b5610c4214952306b640f47d9908121623a1414e963b1ff920ae052805f105632c419c8c9305d61a04c51987499630c34415c0a500be12744158c9386723a1417593df26d920ae21a80a500be23b4938817106b63a1474b882b16bf5fb482c482b8c1e017c0b8835b11da127494c9271086a02947428e97166e1074286882a966f03449e9871b271120ae263805f11da49c405281711d0a3a5c19c82ed1fde0d6c17f86350e2e02ec30781bd203213cc28895cf035e078493b81dd093e10f498680a90ece0824014882b2f362cdc28a9039053a41ea59bcfb11cd241047d749f99f6e0a7481f45bd9d6a16f24c3c1ab0b7923b6052837302e1157e68d8325afbe352a186cd9103573e8484041718676029602f817124e206ac05280d1254a0c320b8c05f02e206ac0528175055e051cb6c90ff2df20c941ad850d1e1e2cdc663432580be05c487f80a5044206ac068871b2a4618042d2827b04e635d4121964082e3017c31a81ab014a12840ba97d901a2157c192804121ae05c22afc43323fa61d2192c05f014a06ac192835b0c6a183c8678275067a23b45af926b0c021e3a192c3010abe09ec2198fd28357261c02f81ab24e20294068860f192627e438d95230b560dd419249f9855e0d744fc4c9391ae3c1c19e80551d2e390c287841d09ea3d342ee8f43204d27e65698bb7188a539c6234987898e017c0d5927106ea4e0c4c3805520d23c1c9e789f890af085caf041ab80be215c0d5498780be215e2d59523014a034442b871b21fd215e2148e42835702940d58857130d2a363df8caf27d230ea4c3c2af3132590a42bc1ab04ae017c05280d121fe5b6426382af10ae2c9cb928cb90166151477041ab814a017c46b8f07067a261c78388d7067e095c05d82210356548c2d28a8d229e0bf2546c38d05ee081c04e8bef04e906ae46b80bb0c6a4e5c8f28a8d05fa314409f8f0503552a360689531058e06ac38d91c0930f235c4c384f30a1a38e44c4d8ab1379261e46b80bb09e6473c0a1850d130d0b468d7962530e104a6a248cd319a902960528129008a017c4d1930d017618d41688045274e556c9d380cf012a573cb48904b3036262465842d1814a04a4022805f017618d44d1930d274e556c02280cf012a5a4482589d88253017c094927100aa0dd49c18f07279e2f6c52f8be511722f8a094c0a500be18d4546940f3146235c7c880bb003e04a42d58079008e5994ae7841713120b44658412991ae0abc0de812919265fb4b214c93a03229640d7835b03ba082442b4a8d9f2202ec31a82fd274e50444d19523010e3c9253cc53d2ec5215e15784f3093e14344178cc715ee337471496af28b120bebef8af11b4e330a415ca791dde20ac237847107da205c42b85512c3e5f7c430968f15ad20ae417882b101e218c1ea856918c129e65468a78814b017c052927100aa0c361ba938320ce3bc48bc93cf1f560aa45db40a580be18d4052940f03c20c3487f871b2a4648c4483c5ab110d0c3612b8635281e12848c190ed003e63f41ac824304924db44eb88ed0e360c34aac8c5120ba1354649430d93ae131c0b58165004e029c2ff86330b56324c78b830d1f51029602f863503c202ecaad93a72a461694052805506ea45e49e78f4a814b017ca9185a50b5602ecaad80a5001a010486787e8814b221c4de80a5120e5eba87fcbc9055d3c962d290ce9ddb0dd483f4a039dda0a7a40cca031032117a787d7df07aa2bdc5428809101a02cc3da87a5310e49125e4cad3188a285c61d4a8da73e319445c8c7c869b090ca3c4229aa5e143a02fc229151a0ccc1778a8d069a2f240b6805f06661894aac8169003e262c7928f0f2b9e05b436f8ccb30ea43fc24e4f0fa3023c3a792cf2506653c3eafd86df296e0ae4665d5c12ba10d4eae080c1227209c202fc34d151a2f240b18169003e017c15c8353050e009ca02824d0ec2259a1a9c34d151a2f2402f816d2ab2332c443405f82da55640b18169003e57040eb80c103aa240c013827100be619c21d83530939332e546833317920d34a5285ff0b4a332c15c82eb296d332e8c0816302da05a400f95c103ae030479582731996009c1a9c3530a1d2f2619d8a8d84522a324c4c98921012a365469179055e2f24833907920e61c8c6748f0f19994e7e6af97df1a652a36307801f22f20abc9c1972526562a347bb8771299608f4894d72904e53dde7bb82ae9e1f285c57e4ed99fc20c7489442519db2321c1288cc6979308a45e4862d003e45e478780551fb23d2a995cf0f27054bde3ab92f6a1ff143c201807ea0ff4e0c6c24bc9a0fe) (ReplayFast.packedGroup 6 0xa6cb63869b2b9253745dc809d23be121a34dd3cf273a493420989091d9516e62dc869b29d6595a34dc05f0b725f640a086230c521e7415c82852fb2143cb0c83290d351e7615c801f0a1e5af411092f729ba5af4287818b0f3a0ca481182d5049e468c773479d847e593c773469ba6ee221a2dcc05f0c52188c00f81410a1e4bdc2dc95c12c9657422dcc01f00be18a40a0816902c6143c2dc967726a25c543ce870c8b730ae40a0816900be058cae497d9296e221a259c213161511ae9f78bb30a8a358a227c5430a9e2dc2204c21b08d50f06204895a83471514613414182820dd49c1906f00be0f040d1814127060dd402a8671092a10a4227945b279e3c1c55f8bdb17d22f8c157971d1669113e14d906703ee2d9427183df1b0a519422741a382820f049c1837500aa143402f801f034612cc15b80c9018216e4276842f1e0e233c9e782af282e297c55f8bdb17d22f8c5ec8f612fa222622dcc6230c5208fc0cb843b0bc216e44ad824d059112ce9c183751e1a13b40f041a382820f049c1837500aa017c14d8429047e068c95b8b64834710a402f849502824e0c1ba94fb057105060d1805f0bda050421a88cf086212cc15b97452072025c1cc81f71ee112cea31814085f732e415741a380be17b40a08435297a109421880810782007c0d1826d1612597c259869b0182301c17d8bee8d373f7415c9529164512ce21a84310102007c72180c12265068e00f814100be17b421a88cf08620f0431181a309e663740f082b7282e473c97a41a380be17b40a08435119e1094043843101020f04311801f09c6390c75f80c121da54a422698748283068c21483c109be12cc857908103ee0504a32942e89670f0402f85ed034613b413d8275067a092c1248ec687c719cc336841d1bf1068e1f1805f0bda0f04263829b003e09ec13a835b067a092c124834311ae256c763822109660adc279849f095e1a6c0d183950cd207dc76544b38572012c27984b317ae009a763c3c1003e017c4ad8d4d83c2301e06480c112de009c2598e1a953f150c2978a9e87c70f04271805f0bda007c13d827507c652f44678ee91fd6256a1f1c3c100be17b413a92bf092a1a041f1440dacd63ea420694d8966f092c4e243c187820dd402f85ed0782007c59b94bd180e09b421282f91611301e00f805f07822cdc2878c072ab2017c2f6827507820cf446b8ec7215d301e2f68275119e52f4774843b12b613fc7f54b378bda19cc336841d086a143c13a824b06864b9a1e0c3c1270641bc02f83c1270601543118629003e19c42148495083a4f3c28792f7166e05c47838ec7251a2f7a59bc00d08a22cda0b8c177291a05c21e0c05f0bda0a6c13d8a591dae021c4678c07056e35340ba97451dd6025c1cc81f7078255f26a6c5ed14b2233c07a94170482143a603c05f180e17b413d80871dd640ec1574c0780be17b452c94bd04f6021c00f850f03c2370ca468c069a8f42dc26790c09a8b351c6a285371a993b1e7638cd50a9233a2763c53d0a86336a744c2d5222927f69fb8e8913fa01cc5274ea58d8e0dd2739cea51e2a3b1c1338e729e2b09ac13290069d9b403476682671ce93b6678a8ed906320c548085135880a498a88cc43b1cf208fa5eccbd917d20e8c5ed407797462ea2002c799000a01da421c2f71085029e7ee80a69d3f078487681631d3d435e35d87310e66529a432c86503ed41f68a98ec5200a61548b24d478a5e150c6a34f2d8c423cb27b2c22d1ec92aae5558a08a07352b489a4edf803e3b7a2e1c5450b852e5e1158b96a06f1a04b01458b8d02162a813c013258140660d7984a9d0f007c9234007854a001a62cce8718b1195632a93c4a0131dbcc044ff386e6015273dc22f1cf53f9611691369bd31ddc9f84313862637a27d8c11724513e8605e8fe49ef31df498d4f2d84563cb27b2d1192d9927161179036837f07e40df49ad876a271248ec91d13593d3697e867a96db2db466083b727f13d0e31e863f0f913c9660f853318493c5e2d28f0f8bca1632782cd0b1a3263dc68b4eeb9e0e558c1804ee98bca10ec2e782749407101c8f748c58c82328242bc8570ad10a8e1b788c4853f280c151829e9da7138ca344b7d873e2df20e3c1c3038e07147694eaf84b23aba770c40b09fe25bc01382ed02c6386a6bacc312fbe30ca07ac42501e92de64b781de874b0ef43df83a516f10e6e1cd8d7527e50f7e00683de9d0f0ec41d283bf19f5390e0b58165004d2cde2878b372399362e83d85151f5935d670b839a83873d9487481c31e11324eaf48c62966f402428741718266142a07ac42304f502968c1808480bf05c4bec805f166e49c407a80a505fe18d438b80bb00aa10eca48828b85163eca59bcb37084a05c402080f5014a017c31a801f2d22128464997a91aea143cb5e8c069aeb5ea406897d90c6a007c0b391ef2c2a61d2649c05f02e203d4052816d0a1e5f6464949879346261a649c18b2056517a59bc05f192603440b880f5166e47f4bec987499bb5af428784032a41324e052817102da143c02f863501762cdc8fe842319b92cdeb6380a4896b14e45aa42a985523ba414e84571dd503d602f8d7501a2324c0b880a52db203d4a2996bd093a01549388f73083a12d47438ee0896b4ef417588ec81eb007c0b880a502de12740b380f508ea)) (q (ReplayFast.packedGroup 6 0x14d60218635086a10cc02184950cda14d4c0988868a6b0d6c29a88cb087a221a29ad2251d2e095400a848daa42221a213c42715162a8216ece751d9e0c4474e42298b86576a04ed0b11f66099c837404b8c9e5eb2021c01f013a16a40258229091a16e429a86230d9a3dbc16e82e907e60b5c021827085bb007c246809d0b52012c11485b90c464cac29a86cd1ede196434982570c560a6c24e82dd28cd14d631285352bb916e602a804b091a08a404e87330e62189431585a90d46007c64485b90d8e55049c186cd0d261a5493d91cd010a0b5c0c182e9279e0ae431492d114cd18a6022817685bb127416e45b98452012c315809d003e435c885814127be1272246c04b013a08a42d4801f091a46ac12190cc891b18ac8d58ea48453007c04e804b091a16e431282291e2e1aec34a9688845316a4311827b04e6435c36686930451188e3128b970d7a3c5c13945b98096123404e86250c5616a4307801f00aa3f64311919f2a82464c31d85b927063eac8338e8d1e8e0c8455f8be517b6064496c46238c5601542d48fd90536188c9c18fab20e641a4a7084c9098e1bd483846238d8a2e5c72f448d8096027431580570b52007c31186290d3633ac1f982e929e645dc006937729ba48e410084290832123234dc4eb01391a467d9908106423d42314c6250b521b145cb86bd07e63c5c04382748c47012c3158057013a18942d4801f23260dd42dcc5a90d8a2e5cafb8ceb253e0fca16ed0fb21de132487c404b85ba027402594b08a6b17941238272878341ec7a484d721050ba667582b885bb0b7402594d101390b7616e809d09de138427582ff053618a216ec09d09de13ac26382e9086610d41e0827b05b90f0621982e9009602742d4829b056e5cec3178dab0bfa08040fe839903ba1a6a16ec09d086a138435f82e9009616a4ba983c105b9121e3ab912285bb183c00f94d72e7652943178dab1fca3a6c16e85fd04020e6480f96d91cb6121a1e0c09d009616a4b9d94a51b56127407d853485d30274025808b80ae13aca6840818ed21c9a025c081013a1b2c040804b013a022c052c32d2d11022e0258081013a16a46ea4081813a13ac2638623013a16a414d801f09c213bc17494011afe1a440458257014a02040438435078244cc15b85b931ba03044b791d68b7321940d88ec0814b17b4025827a8117027417494010d221a3c2d48d7f0116012c3118055143e23ec88c9241234a0adc05292b485d30274025801f0d7e256c2f0915b003e027435f895b0bc213bc27084c70096188c02a823f0b9e10ec24a835306620bac11f829b0b72573434d404b813a012c19792928097012c04e82e906e61b2a314d1d52f810ba6174809d0b5235fca00804b0c52007c275850d0e2a1bf47f181ff31ba47fc0d846fd898e095c14d801f049235340d886fd29b11c562638257053659c237ed83f138207da314c2e9013a19cc33692368b8727a42978ce2884f290c549953915410e4667d8c9f1a26213c69542e986e6012e04e804b065e1b2c04e84ef0095094e37e8be28097012c1ba41a39e3a068c5a4404b813a007c02585e10cde19ac57d895a809701540254197a49a4472025c09d0656012c0cb8827056e07820cbc25300960ba404e832b003e078415b80c119d6032421d90231dc2065a174c09d0656007c35f814112b6173cc6e946084a7012c04e86230b52007c339866d092a0d4c9db86bf12b60cac27098dd2b9a16e4a30404b813a0cac02594fd036242bc04e801f11f6256c9d7804b013a0caca7e81b10442007c339809d0b52188c33691f12326131c195886b11f61254a8694fd30e20bfc14d84eb09c210748848b0901fa0e4482682f505d106c62e1942f175a14dc5d0404b809606c422a90ae8363027414d801f098e1afc4ad81410b9e3a5c20c8a80828313ac21d404b809619b4339809d0b524eda025c09d06560d6c31185a9003e1afc8c989450c46027435f801f0cda16a433991f10e2a256c24a835305fe197414d9637049e445c00f84eb09c234ec29282531772012c05481b113fa05044ff970b084e5d1c99c846a86a73cac700409d813a18ac02f425b8ce619b459b4141949e4cfa04ec05f04b610e40a086230c52015404080870fb60ccc19d82731cf60d4c15c80a1013a242449f850e921305b41108349040d0d4e1a9834920611f6e12d8ff302811c36a998886890f41cc3868ab120de01cc2148a191cad0f062938ebf0a46028c9e5845084b7050402f801f04b60ce424383c087c706841c543c18782131c0a0825b06720cec17f805f0c4618a414d801f23263a1417783e316121064be0470d953e2a7429b8aa08b73188c339866d266e256c38a85cc8783050412d833900be007c1e084878bc22b121e0c14104b6017c00f83390c4618a428792f71d0a0bbc1e08b0888ab2584a10897284b7050402f86230c52007c24385ed0bc219bc33585b9098e05b4286816f02ce1c34110866b0cde19c42e997d9028e188c314829b003e47c4490870b196e2a0412d85c3156250bc22a8b8b19de2e7a386c70d23e11e761a19022890f5f640a0829b0b7205b40b7848726765c5499d809709c623f429280950442131c34d87db23be3a5c9268f9f1d951a6e13d869a890f16e40a0816d02ce138c0b797d9090e519489344878572131c0a0805f0c46) (q (ReplayFast.packedGroup 6 0x79606589e48053032c21997e524ae032c219849b00520dd4a3797e504ae107421a850d092a1974263835b003e0d8c06080c911b605542798391243e0d64124824b0b5e0794603896f0b1a08a4c4f8232872306bcaf88027204a24c20aad0cf06e903f611980fd288e4c14355842702aa22a44cb87492835055669089f3193227bc58581551a1903f6ad5855f01f908ce66297df282903f6ad5856307221e2cab340298866032cbf2925706c610cc24d8375238610d424a84f30052026c90b851d01f900a600f80cb0866126c1ba8363295a1434bf2879d09e638e412b84c7046606c43a2919103ee00a442d423389e6143471c94eb083a10cc14d84c707ae07dca7e8fbf098a033409d80291fde4004119851522851e76279857f036212bc2d7897a81fb03f413a4363819612541b14155879a191c0aa45d19152157c585449b8ba2126c263879d08460bfc06593dd27265624be0479d8ba2032c33d45d186e6032c24d85d102da03444f245d188663fbc06585af083a10d424a849b05fe1974263835b003e0ce474282ef06820bac47885d10b1a228c74b88652b120c2431486810f3a583430f909690cb2eec7d28bc1178a5644ad4482f8436466224dc0cb093610d48c442338cba131c800851504661f443e7886f0f0e539489890d3225e11023cec515114a20543c394e51fce3fe224dc0cb0f3a10cc15d849b067a0bac7ed93dc89370b0cb81849b06711f6e88e916922ce438400390528f3b0a6c17f865d098e032c33d841d0f3a3fbc8f386292426539443b88790fc21f5445294b51f5d1e7616197031d2e126c73e436386c60afa393c46308b23e1237eceb91d66118472c45bd91ee3ebc2cb9094897f51343f844bbaeda3ee2184cfb90a2a425209dd64711ad032e18480cb0276109404389870b790c2621a813a83c70c247a2413b808604ec37e85a90976078c28684be8deb16a425f41e3803e010c09d86f50dfa12ec92c87310e66143c35d87271332078a393c6fd0dea032c00f843b0bca078a38ac24327bd1c3670b93f285f30be428783430a151bd637e84330dea04ec065804304ea0d1489540fda19e03f237ec13b00bd1bd609d85c28d934f9c56e455f8436469a1cdc7fb07350f9e7a494db1f5904ee06585ed04ea032c2f683e70cda10ec09d877d13be3e74b0a977887cf032c2f6827501960f9c09d448da33630f46178c432c7e30e209dc0431e52032c2f6813b0ce610ec36484bb280209d428790e3080613fc19e855f1b861b1c24646c9819617b409d867300863ca4364940104ea5d0419e86f50d8e517a37ac4c711ae1762364c0cb05fe131c2f6813b0ce617622cac595212518a6ada8e908abf235c8f29643055d04ee06589df008617b409d855f0976370ca9097410d8e221a2dccb850a9231fa2afc13b0086032c79485ed0976500413a835b067a5fb446b96430abd12ee1b980ca8277010c06589df0bda0d6c2868629028e13bc13a8373067a6254ba086c7027641744eb846531f904ee15784bb0d365c6409d85b88d8f0344022901a8d370abc5698c4128d63112314cf2906b60dcca008275219e0cf446b82af179218a424f84f28c532a0c41785b999d25d1c9b18cc68b2b14547db45359b1214920f2cfef1e823cec79c81e524a25392261cce71f1911ee26a84c921750b4661d92af1889065e4678738819701540cb82d10b52032c00f847b30c261f4aa044bf81761b3223dc1970196010c2dc8f9109860342171cfb3139e1762168c0cb00bd065e2e180cb86ea032c0cb80430bf616a400f89530c6d065e06585350086007c16881970b523ca436442d1819614d4168877d0d7a19fc2f08bec85a3032c29a8043003e489479481e3911a5de2065c0cb06e9065e3be867f0bc23de2065c0550196007c0cb85e10cd63de20cbc0cb0c4e1df429a801f087662947a6867f0a624f0c17781870c51032e02a80cb0a6a010c9a492e281970dd429a843b003e032c0cb832902d205b4811850f068639e403284030c9e25ac4b7820703ae4be20cbc535019610ec0cb850f080613fc8f281e129920ce474295cd05d6628c74b91d117a1065e29a850d019610ec1ad8043244a131c17f860f2ea60ce474280a914120bac23d841531460b8c74b8d8b25e21654b0685431111032e29a804303c6065cb5e80cb08763374c3a419783c614d474284550a1e4d44741819683c71a6c19485350442010c00f80d103c60b4473f98d11ca63c6a168ce810d7d078e286843b068639e494084bf03c6112c16846bf9f26634234dc4f30a6a010c912869b0a6a0884286843b068639e425f921b1fd20b4234dc33905d63a5c9b84629925213fc23d46238dbe31522e1c0430c6914d621a8433008614d40688f910b8618d4261c04301763dcc1ad801f06ea017c35198af0e622234362912b261e0d1437084c30c45170e29a866d0ce6010c068841d086a10cc2e146239d2e3d3c2448a668b87007c1ba86290b8618843138f792a82464c74285d08b8718a41ba82ff06b63ca491286230b524edc19586371fca131c2fe8ce7072a0d1474b85c28c530dd4194816d0f3a40aa311c37505fe0d6c74283391d2e2dbc1758dd12fda170eb068ffd1b164bc42a189f88a6b14d42dcc04301763dcc00f805f111a221a29ac535092a19b431386210efa007c8f887070e19) (ReplayFast.packedGroup 6 0x1cc1b7963093fb0da41ea49f3842a1b5c1b694f893df4b6440687a5106e3fd408349e9954a2d644f48b5484c71ddc96a826293d3285c5a748518bfe21424efd32713af015408f49c180aa048a2fac4e329190e0ea89850d070505de02b86348047015c16140118022008c0bb42838bea0a0a4c3c36d18cd25ee36288bc92eb45d402a497381124c8a136c26d00a925861a0876480c30b5403049098026032a47dc4290195234676a8e5504d23bfa0e5c20d0162072a454c61f1211222660092af1845219ead6811b01de32ea29cd56d17851236246853921bd213e2eb8668903359fc2874539803e14e4246821f01d2030c08780bd11b64864512896f0e7a164465d8e852b123a5cac895e48b2309349ad45399152123639e833905fe03a407f8e8505d614e474b924d1f5a3a3cbcc901c85bb0b74186cbf118122f4cb1f8c1c85bb5f7c5f58bcd17ee213c5fe425180260944090c8fb15ee085466340e981d2048486240e98242047c09081df06e60c341ef82dd01d2433c3f481212b0e09d438d833d08520f7c3f480130c6a48d424b952125b6206424640e982420c341b980e902ea077e10f958703bd03a600f812101d209d421485af0b21172e30482948b230dcc1258345061a0f7c16e81210026125c39e877f098a219c2c842dd80263e5409082c2837f3c0c233909882430c340098045003e0dcc2e5826f037e2dd4b43812112e648145558635017a390c2508c908243172c0df968716ea09bc1868373003e011416e92051556087c05e958d1cf63e0c94a9055027236242f5812106b10b762e581bf04de0c341b98257008a031cb3c81392ac60aec9ca8175098e0a6cb438b7506b21d849c880b505b9172e1b9801f061a011400981bf0b96222490285df0c6a087c05e87172d0e09d40918aab067a247c721813919d62764145488986e6172c0df801f061a011400980c71242015c13a81752ac6139c49485cf25061dfc7cc45cb837e0dcc18680450b9648142ef821f017a5a1cac68123155639ec44489050e7a5624a7f90808b9706fc1b9830d008a031c0ba87632ac624a45ba82750576173c867850d0b964ddc46841bf86e6007c1868045021e045ca2d81bf040e02f446d494582ce0194494c4ed087512e690e8cfe85bb0f7c07f842f084614d46c4894503620b72186c4b9002617ac4b089732a4624a4217830c92e7004c9974961897210cc2178fb3216642041558d90928b109cc81493f8856047a494c433097123de31985ff2b0912e647b811f11ee12e45ba810a897312e4494837311ee09d45ba833d2472235c5468944897324a447b827504562dd419e8249049623fc70d84b913161cf2494c275067a0dcc47b8013127e235c31a80131252015a49fc37311ee235c49f84c5128b095c82d8e8f1e9242247d38fac927f007c15d8275219e2dd42e59377049202d447f8e1b1f3a10ec494c42701fe106443549218b56015a484c61b1a6909668588fb31d26096484d48f7add6235c21482571fde03fcbf688f691f7085c10e8af091ef107418447bf80263e52050c33f01411e36b0b818b014302841034669a7fa3192314c01328550c2618486292b72145412c908a84bf2e946ac407780ee2e8c12f4605892e18121d5cb57075663dcb8743ab8f1a0eac5bd839f170d0eae1d583b719e1126e2a2849a874b1efc1d28669151923c628191028e4b1c8c39290c691cf42fc39090c0919f2834a4e452d988614b462248cb9d565fa42ca48a9818e437a444d641314e32ea43cc89f22361c6a37ed6f918521ddc612455f97ce1bf2241cf25168d114e028855e8407499495640a38906028c229820290ef61e48e6486ba2ca3b148a98259200901961158065004d216e88991251d5e3f82386d6f70e191fee00f8f0a8f3b028c22845b98b723f3a290cecd1fa9114e29084528f1b316c5a883a1189d1e2e638977118b90286050838d2396520239ad2f70a151c36b5193e48d573a3c80e804f20f63a3cc4090848d370a74155904e898b1fec34d444f9f5a41ec4ba8514884f113c26242dd884e0b7402890d905ba538490e914d201d1a6e3868b4a8cd331341d38b4e8ba3331c62283b716e116468bf8f1e8b07167c3c643a5874a2a322afc5a12de514e673b8fbb0b223ee2262cb770a8a33a225acc092fee308a24dc4b518f10d8e3348362884f436c7fb831122b1103631a8f73221d0e6e47f95ac8567187c1594391a93e3f1c4738fde86c72dc429c8cde84bf14e46ab423391fe046a0f2c7b5108a4c44b19946c82ab22a42af413b915217441098a9281fb308c30b8c26800f420c86090bf20c2001c81f4029819603f42f6867b01fa17b401484352dd500a621a80fd0bda00a4286849b098e04ec12b814701960d6cba086c7113e103434d413b886a17b4014849b019609d495e82c281fb126c1ba40298052126c065867b0bda0dd2014c49b086610d42868029092a032cbf281e501fa055409d877d0e6904ee90b8f9106b613cc71c84c50b06393c8b7813b2b12097a07ec1e5019610cca37849501fa1df47a988aa81fb0794065843328de126c2868029092a03f4c4a954525bd03f61ad80fd046640dc455423383620e6c7e640fd83c207dc0d880fc83cb032c21997e509360dd421a850d005212540f280d109e64c3c24f868104ea0cf446b958927a9)))) (q (q (ReplayFast.packedGroup 6 0x1fa6b6c801323b2104cc7b83ab162a12d2258c0d30112561c20680130176034c044850d112238e421484f307be556c91a89290fd2433c83f44878bfe121c24b879d2a6658542c584b127d924a60749876904b103404482dc8e1b459476290051bbe44ea25ccfed22824bb48a344b5802612bcbb88413096912be0098bb91585121e044830d81a6047a16ec0e904f506ee873911f0dd24482069c01303760c347b984972992045c08780d3081a5a44250808901d20dd417f841b07ee3a5cafb82dd06720cfc1768b21090e030c20e870c890f045c24b84c7011203fca0e92551f620fc4a9284ad1fde105418442dd86ea0d6c2ef816d25b63e7c16e441b868649fc7cd430d83761efc06941bb81a61034044801301d206ec02b862d2d22007c20c84ed06ea3a14aaa9105090e262a0ddc08901a65a1c5ba840d00263dcc55581bb2442022407480ff06ea0bfc12c41bb8112004c05d80d301d2007c20684c711ee16ac412837481a75a442068089002606ec20d8b752d0e09ec23e850d1ee62aac25792953036087c069804506760c32257c40d011203fca64841525b63f4c494886b02163e7a20dc40d022e043c263808901fe09ec23e8429260e3fbc0f382ff0611079e8bc8f4a83771034b4880a90c1e022400980ff0c4a2c8c15b80bf25de09ec23e841b092e5b6437e835303ce06eca2d830d9e0e3d2a0ddc4a106660cec09b830d2d8606ea186d525095a12bc58e41e78536007c263923525b63e7c76c830d1ed24aac19d885f21fa20a4026847307d2079c25c441b881a11f4044827b2d220adc97780c5017e18b4312801f16ea5a1c91a841b131625145f3835325b63f4c7b44945803e0cec4a28ee488375a448ff94af016a3f4cb278f68881b10cc2068727017e031420d801f0c4a2f941bd8f1697cb0224b438be48837128400f80890026015c20d842b2d0e03a4506898b0b8a0dd4b7b91ba97cf03c489a4be58b4a004c8fc8ee4881b10cc307840d0eae1d5400980bb23fa1694a918be5003e23dc393808901d214342178b752d0e14a491a8aab2d0e007c0098355243e13cc09b8f832db20eac840440d8b4a004cbdf858708192f96009927091ef004c47b4be181d202241384bd981122f5e07483748f2b289c3ca4bd18bfe1d6a5e4c1b524692f0e29e8f5e977330045ff8bf7042e63da5d9c33f16412e869dd9240973f02a416147038e061ce431b47038bfa1c0a5cbc47d0b8a04025c2c62d003e3b925bdc4db1b890586132831b02c12d6607f829b11fe0134b794b1d89c648ea11cc5a1005e0c74132823894235464a72951d292e5354a634a0780825ea249bc5971422545227bc4f719d52006484805684bb4d04719825c8fc7004c21780ca878b1f8c40083c480b324dc02c842d140e41a249bcb2300b241da160c0c7023d0906382934e80b30164591801f04821cf4360939127062c9c160824b11ca1cec3b389370152031c0aa856910c6465c121972526f62bae7bb906306c20d7c575493796461cf427781e085835744b08424180b24e0c28786e121ba47345918241274e5a8449b424196461cf402c93830a1e4f5c1a68983164e10b412082c1083a100c795853d3205260e58e898325fe4c4a4c1c2af06da33024a8c50f00fe51e43708e7913061d9202ccb2316b20784064801f01824e444978b23051225445ac81e1018203240548b23131a49849c8828916f623e48ec841312ee574448c853d1bea016412685210cad2dee5ac8b23131a0a24216847d20b241a49e08f4696b32c8c9c88ccb169525b600f896c9647010c0448043018e077a216cb230086031c493984b085a561a591c73d058616b42758b22919f5954934443f981a2f8421f8bdc8513233c144873c969f44fc3ee42c1a7ae0b02248c4331d910a265a7801f119e0324060939105121244b1e4b57acde56f25a8c1071b6204ea248c289003e169c24885e50d2a16344678257037a22b4aa9912929e60cac2638479024e10cc7d990b321023d44190859d06ed0a262d3801f0922179446795cb2722030406480c7015209bc15d827d16a21a542c6924b115a0a24aa98b550352077449781fd08661f748378b272e4a3be47bb935315e52d56124802696a31244467826f272203040648498969f0b0c467c043018e1c9e04490c489232d2c06380430e7a12442778b4b09221c9c064873d0182169c92f9391119e0cbc4b34581a20e3caa248c727085e2d2c064873d0b4e030421998612cd217bc21c842331ba16040ee81fd09223042466c75711992d2e1618043166f02240ef4b2381920fca393c01f0efa18ac4ae873a8b0308040d48580858307841608dc305310a7614e83d68d373dfc3938f7d08ba3dea14ed0010d36415c14e82ab08ae4142584c93106e915de478820688f715dc23d8d46826704cc90c4ac5803e50648c14abf8ec25a4489595ca956300d40178e5488fb095c8794445825a00b42da878310723d0c3e4951d09521114aa6847c954b1c6c47489e89543318405c8b8a953f0ecc1d889e8951b236c90c4a8b8efa169c39886210cd63dbcadb4a83802600a2540c0430585299e33897be949f10fc9724a198c42189c96e49ff8c2e457a3d9c1f12805069e0c089ff0eda085c2b48861108a51b444b8da70dae55ecaa782251b7650ec0d3806f0b26539409687b293ff) (q (ReplayFast.packedGroup 6 0x1d7c42990eb07310aa622f829f0552171c1f04ba1ab7e334c4f44b85879a3f221c9c285072608045d04b79a16216d484d42a5a0ee0a9481a4b35821e3ecc08790b3021e0aac8404005864e0012540c2d715012bbe2e2968a959713fca71420f8ef2083a183c307290d2876374826b2a310c7e0c9831e941b004c5654a039dde01cc7fe49fd88ce41ea4ebca830939268e3a695508d5739fc35545838b0622722f7c5ef00ae3dca0f6c1ed10be44f49e4499b979e5dda4c7c27d2a6109fe5778ae504fe2b4a4bac771131d00e68538459212a10a4858400580723984a4980050fa504ce0999656826b0334b8180d0826704d409994ea8c5318a4009942c8fd31fa494e4971803e2f22278c04909e112e610a89fc85670f0c1594019803212e24a8c22b21ad172e2e5932c927f04548a2413b82aa04ea499c05d1d1124864d180838026020a2aec01f0efa157248bc99b2fbd241e10d8de8912347cc714485b803e49723c9c2571fb11e360228d5a80230044648475b8a361a5a302c21f12e113e608789168973002c50144af803e2de21c7c69d071d109e1168ee6883716a4aa0431f863e13e2029c05307f91036499958685af004c16b43ab8026031c16bc2c301060ae214cd3f50dfe3c8c42f860f04fa44f4c8782bc84cf0dcc07042099ca627a40588a5a83cf17ac78741c79a6a151c5c640838112099c041860501d22962041c1c701de0a6408d820904ce1814300860f03ce0b5c04184330852125c02b98151b0a37c4ac9847d23b2104c37498f71815020e206860104ce1d6c041829903ce071c16b80ef0236082444886050866125cc0a95870c1e106c91c83ab0f25106e3078487067a05d423e8f07095e2cd45db83b70f25103630082670eb6020c14c81e7038e0b5c077811b0412561c448860f092e60543c995fb0755079e0e3808300420a641338605086610a474b840d00ae079a206c9891dd90a661338083038e03bc30282b7022e0a6401080d30f1a143a14cc2b7022a180453382dd01de628c08b82b701a6143c20d8dd884cf071c44886050c02099c4ef809912ea0a6407497bf04f50a660e382672a4618144ef808301a6071c44882673146026480b897516ea1694b5f95fb21964e0c1ba91e508fa4162133c2b7011247ea041c1c711221814300822d0c6a0adc142828704ce5f3c4eb91fb00fa020c02b902d03ee32c419d4267912218d430097cf00ae5b643029179038e0a1415b80ef0c1e099c2138299081a4934219847c881b3bcc232907a8533071c1438605045a0cec19981370d9e510a133d08320e63edcb858b812ee65b5431d826705c2090c92641c7838e18d414c81c70c02504425c97cf081a1814c74938313ae508c6c24299838e12e43008299002a504402a95ad112210344eb88b508fa4934483801d01fe0d449e182fd05fe47b420e8f1d10b5241e41282548973103452c941113bd10360e38601124218ba0e3d411038e022408f8f95038e5044044811f0c0a18b42068a591fb2079a206c60506660bac302833b2fb20bfca088089023e561c38b88910c0252dc14c92db001a5af4bd484c7081a296423e845f1f3e145425c41c7937a504448395228387071c0e18f1103823daa448c21f16462244a08923326d9224607788911646087c3028601284a5a44c518fa105c12246448863501de087c11682b72dd20a1c02a86cf143a50d2448c60126fe50444484605811224fc4a885a9045a2e1439887332a460adc08f8a2b131628347b7860504e12e169448950927f25445f382b7127e015a4a8c5a92a462fa415b95ad0c0208b4b89895121ae2e125f8c0ef1d0d25465f4827b056e561c300811f2e261cc424b83530a521cccad685a9085236149c1895101092fa615b8f95023d2f9e2d4952297cb1f8c9384bb9808602249504bb3803e18b431280432cce409c06380c51e2e3dbc0698ea8963b1b1406940b5925602d232dc5fb0cb50f7e1ef8e7a954b086c9aa8b5092ff47fc4bf48f1807e4c32381c0d11de5065e3be8627002617b40cb80cb14b219fc32586210c561c0a0cbc4eb08521df42f6819691cf0784552449b893627a2381c01f2bba1c0a392d1cd138a51e22d7c1e113d110fe34988f08053011401484ed019e026cbbc402989de13b4271801f008a10d498688e7002a02649fd8433083a03440eb816d00522c8458e805f0cda08fc24a945506925d049e78301087d00a60eb8095003e032c0148bb30b5e1c9424e4b1da50a0a7448548e7808a033a392d3590925156e2ad872511cd29ee8868a7a9383061c1a840078e7a5734003494588c642a2329d5a52759001e23d8d45000d090632982409253400c5a348b199d6032a156cfb71dfa0ab485f4359ac7a0d6406295ac904b15ec2b88043002618ba3f4c0ef13810eb662c83ad199a312c1cf8cbc875b1c5ca7f83ad077232ba3eec047261914de2978537184d12c62588e6d1fae3f44c418f96896361a4a708ea3116240a2243c08901a61f7424384b1023d1f763ee832901a65d4c00982eb154a1804a919231258616ac28692db2cc51f7641280d30fba103404485e3067613b47898ffc8fbb034cba996910942183c49488252d861fa424b80f10fba48c4722492981a6022408f97532db2183c0098497085224a46cb83ab1e12439423290e8925310a424b95331b09) (ReplayFast.packedGroup 6 0x361c7118e1f0e3e117470a84370f9a21542a881bd11fa03446cd829b080110de3c18de300760fec20e8e12807700ec4d88d708077378c6fb803b09aa1f5a01dc88b11e2007c0128df7127e392c6bb803b1b3e36d422c8e35013623f40ea81d70e7a383c4818721064605940b18cda8077378c6fb803b084238ac3ac84371c9126c621a8de2927f378c0128463086a35ea478c93f11e201e40448d6691e323c46f1493f9bae37dc49f89b109aa37aa4d8c0311bc637dc231841d1c560fec8e9889c927f00946f9491b927e246c6f184631219246e6f18025123524fe1fd91d316f5246e20e8e2c921b107471548f1822a35b2445c079004a363c2318d8c8b3f35dc2318d7a8803222c6d6407980f2378a15bc5590aae100203cc0790852375a03cc079083a37dc01b802508ce38b43ac84d51c9501e6012843308ce3932012c0791b0637dc15b890d11e201e46f1859f0ab2154c48d8465004a020c24b829f18d500962ff8435083a299c2ab80cb1c9238ac6bb80251c0d0e062ac855300260e0424a80b31535246e48688f108b7116c6ee490d9bee10a42178431083238fc6b98e272952208c3ea97d91b3a607c6d948f19c3237dc2ac85570aa610cc20e84351c42384c6b88593004a380c47d80e9092e30241348dac90b319b4b32481d93be010a3f4c4351ae11d6e33686730eb51f5e21a8d76856f0adc0214759913a1cee8e994a889b71f5442c42b780f207d604182b880f337dc15b80791bc637246d28dd303ea04546b6802f11061f3440e98271bba1754a6441f5808601e66f181f52992125c03c41f580f21cec31a87511bae01e40fa8df70e7618d42ac85550aa6125c0698d3d1a72573c26d96bf1b2907d639d863500f21d4471881f51c311d460698cea83eb115c71e40798e7618d406881f52b9e01e498688f123fa37ac6eb80cb008a35b46f797bb1e0e1d4239dc0130086378c00982b701a2374c24a873a8ea3377c6d2473b8ab215542a994c918d634f4ae79531073d0ade6fb87511bc6020c15b80991eba24fc33889211bae35b46d28def008a365426d873a8ea3020c02f473b864e377a1c0c5590aa6004c24a804318d507d63a8855503d607d43a3855318f22a741c08d5687f715642ab83fa871f1d741c783548bab125c02144bda87e5dc44544445969a311c30f8cec82030d6c12b8055043e286c5cb810108661fa21d5c055043e0eaa215cda90979103610c97ee864b185c33141d9992e076465142dd93624bca0ecd7df194a2ba41b68c96801b003422281d9158e304c50b8c1483b3111400682dd03b2004c4bb889111a60c921d5c11f002618d459a812285bb004c2228b1b06d20b6ebef8d4883b3087410a8b18801b111462e800d03b2090c16e808901de0fdc3af82750b4e53cc16d842b023e2dd41cb935a85b709d42d380ef05b6020c1fb83ab26b61f5c3af8759081a4de47b286ca881b1cec3658b5305fe113a1d5c90d110d0b7604482dd04f610bc7d5825720d2145460594e085bb0d6c12185d483b33174044824301d21752010d67b076e2df2006cc5d039a00340ec824501de0eac5ce82d7004202fc062840d1d522f2413782dc881b1b0c35e891a83b3091407781d9173a090c1fb82db010659542ea902301122f3ca7941d981de087c37780c7081a0762006cc5d0486073462e83f7001a1d8464c8089219e0d6407485eb29e5326664c898320cd175607785d49933278462ecca315d2111450b8ca498170ec48334b898ed6515a08dd5090082011408d4445888a325c64c8b8902ea38246058c5d1306004c68c8cc1160a32bc1228cf31a2e0e9cb364caf93060dd47a34c999816644462e4c0b802634645828d17042e186c60593171e09302e0098d190c362c1410b8d1503023e8c782874d092e302a222c4451a35302eac5941293c71864bb94445888a325a4f0c0ef04860dcc2eac3f718160b6a222cc991a2a11144bb8bf91a2e2c140098d190bae085caa744458112004c68c89e313c22c1407f82571a2e1114112c21703021b5c3b895ed279a4d7c430885d00a2225c4188224888b0d6c1218270844b060436b8217279a369c3b894372a9e08949af86870baa00b422295c299334c5c657837317f2004c68c8d0b19322c12657c0131a324c5c6858b05069a2fe464ccd17042e098a3c4d51d00a21e22627d6d924cd091e1238c4e992352d401790d098ff09d4298827a932711f462c823f0026282463f8f29244a09543279455019e011423e906718e246fc9998993067531fe3be86270c42419c63893330132628ca0897970e1247da638c47d1ff9316662c808320ce4ccc7fe4c59a0ce3ff499995230b52017a1cfd5fd19fa0e7c68941cf8a8e08449fa915d039d313e7c38e86988739e4bd6983093df086432080df13de224a620ce9903263d5a61ed0fb22d241f4374916498734a5c02a4c1184de2f925e7c5eb219d00360068bce981b0db4b864c0b811249f2603c04326492fa635e86c30b190916077801f048904f6077801f2602090c09e828707ee1b3c93e4be780860aea5e7c01d1f792f2600f9297021a044c9d086ce91d31df49c64821a63a4d2a2d7c89f11d216ba3e2c7331d323a543e284291d251f162318e9087ff1f1441083fe80f3010c03c485387c23a5a2e3c0430cf50f8612b8054848b0a1416f82db048a))) (q (ReplayFast.packedGroup 6 0x23d40f080550126017439e8717037a0dd47d590791e8e419c41e933320e2628ca0884df14520b848fc8992821701741ba9072812701741ba805880bb024c02c810b0126017400f811b02da089c3be88cf24ee143c3108627290a4bdcb489183103219fa113c06500be024c02a810b00ba4f3c44f81278bc63ff208dc0930675042e049805502161df42178333047e1714821866b144e2fb2085c05d012a10bc530409580ca017a049c73d16462f9439e8b2300ca23ec02a835b00ba3ad47d98e93216209a47fe405d803e024c08d810b067602549b784a100ba259a08dc09303fa080402281dc8127042c04980450675024e00f8093021625bc08d818b31ba05b4287411b840e075c19d410b82162c8c39e410b80ca042c39e84f70195042e03295550e7a23ec032801f00be1df47a6895d0e71024e032873d16462822032c21f01262cdc08a80c3021e0194c6a801f1f06046c08581af024e0cec00986c30d8a404cc4982b7044e25dc3c99058844f0924498841f04f1049e032811b021606bc59b821f31aa024c08780c3022a049c07486c30d8a0fcc8098227056f122459897e8844f095c17f80ff08664c1c0d4c5bd0611049e032821f31aa046c08581af13762cdc00f8f830126043c0638591024e1b1419590131aba143a093cb370126043c08d8065003e087cc6a8f8331ba04547cd8ee282372cdc00f8093017a030c0ea8a8c80cb019409384ef00ca049c35d811b01262cdc08780bd0186087c4dd9481044e0dd4c6e82070352007c9c88f83049258f2113c9bb31ba01940938093166e043c10f86bb2902046c9c88354824f1cf408dc065166e034c0498b3700ca1b0400f821f274a3e0c00980c7021e0454983893116124e0c3c98c5880cb024c59b810f018e02a410f8013023661440328ceb0176520437a812680cb019439e41278026235cbf68c3f001a335c66087e51965019600f821f30a2024c59b810f017a030c08a88db040e06a44b7939108f258f424c80651611024e4ef8093024e05163a8873c824f024c061812e81270adc05e908f0126428ca90805a812702f415b83910186007c48f820107f60434200903d044e3a4c84782050bf2024c093814320be3ecc7a883792101049e7a8803107b2049c856814509a23ecc2848161102641bc3c0833d009e4082200c13929a50fee1c880ef0402030c063801f123e5264a07813702150e4610f808902450ade10f897283e7394c05889e883d7169c57d858c82ef13845654079802605da001cde3000610746ed403b82720114b83801f03aa075c7c1891f0312081a012c04502724cec47580ce8007000c6f380791bae378c2198def03d60094270869313621b3417f94a910461f5401281f3007635ac19792431add07ce17f94a90f06204c41187d5114a52d40f98d9309ae36d20f9c2ff2952208c3ea94b5004a13846f182b7027236d423184571b7236bca64875b080100ee6b4803b09ae35da0f5c1eb004a169c2d48e4d08c639220f5c0250b5215cc27086931bc60adca548783102607cc6dc8509072238dc04d92011e5607ac28e848509ae15dc6d0811703ae4cea1c8c4571c9507ce23181eba9521e0c439881310461f543cd85b5004a16a46f1874f03d607cc3a38db5007a142421a859f296a176c134965b298d04be27598928007000c03cc025085213ac1c84003800604bc03c8d9a825f04bcc0c883b103e000c1fd412f8006131c03c812f099a387a1fdc3fb1c3101e60018e19093e0fd421b80791076207c1fdc3fb0fd110de01285550aae154c6fd95532a2651946a94391804a0adc71e85ad19d64a9c720845d1c6104be15b80252aca366a001c00309921344263812f072201e2097cd95056e009402287df1bf9000e00188130f0604ba001c5550aae0e4425384a5000615b41f643919076207c097d4a907220fec09784331ae50e4621a84391c7d0e060218850856f116c6f18d83056e004c24a85590aa62e4c0588a9a856f0adc14d8025086e21441c842b79bc612ac24b845b07020adc6c185590aa634ec5c98b13305a11940a98d9e8957116c6c18553181e010c1c8445b83c20e061c08436889b125c24a85c2886f0adc22d8d828803175442843819bc6360c1c08391856e360c23384651c950ade20083911b060adc0f08d9b0ab2154c22684371725113624b8553086e295405989e90baa388c2348e1e886f0704705440188520e4615b8e19004a52246b984eb0b5a367421784191b6638fc71385972952014441188a10faa3814a5a94f307210ade15b8dd68703009427785a90bfe0e0431985d50086113422890192d790ade8cf8024825f52a41fd8d7880f31a3409784aa80771cecaba40259bc610a46f18079004a37dc478803b080210dc6c38e231c3e13642658d9b1c3a36b415b87cd30410ade3c182b708ba385215bc139008a4c3447e841d11d6384c15b8dbc886f100401d8de3004a37dc26a8e4b1b6a10dc3e6878307f6243221bd1dd1c1d100647880250802222c21b87590fae118c26d84571c6d136e02280251bee15542a9930d11fa0a6c0de8e110e460c8c2a884db25151f5e200888b11e210dc3ac8045004a37dc72584591c6a4c3414d8e0f06460bd221bc401007637dc48d84368eb300946da84631b7110de0128d9f08c63682200c8f100f200946fb85550aa6) (q (ReplayFast.packedGroup 6 0x43c65682ba81430b5c007c20100ca028491a800f0656473c07880eb0402488a007c69506560804050923505fa003c008820524a9028607582050142019434a82d1002226f465d8745048e043c24d9902848f0cac17b822f06ea1b3c123811e8143019434a82d1053656244de80a1166a22aa050c32b01410b4619e8bf080cb0cac34a8064852f08bc49580f10f29091e45584970b15042e73384b0810b2adc55683611551019627586cc80b303742064011802202141ba805500ba016403293832716042a07acfb7062a41ca02ec08500220dd402e80f503c213bc2d4850f281a473207ac01100aa01740428059003e091c07a93831b96264a123c01106ea021602e80850d8a1cc436186bd00b2143c370855d225503d6398873315163222042c01100ba1b14042801100b2015412383312722572c07a805d0d86019414b938b2b1204a420982d105d61df43e2879303262b0c4dc8ac0852f01542f1810b82163a32123c8f52722572c00880f500ba1b1402c80650656091c90382d105be143c6ae8f9119a1091e02e832b0022503c1ad95cb00aa0164032877d0f8a23d408595892462412c7da41299e6e3d5c1558f488217280c41540f580ba1b1400881e1010b62bc052401180ba021407a82470022075c02284ef2a110046123812900b200444858e2f21fd0046123812900ba004402c835b052e1a5435d983f02150a5e2d48297032e1b3214bc5a90e6643fc0498b6f0c65091e042805d002201943628ceb048e637406587330b521b1400f92dd0af617ec392850e848f021402e86c501ea075c0ea9357040d03d6042805900ca081436388f4810b007c02e80110b5207848c180f5048e4e9caa98297065e05a404283510bfe092474f42978d1e16a427786cc81eb0174008918300ca0a5c34986bb0a1e142c07a841901950a5e02e80110e621ccc3b28ce703c2091c9d39553230616a400f858d0b925182123c05d0022460c0f085a900ca007c123412980ba00442d48065003e04a40f091830e36091e30082470d2a0cb409b8fe50836464c27885c901960d5a123c0110c0201742d487310e66016400f940f0f1e0a5c1238765122a248c35e8dc2848f18042d487610d1e091c7f2412980ba04a4008806500b20b84022930d0b52007c36380cf05f21cc439995350eca065c4a98dc285f3081400f87612326188417c412985c2017400885a900b2019447a81292cca214417cd04b035504a617093a70022016403281971f2233ac00886210bda065c02e98dd0b52007c50c91930d9a11e4b848693307e024c09488ca85c3017400885a90e621ccca0898a3281e1a543118fe485a34de4974401185a200447da80590022296421a843304ea433c19e940f06150b4644f80108007000c5c242b7800621f2150c0030f750a5600187a8834b000c436408780061f2a008c08700ba0044362806502760164351890b034a224440691f526d619a441589f318ed0696485813b0d463184632959d2d05021eae588e88023021c00882a12b96016416881a5012643fa0d2c8f503c201749eb8059067a53cc17085ad1c9e4e9c9cb82b718a21e2a085c093034a14b461f40878022021cac4809903c1021eac482a1010e016402e93d7052d021eae5805900ba4e9cc28889f01324f5c085829480230b4402e82a100220d141a180870b5a0be4a47804513c90be640c8094810f017415082d100220d0c1a286cd0d26021c40c84190129021e366869305f1004616882a1002209d40438c8d2045004602e801f0b4e1b34a7993d70d1e4b2c008804523050b4676b8a5901290a8602e82a105a20dcc052805906e64e44b6195cb277e526486e805d0d86007cc6e8355129a0bb4382860d130209ec1c8c43301290de67ab84d7217d0c2ea4c958885a30a8402e86c322e50ab68378f5116f23a4c84d94951c8e52ea150d39100ba07848c1832f044f0cb41aa41e384f60d1413a41a585a2024e1f3830b03c63cda02cc05d1646016404982c3057603247e1983f240e0694361832b26ee109c9ca41a58d02007c1ba8715296e4ddc0d28842812b42cc295908e8127024c02c805d012a0cbcc578b23067a0b0c121940f256e0aec9eb92cc812b2c8c15d8b4b01820324ae7805900ba007c04980950d7a1b0c362832b281e0dcc46d8345084e14c4966857b04aa005c80992b0812b0164049826d16460aec5a580c101920a2402e801f06ea0cf48678249281e25bc01392cd1c3613849eb40938512016402e8093086a09d43958374812710b459193dc80bb1cf404a809300ba17b4b48877d2c364d0a0b2d29911b1042e0fe989c8127042c04981e082171cf4032805f021601740cb80651161042e3be805d003e233c2f4873681271cf403280cb0b560124216805d00ca1c5caac84e7098e065c0b68165202a02ec5e89523082e4e9caad90b51f66428c82f90af215a110441f950080bb089c085805d01260d74049810b21ea31c2085c22700ba024c0858065055a081436382a0861307540d68878855b042c049805d00ca0ab402281d700525422156c22700ba0a869c19328844f01741ba411b855a3744150410b8216024c02e806506ba0784054825d187629bc5db8c4515a647cc039880d0f4a0412085c05d2706078402e873d04ba042c08d8ceb2f762bd45ef8cc127fe335208dc4a12d22) (ReplayFast.packedGroup 6 0xcdc45f811b10c90e6e00f8b211e5e009c15d806701ee4b320b1c1d503ae1b1cae08163040e455415d87bd259906ae12d83910852011c097842f083213b447a8011003e0d6c7cd837510a6019c19c82eb05da009c45f8865013206aa1c8c25b072213b4c6e439184b610a421783430022214c19b90ae871b3e2487d91631d8a45944f89168871703fc435434993b24e047e94337b17a309c2a48c1285ab10a420c84df07de597c9318534834b21240d242cb8c6612742ff91ac80430084511429383060e6a148c0110c690a1e00885c284b7011c06880cd00865c0a125d249067100fe01f82c2827f04fc31a41978e661d920bdd49910cd00de01b8031007a39420b4c2c32e06032449740a782d200541ad8a58814b51e41258724802b00541c68168802b0d6c12d8169002a004405280a7032e5804143860f0596575c1e6829315ae319c62682910ed21bec3f6817b05aa31bc32392c5034a08f436b8c5e85ab096c0099627066e125416a417b914e319c3b49477144205ea149c36d05250cde10c821315ad0b5600a82cb050e183c12d8011014e0b546338c4d0df605ec79386e921610b5600880a7050e0b2c307825b06da2b5457186530df61b249b442cb84b600440538c8518ca315c4ee817a850f096c00880a7050e0a4e3298ad72ee205ea143c01106b6029c0b48015014a065cb00825b0cf65cbc13c823d050e0db461882910fda4b1424a8c5a852347d4ade817a850f004cb138ae1190a319461a8c5704261dbc8c58805241e4b1424a8c6c84b7029400a816900220d6c053825b032d09ce86386e92185096eb00801304e60cec199961b069219ec9b686c70e35065e1ad83ad211242143749179055d029e0538169002a0d6cb0d40a7835a05a41ad8015002252f433d936104e6092c7948f31282226f47f285ab30e902960cb80a702da0d6c05240a782d200541ad8273049209ec0cb801f00220cc449682ed014e2604b0e8cb50b52096c2759778814f065c1ad801502d209cc496824b04f6007c053888d2e5d029e00a835b02d2065c19882eb04f65804053936d2e5d029e0cb835b06620bb400a816904f6029c5f7419786b605a400a801104e609ec7e5823d15d6065c009972501ba01a4485813b02121e7c90782cb04fa56220cbc6cb032e50020b4c05506b600540b4823f050e0d5c21494bc850f0d6c9c18169002251e400a8853002623e410291b50cae0374287816d277202a4148416986b6004c47c8015002205a423e865701ba0a4c14385e285270d6c9c1801505265f94b3b801311f205a423e865701ba0b0cb8182bb01525bb433c8767154a104a149c01300860d6c00988f902d2005423e865701ba004414985e2850f004c14988f882d30d6c008938302d2178c327801311f2005423e828705be035c149c0b3052323e420986a10eda2a92143c35b27060a1c8e683311b820cca143c28705aa0d6c9c18169049e0bac177923131462da4443428784fa00541ad847d00224e0c0b485e30c9e004c47c86792fca227c3b396770276104c05480610ad22a943508917066221740f78beb05ca1fe437d838a82d30934127801f02d20a1c9b7892d0662256c17688bf058505a6327801f05be0aec102964f12b500562f6835b270600540b48055085e08fc2e2801f125a256c1c840158bda4e0c2f180150ebe193c324866b2cee0a4cac440158bda0d6c2f1938300aa10bc11f85c5066e095400a839d05d60a44ac485a50cde27121cec5ed06b64e0c0b48330866f17b402a835b085e08fc2e283370eae1b6c219918d0cfa265421783370eae10cc33e80fb1cde5de219bc5ed02d2004c19b82df01ae0e747ee43e7b19e2b3c1b68c04873b0044209839d0ef614621cec41311f202a455243378bda10bc9c18337143e1d94b3b867524624f7219bc5ed00aa0d6c9c18169085e08fc2e2801f0eaa18240f58337144e51020b4c35b0bda0154217823f0b8a4e0c2f3839d0bc605a40fd81d72c9e227c7f2871a82d317b41ad938300aa10bc11f816d084605a42e28163115e143c0c59149035e081a1cec01300860e742198e8a874f5704161439d82d2058c2e285ed2b82572412a8aef002a63021ccc249138105ae10f93a5003e3e0c0f0816b095d0e360098c06868307c49d1433fa352425a134c08325dd00162c98269000905868378e931ea2423c0b090ac862b004c07880ef11c10c2e00a904485f3150c60e42e1a42a3622168c03922d90a5e3ba840c80bb004c315805d01a1065e0cb8f28848f5c64379413f80220342091c68105764c32089c4c5282e0eb2088c045026e23acbbd410da15a3d4467091b12f8103ae3b9807306de1ecca0f40a19eda028459c83a717d502861d9839c801f0cac00785a701120192007c32b0d2a1b3400780a109d60252032c33d1a0d003e00781f903f6044419580648143003c0fd81f906561a5411787330e62020c1cc833d2aa6258449280a124320b5c47340a193be044c683400f80260cac34a822f05a2003c399873101060a5c19f8341067a2dbc26187652f86028410383992aa603ac4ef810d1a0d03ae04192190f7e239a050c33d0106004c1178201027e520407595872dca23fc319400f8d2a0cac0079481067e1c24103838d014203ae49a805481430cac007812300cb0cf4b288374801f0194078800f0142))))) (q (q (q (ReplayFast.packedGroup 6 0x1a1c7d9802f0b42015c7a889cf025a134c06687cd0fa61f4441c87b110de12a40af902f0a7642ba066c0571ea23ecc04e90b5008e39841818f3c80af011c7498fb3013a015c85880cd21aa52d2066c0572162027485a90ad008e3a4c3e687d30fc20334aaf908e819b1fbc0d590ad013a033482f89d905cd06ae04e8057216242d47d985a1008e3a4c83780150472423c3e78787143a0b6202bc0471f66027485a90ad085e423c267805713b206ac06a85148357011c856809d216a10bc02b8319068609bc84784cf13b20c4c0228fb305160bd438b829b182206ac1d586c68633423c26783851f650c4e217908f008e3ecc08f80e701960e1202bd0ad013a42d4217908f099e0c642e2838b045e10bc07398750b4a17fc2c686990d3a287c8fe8e2500ae1c5c189438b885e423c7d990b5008e01149c08385a0de56eca6f4319a16a10bc84784cf1f66011c06a8319008a4e04a6f906e8633011c06a842f211e3eccc3a94e1053626247224021804259ea189d0ad216a1a1c0238e93211e00c4267908120de0c642c14303885e0c4a04ec385013a42b41c58f51060610bc84784c9215d0c0e0238e931f6600bcadd906f2162005484785ad281a417c181950311010e2e0238e931f6600bc1c295bb20de051c0c98161085e42c445b87d30f32531c16c4385813a42b40278f51099a42ba04ec047013a0e140278f511e7a10bc0864385813a011cadd409d813a3d448cf8311a11e5444027906f05fe260a04ec6d901390bbe2d6826d828e3ecc77c830f20de53cc82f409da15a04b40238e93005a0274837819302ba1eb43cb826d216253bca6382d9211d09b6023842305de3a4a04ed0ad2a22423c04e81c1885e42c204ed511211e3ecc2d694f320be1a340238e93296a165c3e6962d1072070495390af1b02428a023c04707c23ecc218908f013a1a4428a41459f663d4434890af069258b204ec431008e461202dc015211d011e0448431211e10e402390b5002a013e277832f02ea00443654047887210c4847805504ae3ecc00a804701963ed4a6640478082109484d843916f242c4218908f07b2015412b8fb3002a0e14136938101961e0c8ce902120be42cc1fe8e630d1211640a24015809e0fa4188804120de016c0238011002a025431a8921018e2f9a023c05b009e0fa418880552a56010450384252ef2011c2ff809480b70fa4a2f404f87d2517c027809d07d20c448588fb30716016c21d438b9d26168c1f4906f204208fc46088a5098e0e2c00890af012a1354a6890b487170114b5e91e2809f3a4c02780512042426c02dc27b1cf20fa4188805b28be5de402294c912424a62188c09d20de3d4477c831086930714840431f88ce032c85941c19df60704840410d88720c4c2d3908f215a13440a38fb30db2145412b80d524be1f8c0869080862742d48568439211e0c7c7d9832709a2145406a8313299d0c7e84790ad09a204b4749831f20dd0c467d98147230a0be628a908e85df531c84d42d98832426a16ac5870af218ca0cbc731032d0ab605880b313d109fe17783388453064c13f41f9811223dc24b84032e0905c60ba817083573b44a22807a83073eec188906482e31d0c4858f4682c7185caca86e90b7504f616c8761045609341aa81fb027905166be97da827b060c119412fa36e04f208ac2c30b5d033609b83292a8d01f600e8431023d0076218801c808f40e49008055022a07e403e8978803b0074217827b00ce03343ee829b3056004420c84290ca20074023812f085e4f3c61e83370236137c27685270ebe181c0a240cd8852019c00f801d008e10bc20c816302e2033426f97b30aea06ac8c8930f295906ae9e7842b249208a2066c4190852019c00e842f279e011c0978523055a06ac16a96bd01990b569e78011066e0d2487d916522a6401476291690dd255e2156c42900ce0074023812f085e13b41c6811b00220b520b8c01d2a4d058e00e842f04f610a400e842f1ce6019c20c8047055a13b4bec91730ae61d7428781712a265ea42818162855b019c2148047025e007421782ad071a0b5400895cd02350b5600f804701a252b402193fb0e7a046a156c4190852007421784df0a1e08a627a82ac835733ac39e8337071905162c0982a80cf10a400e8047025e10bc20c80ff20de0964a3d8fb2803b0074023812f028a10a40d58067008e04bc00e80e9085e10645ba81f909be5ea411484551d5508a607f8ba71bfe21aa0fcc5270a4a1d7c04d98311b1106ae0338047025e0074074842f017a06bc21496872c0e14d479e90af09be0cda033c429003a10642178047025e03a403382ff028a0e2c79e811a812f10bc79e4067803a011c0978bd6803b019c2178275012e4d1400e4027835e0b5200ec09709da137c023801d019a10bc0338275003e106447a81ab03f22c2401341ab84ea007c0ee824912dd009e17c8026812f0e44287401d885e019c1c880970356026c00e8275008e04bc1b990cf067a088428795470022030426f890511ae14941d6822921050e461cd809909ea10bc20c850d085233ac1c8439b808e10bc20c8429019e0a6c27a914a872301ec8a542f9867a386a0d5d7411641046e29b82f91841019e21781ab19d645cc2b9825b00220e4400f835b008e04bc20c837502c63e6c19c885305da0bac1cd81fd00ce) (ReplayFast.packedGroup 6 0x193420884ad28a214943ae8755089660d4721840f0e1619dc20c8f80838351ccb6f41ab832230920d2c9e727ea07bc4e5885e832306ac0d28190835706945a381c1038a2f1460181ab29660a14241926d07665ee415741ab835607b46148a6b034a32ac5a341ed838207145e281ed180606945a382232bd60aba111c1c5178a300c0d58c29034a2d1c10881c103da2244402920f00364cd45ea8643044e0b34111823d2bee5ee41a386df27862472113c27d2f71088e166823d1b9907b61ad9383039f5b0cbdc86df0db624720e2c1a5168e15140d586fd185206945a38211038a21a495541c5901e55c460141c197e6300c0d28b47074225a20d5c1ab0efa06945a38955159a300c0e08c1524f238345f982af0b0a1c2449c86c32f720a348f841c198061dec0d5862b0efa06945a38211038225ec3628ba5183e1614955833517e5070660181a5168e0abc9c195ea835706945a38bc50a8a26bc60141a5980606945e28011271e30b20d2cc03002230b40d28bd5035627720d2cc03043a069461480110e8230b20dfc5432dfd06ae6018c2d12aa62dc1da839326e60abc17880f7117e3b7a0d2c011185a300c0538a008327150494d81ed0ac506465a38c03185a309475b8784811f1d8c04783de831b0cec0478ea88193032495b95c103ae54220bbc3c30422151c30c89e30e964ae20b9d89b039d05861db977082bf0ef4975415d8852001203ec42900f9019e033811e829709f49904145a8fe2cbc1b08afc8287185c5c4412b886a0012086c013052103d61fa8de5162d03563d192a8819b3feca3f8af906c22caa04ecab706be2e3a04bc1bf218d0246a8e9094811f0114540405bab5a0d5202bc5e1288100de1468394805700dca878e7100563b6a024c0f52105011e7a490c906360c147e0403381a6595a002c05b0066011c749800520de09ec77c85ed084610bc04780512135001602d803304ae001484791850d225442002c005216a015c270805b1ea242bc2d694f304da417c840812b038a10bc7d98f510066095c8588597083201241bb4005812200cc12b805b1ea23ecc73087cf0f0e1f343c185a1064e42bc26c80471d2600b402b849f1bc2025c84d842f2162027400295e7292e5474a7286850d061b9ca2c86410349025e20c809180b63d447d98327215e1364019825705f1016e8578033008e024413d8275009e0cf485a905f13b21a2404e8419211e135402d4091808e3a4c211909b00a200cc21785ed00ae023c17f899d21a9023e8478fb30b4642bc0198257008e3a4c28a91e1012a5de426a80ff070242d2019c057008e00cc00a8423085e423c04890af09aa42d402794c1133a025c7d995bb09ea0bfc04790208123005421791850065023e84d84bf211d00560198015011e10648c2408f802a00cc024cf510d2242c47d985970446011c79e8e93213601441ed802d00ae127c6f094b504b232443e687d30f9e084c0a5818d0f061e643c3878114220364048808f054100568588057008e3a4c09c8fb31e7a00bc024906f002a423c20c909b021a0c7437495e68093011c066804500923bec08f831f211d033602790b521623ecc2cb80471e7a015c09c8033098e3a4c6f085f5270205cc17f908120be0044a5a86890fa221bc04e84ff019a1ad4390871d0e3252d43e78787141615ac2d885b3056d033626386a9183502760238e9321623ecca5a87cf0f0e1f4c3cc87cd0f06165c01782231e7a015c24f8de121362de412c83db2a325474a7287c914221b8c37386450be617dc15b403380663d4404e805b2162015c09c80471f663cf4066906f01aa043685a84e50b5a36dc2808503044d03562cb8057008e3a4c11c86e90fa21f3c4378787060e287482f8ed3213503360198f51013a016c024805709c604e402790b502e642040088c170e424a1c859405b808e176402d804f21a9027604e80331ea210bc837908f00ae138c0238fb32b760c44a6f90b4813b011c74980331ea210bc847803100ae267c85a8fb30a12206c3ea809d210243544fa88830a2a0bd477d903d01aa0a6ca08808300c102760238e93211e00c485991db210100ce0238e93013a064c83780331f6610bc84786d90a2a03540668fb31f6a0bd204bc5c504561384349983b2416169cc228bed142900ce0238e93013a06440c68057093e37848588fb3012e04343d7909b16f2050c0a294b504b2282c3e68783292e5474a2c80df108e212c8cb82950066041a0a2c05709be051c17789ce8287011c21d410d828e043482f80471f660c3c20c85d8821b015c27f8047028613040bb84df05c5027604b87af1f66051c04e89cf02b60d24857409d808e051c04e85ad0b4e1a442ec409d80ae138404b87af008e3a4c016826d02ba04ac82f94f32b762b1a04bc8170fa2015c0238e931f66025c85a84e1013a16b413694b503810276284908e812f3ecc40b87d1008e3a4c0168e611e7a10bc44e908e80af011c02b8097216a13bc275908f098e42b47d985a3013a3cf40a2409d80ae025c85a84ef09d6011c7d98161021a3d4204bc057008e02747d9815f09da3d4404b8e6082bf027402b80470d46131c0af90d50bb1057e85786a321aa011c7498fb3047241bc84787f108c6095c06a90b3019b24248fc409d8fa221bc8568fb3215e60cc8404057a15a011c749809d216a)) (q (ReplayFast.packedGroup 6 0x5cea08fc0a50026545c08f4137818e249a08fc0a5002622d2052c625026e047c05241378e4e02fc062801f00265a442df892506f6482a052c0890866020c3938b75246a02fc06286250512007c14d8033032e034c3a88eeb02ea3414052837b03cd02968418b652b5e0282019c4330b4a02240098167003602941448625003e047c0cb833b066604dc0d891f90066047477241b197660b5a08fc01f0eae17040f584a0814b004c93880a502ce10cc04481b10eae047c0c5811d01a6143a08fc167086602241aa848705da004408f9657067506c62f280a502ce169400f910e814b059c00d85a500261ccc3628731191202942874167802618d417f84330b4a0224009829b0e4e031405f80c7104a2dd431794a50bfa14a4217923d04e2059ca6884c7029f06c40a7416786760ccc7548167045d068e0c482328303068c63d85450301068e64089e918f6068c56f81e910d2203c1308c628303318c0c092ae835f4f6ca0f41a38022320a0c0cc6315be0db4640414fa00a0bd489d41499aa231cc6a8861718e9050e10680b10285046e55381d881c70dac2eb893d07aa1d34376406f858e5b6403795310a7a152c5bf8b8b01c6550c16b82bb05d220045d940e38a9614f4559801b00262ea41488809112e038c39e86a30de2494a071c54b0a7a2acc1b480131752183c134962f16c501be16395310a7a5c3a02bd6bf2a162c74b3c402780de004419b806f01c604140a785430236009c5ff876f14d2104c02b84951812037cba980a90819015e0378105003e053c2a1811b17fe29a410c802700ae060406f8c090292071460c4149829e150c0828a6900de2ffc08d802701c6104c00f821900ae060406f8c0901ba2f4c6cc83f5159206ac3b781490e3e13f20c0ca6926c6171c5e04057882606ac0d7965f17fe174c02b85e10bce1c3c4bf8e3b28a21a0460c94170dae4bc4aa5414995922ffc3b781af034606040a483ef03fa0a2c4bf41a3a5e21c4cb3b418183562ffc56484130542079440440e380de04140a7854302362ffc3b7825301c61d2437b943d28a2127c60c8bff14d21fac564880903024aea071c14f020a150c071825317fe1dbc1e48a69043206ac5c18899100a021c36b850d1831038e3a6814f0a862f8c0828bff14d208644cb81aa804f2ffc3b78a690432253c4a580fd1846009c5f182530fd65b7c405874b0c7a18fc43d89ad0b6e198c35386b10add009e61180fd14d2007c0b681ab17fe0864564841301c627bc96c880918121d2c321884517a60adc07d95cd28ca112c9788f590d46009c279414f820a29b46138c05029e2b3c602817986da06aa0a7c21b106904160378337023606bc0a78105270d053e08d833700de150c0098c230ed62b2407e81af043e2ffc0828149835e06ac1508809100e211443882b728ca4acc39486a3141e2f8c0b681db003a13ca082c21f03ba612c0b6828e80df068c03781050a963e7c6098bff0292550c1d994fd05d62f8a0a4cac917fe05e453480b123d2253c4a581b7184651f497d81ef01b2036c40688070f821f9c0e48151029e05245f187810d8a1f341058bc101a24b5c7308f028417010c39e41b78e0e1c0c315897c82f32ffc564820b0356104c16481b702f24b6c15b8681109648d44079543054106de604801318462ffc3bc8ac9037206dcaa183d1101220344228837056e549421e86812da24e649778bd28593022420981ab17fe2b240098707092e22444048845056e2dd429342b7893e12b4a2c8c188413203cae94105968601be2a28b410a7a2cf43838aa300de085c4be8b452bda21a440781ab2f1a2ce2037c707122201bc310877d0c4e18ac002885923e101be551806f294203fc5a2890f12262ce40d5836d044901be5a287770c1e2a8c10b8a4b008608244f493850ea62cec599865901f6143459f81811f46215c3a6885f10c64f34414919710f60fd408286632826124c037951d059610f43c1858f2aba11ba133ce652615081617582672e2a0e6402281b530da24620b5c013141a30045a2854d185503e68c982b701f2173c2c6811f017e0b2207ccedd1dca02fc08e40cf84de17ac96540c19cba3f0a03dc2af2e920abc6848d36807704ec77786691aea03745a8919710c6202cb0f94f718c1001e01d80070a1d00ee0eb93a5003e075401d80290182240c3c688bf02da13bc276800501f2275a01dc1d5018e05ac0c38aaa800f1434027801f03aa075c0229381000e081401d80bd1872081c07480ef1ab9001e1738045270201ec458804f03aa4154022801d019e1b1c04d8503000d01ee02293810022013c173801f03aa075c458989712d6081c31c85070a060264476801d2592127403d85b92c521f6a173c0c7003a0114065850d27020aec17786e105cd0bc624e800485df031c06080252c2d0b9e06381d703aa007c4d582072e9e24ccb0b40f981f22c22171c6b30a7e50ec3a4838685b3087410d8a96807b00c401e8e68859b1dc4901420583f60812145c57105150436063810c806f1c4401b42b780160c2a150c215181908ae270822a85231de425c42418c4a090200cc017003102be057820d24110a3615c88e6845f08bc5aa4205840a2b12051c60301450a2e2be913484db147c8d04259873e31ba115c205087d089e1d7924c844716a4a7a863683db5e0477841c5835e) (q (ReplayFast.packedGroup 6 0x347c7d840578026011c019800d0032002ca5880212cce6174277841d092e022430788332dca23fcba98e6701c2493425a40478066006400584c7053601f4010808901fe1b144a882792706042a00cc00b0026003424b802129a21ccc398801f0032262c28785cd00261b748e28c5500365b4a00cc00b00260034a68801f0c4a1ccc20e85a9011215f43478693062a143c40c818503f6068a006c07d0016008404480130876003400f81370032534439987310c4a26644c58be91ede143c8dc90e32bbe102c8fd88ff16ea0b4a00cc00d0016004c03e8021011204dc00f829b0876131c270910b29625c4c17f9829029d0036005801300fa0084044843b0b5200cc04186351ee602ec16a953510a2004405a806322fa14142878351082a1b1400b941d05fa39ac91a400b8112002c2148b750066016c0448013001610a4010801904f616aca6b80830ff6011c063847d249a0032023c05b1772002a006cea1037606aa005c013003200343bf850f0032004c005973b0042022402d803304f6535c134829b0c1e01e44e2830106664e0c128400d802600cc00c800b2e76535c3bf87248017006402d80330042022400980ff0c1e09ec033841d001613d42868047058a09a4377800d0c7611f4b6c8455035601bc0b583e72706104caf186a92c324cf4b0940478066019c005802101121074286805b04f615cc02380130032535c32d805704aa4734b9c88770dc2005c076877f04da26cc10f818d2391015e01994790017019c02d80330112020c03f850f001609a4077813d049a0ae406280bf022e255a005c03300b6006400980210efe131c044827b008e535c14d865b04aa002c076818700ae0414045834b0eca01dc1c78f4b043e3baa045c30106663d2a03fc021011200cc02d827b00320a6c28780798112399c07f84c702164e0c0828077867663a40b6924d1d95019e010808900b600cc13d8573008e004c00c94d7010610ec03392811cce143c7e984c7020a1c32033c089087609ec14d850d08164734a3c825505820b148fd845506a6044414040478032011c22680210112004cb7d98570875011e019805b00320224010827b002661742038033089a0084023808901e2183c916881d2d0e214c06280bf11fe0d4473d82f710663c1ca514047889a008404480830026122cc2b90ab0875006602d8033011218b43128047092e007cb48983100324d3407c4019892e007c078828b13165a4400c98a104d2310c044850f01a604749e140478112016c0238625164600cc0108083103a2dd406987511e5648d413d847d031a02847b8404780b6019cb48826900660084b3384130026476459196d90c1e011c4cd4067806610a402d862500ce3cac9da406780ce016c019969104d2004c2148b232db218943078d8508a25af40e18f6717322d845cd4067806610a40698a2e80b70224009863500ce034c01984a1090e016a033c01305aa019a037d1011d4e43dcb0790f080cf019c01980212ccd019e00980bb0a1e00840fc860f00ae12d40138127010627e202bc033004211f2023d8f7162900ce04180210066011c033806f00ae2f640458487067213b4271816f01a6131c00d82ff003e0224074801300f2125c00c870d1d7e01da03cc083004200cc023806700de015c5ec808b090e0ce427684e301a60224074835b2c2a148c03c807f053d022e0338021010600cc5ec808901d20d6c0458e85051a3a5c3a88b5e8117004c0238f73011200cc074806f28a6019c0418bd90a1e0ca4b0b896504a901e600981811ffa19a42eb959280af022401980e906ea011c0448067003e004c7b988e50b561c1c3aa875d00de00cc074835b0042020c02b80d300f2125c7a9807f053e06047fe884f1e6501fe154849a80f30224033805700660c3203bc49b04be12ec01385d700ed015e033802105fe011c044801f00263dcc47285ab0e0e1d7c3aa875d017601bc01982c70a1e62847a980792196232c02b987480f3143c0c5841d103201fc125406f8022019ea9680478112200421480668067008404480830066007c023880108520ba48858140808f00cc3988013000a54d42148083001e0e540088021011203fc02386f5074a131c1a286aa808f00cc00980052a6a16a431984290022008404482ff065e1b14287850130520b1c4654033802618d4009808a804300cc2d2808900260084074842f0bdd0086217803300f2011c019832f06561a8c17f801f0ba60224041801301fe006c39980110e62264436286bd24d6065c515826f13161b44010828d1f5a3a3c80e8ceb2f32113c1f5907a804348fc010970f00de313a023c433003e004c01980a52962011c007808324d600440449687019e18941d29080814b00cc04480e9008f0dd4019c033014a047c393804701a6059c0088751010605d41d28f072baa47940b8898316d9059e00980a50e4e47f408f80470ea210cc7b840478026029408f80330e66011c55f9408808f047c0088013014a1c9c8fe801f086600cc04480830d762494134950b283a481402383a516ea48d2023c04712e20fc47b840479e9211e402390e7208e08a4756411faa5a029601984330b4a0224041801301fe0a6c0528167023e1d5c2e0923d251e095c5f08a8116ea18bca5280c7242226d40fb917d2222448475684531fbd059e05285a50026) (ReplayFast.packedGroup 6 0x400980c30eee03ccb6c810111224abc405887b08d6285c071915f059a1c7c57641018eee5b644fb92ab10c2218c44b887b0202042c3a08c9c8217175c123874d12e9040669b82cd193d03ce010800101e227dc0008021018603c4b6c87772556218c43d80f306de2af43a08d3681e72b9c1668b0e81e30dac1b4964d1ffe49b2077c36920da2ad2061c4970042004c12b800123b202f406180010042013400991d9017a03bc6878c9b171a151c0788cf71386272469340efac0a285c5d740c39a6a285c6b240bd80262ad45969605161900860108001017a030c3b580ef17fe2e2c69785d7092e343432097d50c2e153c69291c710fe21c4c7289c319e903be0008021017a013406184132db22754b6c84132f0a1d2c31d86410c8603bc654933525de340c13e8389175503be405887b0186125c4ff8c088187104c6138bad1a62358c469820e817b0dcc52c4021804201461b98089288500860098d2d00262c94019836900260134592800117523584ae3880d100600846ab8805241e002c24b8d3f00a23404a5995311892329a028c54f2b8e20143fc880d0f8220846df404d80260134a1f800b0002238c843404d809a03bc00080132db201440bb83c327ea151c061885f135e33dc3f380bd28720acc4c78d2680a35b64009938f171a16243208100809b013400080f300a2042c55c93ff1721014600980511a69042e00096d901de004c3f9856910d2203cab88013092e344c45498f681e71afc5a48969180903be026800113d203bc5e38c6715c60da49b240ef800227a49fa8869101e4df4108801303021624320810a81871bfc9fa885f227a151c97082a71e45013600096d904ae0bfc009804d01de238c07981811ac22ea45928d2d2012203440387c1105a1f9c05c854f018503ce24b800101de238c02696d904ae0bfc07987790282462cb6f88070c7619043f392ef1726350c635827d056503ce4718b8b18c234c46868aa116161dac320854f0cca221443f87c1105a1f9c06140ef8002013407780f32db2043408f81610a8a5dcc32189e1186d047e00096d9009a03bc079810d13c255fc5b3410d821a27a41dc8543038104362a383bb038103ce00987f32db227dc955977310be1d2c320887101e6040446a810b892e316a080c497170d03ce24b8d1281df013412b80130302000417f8051171a34d458683c327ea151c42f913d0fce20a405c80c388e60ad4b11851480a3004c0c0938f002603ba026c001002601340288181017a030c077cbb1023e25a2061c0130c3e060205ec0131151014630d86170c5201346338a1728610136009943e800300440008373009a04040b58166809b022402681ad003e014407981df01862a32028c001035a05ac04481df000e2414195818c809b125c000800d020205ac17f8429011203fc05e82c501de0734abb8fbb1d32425c9ad85a323c2013402886052502427a05ec16b043e02240bd80bd00020034ac440bd80020d6c080816b06e63ff2040c6a90101020e10e88dd0a862bb2000c083002205ac085800102b602f436490be817b020c008810b00022cdc0ad808902d6040408680bd01860044085816b0112236c90c85df1881056e0b580130302004431494310c2e261a086d69f1275042e0b5952c800302240ef801102d6004c0858185010605ac0448001188205b42ef8b5b2432062428740018852425c0448e99021a08b405e80c3021e0044080816b043e06f417f95a522f6289431c80011eae13e44c4805a8003000426384d1220642e2000c0ff0002056a0c2d171021b421c008816b002612f2085d43f0c5222a450b9862810705ac04181850946042c08682a4830b2cdc0b5810d00260604008842920ee41a4a1f861708c64abc633410b802204340859076810743d4044827b010605ac080801102ce41da080cb3702d606140808013021a004483b943f2fbe22a4acc418d801a0224219848c830b10cc0068429011205c645d973d02df118c755416b811225b2085c0130215059e009853882a3004c55a8aad12022aba0a7d57f31ee32520a0c8dd118a5b7a09ed0bd1d2a4274a4d8fb6821704f40858180827b0a6c25e4137884e0fda092c01f11fe0b5a046c59d047501e60468078823f004c0c08bb1076e34d208ecb27019a021457589d32e49044606e89a68217049430b977118cd04165c58151198d03e6780800d03d903c61088298802b10bc218800d085209ec00a409da9821304199408585f602141b3809c81db2c545fb40d381f62d3a067c00d058502ee32080ba81975c64b4c8bfe81771dc433340b58a8a1f0a045c76d0a861cb203fc08b05b63462010c21507760084461846100fd029600682be8117346458d836d1a9d01fe01085170a264d9a006c15d001901f6005828680f3185c1e2828280ef1254002406f80b63cac4f240678d2a538c80985010e0e0cf429085a70aba497a021c00b0085018e55691951545016e2bf8945067d015e1ad81ce8093151c0d24047804e49b2019d1d9004e2222010c26726f9006668b8b1906da352a00bc43300090036065800b8026002c00695351eaa002c009800d0c6a00cca9a802101121b1423e81e31e96009c024400d8016004c019800d0b520084041801909c2011ca6b97132e7652c4c1482692cce1dfc673805704aa0d3c00b81f5018e)))) (q (q (ReplayFast.packedGroup 6 0x2bec7969400810710740024067884a1064b1b823e8063010c09f40238eae140434b400f802e09d2005c0050003000400584291156125c005803124b60006000800b00cd000601880c70002003c0058429057622b430581f707ad003e047802309c200c40518001009e00441ba8017001e002c2148089017a0d0c12482c3024a024c08781171b9e0d8c4654023810600c4051800106ea023c00b84290112004c9eb81e30176008a05ec0a300020dd400b808904e9020e01880a300020dd4047800f0112007c0ca824301065e4205dc031017e031404780a3001e002c044801f01060d6490c8249036a52e2051c0a300024e0c00584292fc1028e04480bc811f002c46684970002028c044803127060d6cb4f8083025e004c066835706aa08f4008808f164e02142a289c710ba483c575835b1e0e4b1457940a3892e00c40058ec3011200045eb800b01d1020e0c382928103028c3ce40318102002c39e8030810303cc35180830026020405d92af01ca15145d78a17156902ee009818101e6020c0188001164a33946af83b113e60f3c6aa880d0f82004400996f90302020c0008ce507622c9410a803124de2ea405c83e52b8a07246ab807f033e4c0a040c0f3092e1a8c041808101fe54ec402880b241e21ec05d861b31225fdc79086630c76350465085d7032a302205dc0830ef2125c0448add18d631f410a80e301762f042e990cf04ea11dc61940ff8102020c018800100222a7c2e8408181e6125c04180310016000495780810a8a039407f858b074903fe10e89e9112a2abc50b8b9481e7020c018800100222c9c0428969153e02141db90fe8107020c585800101ca04140098d2d18c2002c30d8f57010631840098d2d0c360394550800100164814780408381062b5c0098b0d01ca2ab4bca8641092e2c0a041c083000203945b58c3b00263324bca8641092e32fa072c0110061020e07280310002004c04180cd1a6656f4430885f0f6a44f40088c93171a02e4ad940f180222e3a041c2172bda217c89e80e50062000407884970002186cbc48083029e18ec0ca837481e300440e8808481cb004c0c082170002022407f890b18ca56f4431849710f6316c05d82630ba62eec867821718b6098cade885d1062483c43087b512be258c6188eb1258a27342ee984f044901461af95ea8063002c000801301ca00c42229077000200c4028814519990146028800101e60ee407840f38062000400984450016331c2a190be80a300040188121002606046228c4b06ba162431d8643032a30ba018c0e5001600c402880f30c3e41da079c05100620394005801301e622a483b40f380a200c400980f32bde3582079c03100a20394041c00b2b1d0146018801301e60464085835f076218a45678b29165a49b437c80510105042e08c8013115234c46028d351622085cbbb80131a6a18ec3218195193d03ce0798001164d03ce0798031077e00040098543042e4c543a589e3019903ce01883bf0c3e004c0798b0b161a042c3a587f482172c2c2a1861f1ebd03ce01883bf000203c64ee8b2681df0e1c3a585888063000448580e5001600c483b40e5801602240008bd72986019e214849700dd014631d81948063004c0c086170be1008601883ec80371aec31840018016000407280510576008400786c300361af409b93770101000601080e50d7a1b14000842900ce043c08b950b01de440c809818b2432147402d40ef804203943628dec80cf03bc08a405180a2019c24b843301021a0423e9589024d019e01080e5092e0aec3408051086610a47f880ef06621b14287841d003e0224074841312ee0bb4a3c95130a7a22ac800806716b23a52077c02101ca0cbc19686c52d1103a6214928481cb0084005873c818718b4b7e40818852016a010c0510041013637d81be8043000401080c3009a03940c88c051672020456195bd10ba21342a396d9092e2fdc32088c702c62ff44e1924c8103064456195bd10be21c459c854701d21d2436b8bfb0a1a2fe430b808081d32b0c4a089432db203fca1d8bf9044a5a9a072c0c30d42030c0108191000203941dd8a1715450396061802103220004ad480e51545013606180130066022402680bd802e09ea026c0ef00260084000835b017a01345c095ab2b5211aa026c0c3002600cc04480e90656005c02680210536000407f824529fa31fc5d1813c81df0084009804d018600cc00096d91a6a2e3400f81c7053233dc1b9804d040a0b5a061c021009a000400980c301e203bc69a8b8d01e633dc175839281e71bfc0b98f2281df042c078802101de03ccad5410b81e20134061800100262e04005976481e7095c00991d881df03c40108001002603bc07880c300260004026922f29662e04ad8802081e3008400980c30fe60004b6c804d092e03c408680f306d250a4936944b02162812086c9f72556512c431864110f60c9468940f3afbe0082078c0f30042000408680f108d64aba086c0890016174cb9e80f30203185c69b40f38042004c06187f3009a00042eb80f3020203c41b78aad27ea218c43d86170dfe198457f810b8c764cd2080c0f30bae0004b6c8021020256f45ab8bcb2ca61c7c4d14101adb2125c0a894292c0a512c3208b0281e7008400098cf0bae5b6407992af2896268c58840f393ee285ca1440c38042) (q (ReplayFast.packedGroup 6 0x5040b9807d03122bc466382af02e606f432e806b014e069c055c50d198501ae0c48af1015601ac66382af02e606f432e89a1134a3304053854301be084c0d3943b05c61d3436a86d30c2618741ff847e8157331c57882af2b7a218c8cb88610f6a1dcc0c480df000a05cc0de82131342269408180ab015a00440538ccd26be06640bf817d0f5610a426382e30d6610d436584671d7505ce66382af16d62bc40c48077197e56f443180b1232e51720a0c077197d04f645181c28247043457388ef15fe1ddc48392aa807b083401e40818c060202011c7610045034e32c80d28237004c33c411783f608aa087c0132fc90336a648122817b08440c940b98536618a05bc29b0611017e00b8429011100ae30b8b0c8033638c6d840158236004402180d1002a00640068a5928bd006e8f58faf21323a4418e86b9291608e200cc04300c2010c01580130032006c2d4800d00221b1402f8fe501a21c6c146835d09d241cc066849a80bf004c7b9402b8026017a00cc04300c202f4008804301a2006401580b70a8202e477e40b7808603440ed978280570064008804301a2004c05e800d0c1e02dc03f81db02821ddc408800503b210a42198435083a079477a8eff1caa3bdc2c7802b279e410205bc013001a183c29e90731dfa0ab405b811717860014b6a8641086a107474a909d04d61e2200cc0110086034400980191732043c1568efd000a10a477a888709aa214478140198022010c06880bd01723bf40068ef10a96006205ec011008627a405e817302ee15040028433086a107409e40bd808600440068005017a067c0ee843508663bc472a8eff04d629645e0419f800a1074008804313d2083400981810c1e5fe4c7b957f10be20a40cf8c6903b246b40ed843d0a8a11c20cfc0430026060400889e90c1e1ddc0cf81530a820ab40dac8b303de1f0a0cfc9e9041a2b6c56e877731ee0014abf8ad9083a2b448d6843d055a29e208dc04300c1039601882d080b30f3406e8294807f4e0cb608226806f09dc008800d01a20aec0688037007e1b14ab2800d06561af4361805900b6109c9bb40599fb6016a01bc03f0d8a0cac35e86c3002e031c91c87091352490401b81ff039a007c298865501c900fe02c8709002e031c0068011026a034401f976505760dd413a833d072e4ddc10095cb03da039202cc0c703e600440f181f5023655940cf84790152003415d937700b1046e06380e50806445a02cc00d06b60f5c34d8b73036a382408d877900b107d6008819f08f26254b0b41f3802203420f6c403092500c6800869b126e44b48a8845922ad002e0058030826b002c09a411d801604720f5c00b2b0507a600582d8803f007c5f4403b801600ea0f3c00b04b5079600582ca8247002c09141e380165caa0efc01f117d05a600f8168804b002c01241dd8016303a0edc00b174100a6005802883a3002c53d41cd803e1cd209dc00b02750556005815480bf002c02f41c980163d8a0e3c00b17e9071600588fc8387007caee41c180163bba0dfc00b236506ee00588f8836f002c98641b5801629320d8c00b221906be0058f5a835b002c99d41a98016237a0d2c00b2e49068e00594ac833f002ca754197803e18e2068c00b01a1065600582208323002c51e418d801629120c4c00b14fd061e0058a84830b002c51a417b8016298a0bbc00b14e905ce0058a7682d7002c5184167801629ca0b1c00b14e105860058a8882b7002c51b4151801629f20a7c00b147505160058a488283002c529413f80162a3a09bc00b152904c60058a68825f002c51941258016290a090c00b147d047e0058a468233002c52841178016295a08ac00b1459043e0058a54821b002c51c410b80162a42082c00b152503fe0058a9681f3002c24e40f380162a62074c00b1481039600582f081c741a47d782651d210336c1485a9002618ca065c013119d031e00995cb002e49a2062d5bd10c6465c0d740bf802651ba018d30d00b500060098001006102f60098001027d02ee0099268814710e421a808880c7018c9d48928811f005c044c0130cf5020e009932480fb00446664061802618d202ec01300f900f60588a86802701dc095815d000a004c006867104f5004e021800d000a19c411f93cf01120bfc0098f2d0446131c013859480270014338800d279e010c336823f047a004c01e8bc1177a296c013821b01be158c42e8863241e465c9628db1176a02a40f99813014e361201ec00501120bfc338800d279e19b411f823d0106004c32e803d035229a4532853d00c2158c42e8869241e203c9628a5d00ba604c015845f1b0a564c6f888810dd23dd202ec01300ba29b41e98a6280c30874531403d800a022417f8671001a4f3c009803d181202cc06f8061020e3d8410c8ac280c3302406f80b3004e19c4041860f0f42465c414886308e611c421e806100ba309c0d593630195018607c845f1e323bfa01ec08905fe0014338800d279e010c336823f0026183c10d808f1292251c01380b30ac620bc42e885f10c61f9c414919708e636c401e80d703de07c406c80db05be09f415887f10a2a1f34199833b0f020b940a380610262133c781408f8ce200349e7808e81130014338800d279e010c009808922f22edc52f8bdd17c6023e01380b30436641c2b14089801a0014339866d047e) (ReplayFast.packedGroup 6 0x28a022c89f2b12026414d80c7008a001ca468139013a02dc0eb939b032e52142e580f7040d028e01880bb0536028c094803126320aac95140c9803a227a063c29b113e06fcac440c5963e186403f40bb802a004414d80ba8183186c01840bb81a2227a04dc0111a6e0014219801106d206aca3f835b002a00c404d80bb190902fe10a83d510121ed416e40bbabfe05a41d38b00817300ec0ab807e815b185c01840a79f860592009c013023901fe009807e8067004c01940a38026052204fc0130301026e00980b8812f004c222409580263542048c01301f9023e00981c8811b004c454408b80264762044c0131f89020e00996f88103004c3bf407780260632037c013026d01ae0098b8c80d3004c57c4067802634ca02fc01319c901760098d2c80b7004c55a404b80262c32020c0131a4500ee0098b2c806b004c69a402f80263582015c01319d2185c6724025802600ac588401b802603e200cc01323b2185c1f38b2e8017037400c400180360114000800b012a016c04d81c500765ebc0eb81d5057603349ca80c1090a138c34f85768003006c000977900ba071200dc015278e006a011c00d004610c49e3800d0145008e00680a30037008c00d83231de60574011801b00620c8c4fe4023804a008c0ae80968047013c0ae80050062005c9e794e90f9a1e0c018846700463a42012c89f156200c42ce8e55002e234477f8237000a10a477a8875083a3bda00dc005085200c400d9093004a117484640258036424c04a89e5014601140db80e3007609c401340238026107407c908b08ea10cc048401b93ca006c01886a3008a00bc26a847b0272008c22c90a50136028c0128966805f00c423182f50556420a00dc4c709da138c01a801b13ca00a414d82f4803700c42cc86a31d22424c848802f0e3e1a1c00d86b920d2223c3ea808d000e1ff201ac4e309da131c018859900aa095c28a909321221c7c34392d30d7200d44478ef50faa00a414d82348063012c02f8e991f76015412b8041098e13b484b85151f76012c02084ef0062431a020c041218e017c74c804b002e0154027961b0009010602f8e9900ce3eec351805f1d32012c02a82570082174c034827320ee4e040c18431212e145426a90be80d3017c74c805504ae109484f8fbb00d242e421890972456133c509406980be3a64025805504ae109484f8fbb008217d417f94bf00d5017e0ae80131f7600bc00b80692e7a430c02f8f0101ce107407c909f08ea54743c488230166603a02fc01700d25cf402580a304f6009c85f4007800e011414d94452b11012e0258f571f76017c0ae90971f7601bc74c83791bbd01be2188435012901ae218909680cf10e4861405f8642421a025c017218500c61919086804312dc28d401380620084009804b00be1242025c089085200c4010813c806301dc01080130d020af409d803100ce0d6c02581270cd207044158073018a31ac4ac8c6080cf00c402a804b00621a0408185e31d1a3ff40e080731055012e02580130042461a025c0770d0100fe06d81088043008421a80890872008600b801d0042004c0b84021811201dc0108031007e012c14d8013003a107432e802701460392025c0131d8500fe033885300ee00740258021006203440038f9b067a04ec03b801d06b6031c009882701a202a401f809b1e560b842b98bbe807f0f5c14e8259007e17c433480df052e022c63040678062008403b801d06b6004c7fe95890097004c340805a807f07440d881630746059a01dc09b004a071417084850191008600b801d047e00ec26380130cba01dc033803f1d1a41a483b907520d6166c01088150f0e4f3ca72403f817e043c06380a90062029c0d1804b02361d9c2098063037600fca78896901d9012e018804a80770074047803b0266031c01880132fc24e0c031897701c2152c11390828077004c05397e0806301ac0098081014601bc0638083015a095c32e8077083a00ec22a80d103ce0a6c15d8681006100ee00980830102028c03b88f50bda0d6c054810f0852027c987868102065624964803a813f020403b8013013d028e0038045026901be0518081003a5a6c0378077010217b4087801315061384a1e809fa42e016a037c0810026034403b806f00b6182c15d40818bda028c86780830852020409e843d00d60d6c05185ed002609d4850823d00ee1a0405285f11aea541c62d8a0118d5020609e85ed01761934b68809f017e020c3be808100220654103841d0c96458408980cb022e5eda09ec0131155044e3be8013027a22f2081c013057502b605685ed002601dc8618ec3007102b603b85ed0026040c34080ac820717b4035810f210a031c1b98112815b00e4861406b81465a6a029c0ad16d60624058805300d6332406f8cc70eee02d2056c05308ea00540358cc90022333466380f90c2e150c8b340abaa7e13ea029ccc7055e02ac65f8af106ca4e0c1ad95bd10c22174422920f0206330ca3680530e2a01ac66480ad0311040e0358cc9031251e41a6823d015902ae0558cc680fb175c03e40ab997e0abc0358cc903122bc407595bd17b6218442e8845112e483c05587151982321c3c880dd0c860b3c3458cc304fa08f4201838281572f6c65f806b199206240558715015b600c64340ab80a651b4055407daa7a57b43a6820280d7))) (q (ReplayFast.packedGroup 6 0x2f340de81c7005a2ff401080a1249a20a400f843d089211b41f480fb0072555401d9837088e005c061403baaaa03ec01c84810866030c223824f10b5007e32c80fb0072090424791ad01a6023c20280c3003e09fc223402d928200cc0bd894313a62f340158beb25522174426931f087a59240d08863232e217c89e8861108a06ac3b8803d13d600bc0e5844317ee00b406d812d235a08c41fa8403209100ae00a803900760aea010c039002a00cc0bd821b057600ec5f5802b0072005415d8021007700e414d894102f600cc1428bcd004e035201cc007177500ae008804d180900865f5803302f61ddc4c28b3880270554561807d161d000e01d8077024a1ddc00a802101d2000c00980a7091e053c32098e72eca056a009c10d0056051402281150352016c03b81250ace21a440793652ba60d6c00981cf02b5000e0018039021a006c02281150352016c03b81250ace21743fc802101d24b1c0ad92990742052a01cc077024a011408a81a900b627b40974003821a011408a8125023e017c0278003032201242874003821a00ac0a28045022a0494001804f02b6015c9b240038036011408a81a900b601dc092856710ba21348fa8777004203a41e58701263e10f402980870006197c09780d30071017e086805b03764aba024c125008a045493a816b18a621743fc8015004203a4024962102b501261d080492641016e01080e9008a0454299812480a71b5c2868120804300ec03b8021028a016c0978045022a04341dd86172661008609280530322043408f8045022a0084939800b1386056a02dd4b302b604340228115035204942a280770ace08244344053824a00540228115021a2634027c00b034a57aa022c02b0022051201dc00702d500ae00a80ad00ed008601086af008a131c027803b10d2203c10d853d00561adc025802501dd00ae01580b8809f05140298869101e013a029c1450a7e1dcc2b0403b84365fe4b05803a808b1abc010853d02aa1594430885d10d22104418880f09ba127ca628045028a013e35b810c808b011435b804b0dc2062ca8983f51bca5d3c5814045808a00ea015c02b16210116370818b2a265d3c07a402b86c222e2010c02105fe004408a805b155a021445c40218a82008426382ff02b206f40ba8f888043006c0ac85412bb20844629885f227a218c8cb87d90042012c2eb802b0e2a2b0a015c10d042202bc091402182b2150426382ff037a05d42198f8e8017008400582af00a6285c0c2400b80be0044010802b008a013c030800b043611a4abf40618a8a2d72027c02b00a6011401082af142e013c0588df515c9013e022805300560084957924f0436001c0278b5c80bf011402980210056017ca8f89d3191d017e02f802b00a6224c4e8802080bf0114015805f0c862baa02fc021043600ac02f858916ed017e02f80532ee2008202fc0450042086c015805f0b12323a02fc0530042086c0158007009e150c57e8059942e026a022c02b00a60164010804511710166015802113a2014c01593831125013e2b3885d241e47d443486432ee6512c3bb8df502224dd4913868b00f20df41bf80590006063c37283710fee546a024c27d057500fe036803e808b0d6c805402f816202d2015c05300d20abc50b8021964e00bc02f818700a61de40108c8b0056103406f8715199d00ae0228187005602c40088b708043061c02f8053112620343d28007188a0084a05957304fa02a40524045802a00c2017c18700be2f8c029877915ee01cc05f402180a600a40108af6805329640024021830e2f8c03a807300aa3a3200ec01d1a6e03fc0338021171e00a466c8c9c8053007469b80ff00ce34bc0108b8f009231940a194b319f1008600e8d371a5e07a403380150202150c4df885f10c620a4438887b13b632740109167003600a40548471087a06cc8d68745080e33e40ef88c918c900a6010806701fe007469b8d2f03d226fc431887b13b6327442f88710a86040400a8f3501663194a59975319f201ecba8402180ce03fc00e8d371a5e07a44df886310f6276c64e885f1052150c08080810eee005468d80291a2219644db843d231e102463294b319f21bec1c384cf0a1e00848b5402980ce007469b8d2f03d226fc431887b02021ddcbff401d9a5e03fc033801d00a600445c789d30a8a327401481b92756057c632402980ce1ddc07f8cf91e7e261200ec0f100ce34bc00e8d1b01fe274c64e8029296633e4697853d01fe02c403381e90ace217c89e81a127922c3a014c0ff0162019c69781e90a7a159c431919710be20a43bb851113f631940838da3007a06d4bca861b01b2036c016814d0c7a0f74238401d802a2632003c29b01760184018861f113e562404c829b03d6005c00e80070176031c027938b08fa09ec1f3809b159d0076094801d00520bfc049802f063601949c5402f803a00a417f80931f5a019418b401d913e0074094803107820aac9488fae8053227c00e803100520aac83d935d0a2900a67d784631f6d001e018861f000e00c405d808c800f001c1ad80bb01825f7c0174007800e00a412e803101760a6c19d80968053227c14d8028800f227cac480310536011404a80c7000e4e2c2ad809d035e11ea04ec0bb018a34741b6809a812b011401880bb0192479404a4045ab12227c14d8045035e) (q (ReplayFast.packedGroup 5 0x2b22000c12b000a00342148000801b005c00693cf04f6009c7db400d801a008c0188fb7000a10a42318fae8027073c5604009800e178c02184130116000c00880310032185c02c40038006041425980130006345c6978007020a007c00d8009161601cc8de836f004a348420180551d1e007444d87b90f4a0d040cd401d96160414039819d06de46f43d38b8b0106175c63086f10de61aa436a8d31078e0a243ff83f91d7900260018b0b0026000c68b8d2f020a006c0398153054600843db40038026007c00a801b000e1ddc00182172bda218442e8863112e1fe443d80090bae0dbc0758b57059a553c3798167027e1aa4357815102161d24079800b00220aec179811904fa058405e83e301520b9406791cc8013007c00182170036001c07f801d18c9000e00f87770026006c09d8b0f000623bc4798b052ff2175c431953d0dd6465c31e863f0d4a1aa4356803f0f8e2c4429e8011155a00bc4f580b101b201c40da814d001100960828b0b0f4e3432009c02b003e006c0098105161646f42868d20802700ac09d801f0036004c2eb836f01d6553c286810a802700ac00f801b0bae000c0128013259d00962a28543155a004458840138a1a009400f86110c2a23cc47780030056020c00d85d702762c1cbfc965300261bac36b886110c618fc0088063108a465c2a2802f13d602c401f81f101b201c405581b4805704ec00f801b000e03fc6328b0f003b01cc00e8d291a5e1ddc07f8dc70a5e27ac42e93751b46269c5c7884d193a02a406b81ef01be3444015843d26124c7c69b940719f100ae32c8015091e46b404784210abd007e00f806701060174037801b0112012c039957b0a1a010200fc067010601740378007013e005400d807f003e00d429f8089009601cca0f81f1173e1cba00fc01f002201aa00fc01b00ba019c041801f00fd00868cb9346803f01bc044873f0095006e5ff8027003e2ce4008817b0066006c21e8c052552217c41480150072185c5cf84708037301400d8bfd006605ec954886310f621744188a4f13b600b45fb401b980a006c602801f167200cc0bd92a910c621ec010821b007206ac30b89db179a52cc5f583a90df605b49d98386803700ac019817b2552218c43d89db003600b64db8bcc8037005430b801b1f1500ae56181ab00763014015803302f64aa44308845002a00b430b946d17f6100c8ab403b803e004459c402d87ea00ac0a3801f167200cc0bd92a910c621ec42f8829180a185c4ed8bcd235a10f423880a903c100ae00d8004803f00cc0bd92a910c6465c00f803d17ed007e0158beb034200cc0bd92a910be44f40e5814713a6) (ReplayFast.packedGroup 3 0x5401880010256005c002842902de22ea000c00300520dcc00580010126005c006800700110036004833d0256003a003c33d000d0026014812b0006005c9e7400790a6000e0048003042a001c0bc8033004e159c434880f2f0a000a003c015000e024401840078012001c005801100060d7c0198779004e40cc0e98051016204c2003c011000e00240d58127004e00340098131168602c40e793d88027285c001400d804e002400181ab000e049c0088015001a033cb8180a9035a582450b93d8801b001c0938015006e0b0a004c00d000e2aec0018ac9004e4abc1ad800927062a8c1dd83a100262b3a006c003008e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37654 : (runProg 6 (evenMask 217) (s37654,get4 s37654 0) p37654).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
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
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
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
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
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
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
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
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h24 h38 h40 h76 h82 h88 h91 h94 h96 h100 h102 h108 h110 h112 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u91 (R u79 Z1598 79) 91) 127)
  have good : Claims4 f s37654 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3602,(R Z7270 u82 82),(R u1 Z3 1)⟩,⟨(R u79 Z748 79),(R Z4550 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1791,(R Z5265 u96 96),Z1791,Z1791⟩,⟨(R u113 Z2733 113),(R Z6452 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u100 Z177 100),Z3829,(R (R (R (R Z7515 u24 24) u40 40) u88 88) u94 94),(R u100 Z177 100)⟩,⟨Z1046,Z4819,Z1046,Z1046⟩,⟨Z2004,(R Z5415 u124 124),Z2004,Z2004⟩,⟨(R Z2911 u88 88),(R Z6772 u40 40),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4108 u76 76) u112 112),(R Z7682 u110 110),(R Z374 u24 24)⟩,⟨Z1289,(R Z5001 u76 76),Z1289,Z1289⟩,⟨(R u108 Z2218 108),(R Z5702 u112 112),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3140 63),(R (R Z6957 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4314,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1457,Z5135,Z1457,Z1457⟩,⟨(R u113 Z2533 113),Z6040,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3317,Z7136,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,(R (R (R Z7313 u24 24) u40 40) u88 88),(R u65 Z30 65)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R (R Z4714 u112 112) u124 124),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u100 Z1851 100),Z5306,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2781,Z6559,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z237 65),Z3868,(R (R Z7538 u24 24) u88 88),(R u65 Z237 65)⟩,⟨Z1083,(R Z4900 u112 112),Z1083,Z1083⟩,⟨Z2095,(R Z5484 u112 112),Z2095,Z2095⟩,⟨Z2961,(R Z6818 u94 94),Z2961,Z2961⟩⟩,⟨⟨(R Z403 u88 88),Z4144,(R (R Z7717 u40 40) u94 94),(R Z403 u88 88)⟩,⟨Z1305,(R (R Z5047 u76 76) u112 112),Z1305,Z1305⟩,⟨Z2341,(R (R Z5739 u96 96) u112 112),Z2341,Z2341⟩,⟨Z3195,(R Z6991 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z621 15),(R Z4377 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1503,(R Z5183 u112 112),Z1503,Z1503⟩,⟨(R u49 Z2550 49),Z6163,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3393,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3710,(R (R Z7408 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R Z941 u27 27),(R Z4746 u76 76),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u38 Z1875 38),Z5334,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u63 Z2814 63),(R Z6647 u40 40),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z281,Z3982,(R (R (R Z7563 u24 24) u88 88) u110 110),Z281⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z4925 u76 76),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2133,(R Z5535 u96 96),Z2133,Z2133⟩,⟨Z3008,(R Z6859 u110 110),Z3008,Z3008⟩⟩,⟨⟨(R u65 Z450 65),(R Z4209 u96 96),(R Z7755 u110 110),(R u65 Z450 65)⟩,⟨(R u91 Z1371 91),Z5068,(R u91 Z1371 91),(R u91 Z1371 91)⟩,⟨Z2361,(R (R Z5833 u112 112) u124 124),Z2361,Z2361⟩,⟨(R u63 Z3232 63),(R Z7050 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z688,Z4484,Z688,Z688⟩,⟨Z1519,(R Z5204 u112 112),Z1519,Z1519⟩,⟨(R u113 Z2622 113),Z6264,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3456,(R (R Z7216 u82 82) u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3760,(R (R (R Z7497 u24 24) u88 88) u110 110),(R u65 Z128 65)⟩,⟨Z979,Z4772,Z979,Z979⟩,⟨(R u38 Z1934 38),(R (R Z5369 u96 96) u112 112),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2880 u40 40),(R Z6731 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4058 u76 76),(R (R Z7614 u40 40) u110 110),(R u15 Z314 15)⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z4950 u76 76) u124 124),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u108 Z2165 108),(R Z5579 u124 124),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 (R u91 Z3063 91) 127),(R (R Z6913 u82 82) u110 110),(R u127 (R u91 Z3063 91) 127),(R u127 (R u91 Z3063 91) 127)⟩⟩,⟨⟨Z485,(R Z4270 u96 96),(R Z7813 u110 110),Z485⟩,⟨Z1407,Z5094,Z1407,Z1407⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z5870 u112 112),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3257 127),Z7104,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z722 u94 94) u110 110),(R Z4525 u96 96),(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5230,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 Z2679 100),(R (R (R Z6373 u24 24) u40 40) u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3521,(R (R (R Z7244 u82 82) u94 94) u110 110),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,(R (R Z7277 u40 40) u82 82),(R u1 Z18 1)⟩,⟨Z758,Z4648,Z758,Z758⟩,⟨(R u100 Z1799 100),(R Z5288 u112 112),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2744 113),Z6488,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3842,(R (R (R Z7521 u24 24) u88 88) u94 94),(R u100 Z186 100)⟩,⟨Z1053,(R Z4838 u96 96),Z1053,Z1053⟩,⟨Z2015,Z5424,Z2015,Z2015⟩,⟨(R u49 Z2921 49),(R Z6789 u110 110),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4116 u76 76) u124 124),(R (R Z7693 u94 94) u110 110),(R (R Z378 u24 24) u40 40)⟩,⟨Z1293,(R (R Z5007 u76 76) u96 96),Z1293,Z1293⟩,⟨Z2235,(R Z5707 u124 124),Z2235,Z2235⟩,⟨(R u127 Z3154 127),(R Z6971 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4338,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1471,(R Z5141 u96 96),Z1471,Z1471⟩,⟨(R u113 Z2537 113),Z6064,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3321,(R (R Z7154 u40 40) u110 110),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,Z3672,Z7333,Z35⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4722 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5310 u124 124),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2792,(R Z6576 u40 40),Z2792,Z2792⟩⟩,⟨⟨Z247,Z3879,(R (R Z7544 u24 24) u88 88),Z247⟩,⟨Z1093,(R Z4907 u76 76),Z1093,Z1093⟩,⟨Z2108,(R (R Z5504 u112 112) u124 124),Z2108,Z2108⟩,⟨Z2977,Z6826,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z411 1),Z4168,(R (R Z7729 u94 94) u110 110),(R u1 Z411 1)⟩,⟨Z1317,(R (R Z5053 u76 76) u112 112),Z1317,Z1317⟩,⟨(R Z2345 u110 110),(R (R Z5745 u96 96) u124 124),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3199,Z6999,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z645 79),Z4402,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1507,(R Z5187 u112 112),Z1507,Z1507⟩,⟨(R u113 Z2572 113),(R Z6184 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3401,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3722,(R (R Z7440 u94 94) u110 110),(R u65 Z70 65)⟩,⟨(R u91 Z951 91),(R Z4750 u76 76),(R u91 Z951 91),(R u91 Z951 91)⟩,⟨Z1911,(R Z5338 u124 124),Z1911,Z1911⟩,⟨(R u127 Z2834 127),(R Z6691 u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z290,Z4002,(R Z7567 u94 94),Z290⟩,⟨Z1142,(R (R Z4933 u76 76) u112 112),Z1142,Z1142⟩,⟨Z2141,(R Z5539 u96 96),Z2141,Z2141⟩,⟨(R Z3013 u124 124),(R Z6867 u40 40),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨Z460,Z4223,Z7766,Z460⟩,⟨(R u91 Z1381 91),Z5072,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u38 Z2365 38),(R Z5847 u112 112),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3237 63),(R (R (R Z7084 u24 24) u88 88) u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z692,Z4494,Z692,Z692⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5208,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2633 113),(R (R Z6295 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3465,(R (R Z7223 u82 82) u110 110),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z141,Z3764,(R (R Z7502 u24 24) u88 88),Z141⟩,⟨Z986,(R Z4780 u112 112),Z986,Z986⟩,⟨(R u38 Z1944 38),Z5390,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R (R Z6750 u24 24) u82 82) u88 88),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4068 u76 76),(R (R Z7639 u94 94) u110 110),(R u15 Z320 15)⟩,⟨Z1260,(R Z4959 u76 76),Z1260,Z1260⟩,⟨Z2172,(R Z5583 u112 112),Z2172,Z2172⟩,⟨Z3086,Z6936,Z3086,Z3086⟩⟩,⟨⟨Z502,Z4284,(R (R Z7829 u40 40) u110 110),Z502⟩,⟨Z1411,Z5103,Z1411,Z1411⟩,⟨(R (R Z2479 u40 40) u44 44),Z5959,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3265 63),(R Z7111 u40 40),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4532 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1712,Z5234,Z1712,Z1712⟩,⟨Z2686,(R (R Z6380 u24 24) u88 88),Z2686,Z2686⟩,⟨Z3531,(R Z7249 u82 82),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3620,(R (R Z7289 u82 82) u110 110),(R u65 Z22 65)⟩,⟨(R u15 Z762 15),(R Z4680 u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1809,Z5293,Z1809,Z1809⟩,⟨(R u38 Z2756 38),(R Z6527 u94 94),(R u38 Z2756 38),(R u38 Z2756 38)⟩⟩,⟨⟨(R u1 Z212 1),Z3854,(R (R Z7525 u24 24) u88 88),(R u1 Z212 1)⟩,⟨Z1070,(R Z4853 u96 96),Z1070,Z1070⟩,⟨Z2028,(R Z5443 u96 96),Z2028,Z2028⟩,⟨(R u113 Z2943 113),(R (R Z6796 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z386,Z4122,(R (R Z7698 u40 40) u94 94),Z386⟩,⟨Z1297,(R (R Z5011 u76 76) u96 96),Z1297,Z1297⟩,⟨Z2295,(R (R Z5730 u96 96) u124 124),Z2295,Z2295⟩,⟨(R u127 Z3165 127),(R Z6978 u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z576,(R Z4354 u112 112),Z576,Z576⟩,⟨Z1493,(R Z5147 u96 96),Z1493,Z1493⟩,⟨(R u49 Z2542 49),Z6096,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3327,(R Z7168 u110 110),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3680,(R Z7380 u40 40),(R u1 Z39 1)⟩,⟨Z875,(R Z4735 u76 76),Z875,Z875⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5316 u96 96),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2801,(R Z6603 u40 40),Z2801,Z2801⟩⟩,⟨⟨(R u38 Z262 38),Z3885,(R (R (R Z7549 u24 24) u40 40) u88 88),(R u38 Z262 38)⟩,⟨(R Z1099 u24 24),(R Z4916 u76 76),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨Z2116,Z5524,Z2116,Z2116⟩,⟨Z2983,(R Z6836 u94 94),Z2983,Z2983⟩⟩,⟨⟨Z429,Z4178,Z7740,Z429⟩,⟨(R (R Z1335 u82 82) u94 94),Z5057,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2351,(R (R Z5749 u96 96) u112 112),Z2351,Z2351⟩,⟨Z3208,(R Z7020 u40 40),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z656 79),Z4410,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1511,Z5191,Z1511,Z1511⟩,⟨(R u49 Z2595 49),(R Z6204 u82 82),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3418,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3738,Z7466,(R u1 Z92 1)⟩,⟨Z962,(R Z4757 u96 96),Z962,Z962⟩,⟨(R Z1920 u102 102),Z5356,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2846 127),(R Z6714 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z297 u102 102),Z4028,(R Z7587 u94 94),(R Z297 u102 102)⟩,⟨(R Z1154 u24 24),(R Z4937 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2145,(R Z5564 u124 124),Z2145,Z2145⟩,⟨Z3018,(R (R Z6887 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z471,(R Z4240 u112 112),(R Z7772 u110 110),Z471⟩,⟨(R (R u91 Z1388 91) u95 95),Z5080,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2371,Z5851,Z2371,Z2371⟩,⟨(R u63 Z3244 63),(R (R (R Z7088 u24 24) u40 40) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z696,Z4502,Z696,Z696⟩,⟨Z1629,Z5215,Z1629,Z1629⟩,⟨Z2645,(R (R Z6356 u24 24) u88 88),Z2645,Z2645⟩,⟨Z3493,(R Z7228 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z153,Z3774,(R (R Z7506 u24 24) u88 88),Z153⟩,⟨(R (R Z1017 u82 82) u88 88),Z4787,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z5399 u112 112),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨Z2897,(R Z6754 u82 82),Z2897,Z2897⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4078 u76 76) u96 96),(R Z7648 u110 110),(R u79 Z335 79)⟩,⟨Z1267,(R (R Z4968 u76 76) u96 96),Z1267,Z1267⟩,⟨Z2182,(R Z5655 u96 96),Z2182,Z2182⟩,⟨(R Z3095 u44 44),(R (R Z6947 u24 24) u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z506 u76 76),Z4296,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1418 u27 27),(R Z5111 u112 112),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u113 Z2525 113),Z5991,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),(R Z7120 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4538 u96 96) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1753 100),(R Z5254 u112 112),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2700,(R (R Z6392 u24 24) u88 88),Z2700,Z2700⟩,⟨Z3557,(R Z7255 u82 82),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,(R (R Z7307 u24 24) u88 88),(R u65 Z26 65)⟩,⟨(R u15 Z766 15),(R Z4704 u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5299 u112 112),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2768,(R Z6543 u40 40),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z226 65),Z3861,(R (R Z7530 u24 24) u88 88),(R u65 Z226 65)⟩,⟨Z1075,(R Z4858 u96 96),Z1075,Z1075⟩,⟨Z2066,(R (R Z5460 u96 96) u112 112),Z2066,Z2066⟩,⟨(R u113 Z2953 113),(R (R Z6804 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z397,Z4132,(R Z7710 u94 94),Z397⟩,⟨Z1301,(R (R Z5038 u76 76) u112 112),Z1301,Z1301⟩,⟨Z2319,(R Z5735 u96 96),Z2319,Z2319⟩,⟨Z3184,(R Z6984 u94 94),Z3184,Z3184⟩⟩,⟨⟨(R Z589 u44 44),(R Z4364 u124 124),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5174 u112 112),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u49 Z2546 49),(R Z6125 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3357,(R (R Z7177 u82 82) u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3697,(R (R Z7401 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z888,(R (R Z4740 u76 76) u96 96),Z888,Z888⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5328,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R Z2805 u102 102),Z6624,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u38 Z267 38),(R Z3958 u112 112),(R (R Z7555 u24 24) u88 88),(R u38 Z267 38)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R Z4920 u76 76),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2125,Z5529,Z2125,Z2125⟩,⟨Z2990,Z6846,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z441 65),Z4188,(R Z7748 u40 40),(R u65 Z441 65)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5062 u96 96),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u38 Z2357 38),(R Z5819 u112 112),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R (R Z3226 u94 94) u110 110),(R Z7043 u82 82),(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨(R u79 Z660 79),Z4420,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1515,Z5196,Z1515,Z1515⟩,⟨(R u49 Z2606 49),(R Z6227 u82 82),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3437,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3749,(R (R Z7489 u24 24) u88 88),(R u65 Z117 65)⟩,⟨Z972,Z4767,Z972,Z972⟩,⟨(R u38 Z1930 38),Z5362,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2852 127),Z6721,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4042 u124 124),Z7596,(R u15 Z302 15)⟩,⟨Z1174,(R Z4944 u76 76),Z1174,Z1174⟩,⟨Z2155,(R Z5570 u124 124),Z2155,Z2155⟩,⟨(R u127 Z3056 127),(R (R Z6906 u82 82) u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z478,Z4254,(R Z7793 u110 110),Z478⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z5086 u124 124),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5864 u112 112) u124 124),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3250 127),(R (R Z7094 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4510,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5223,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2670 u36 36),(R (R Z6364 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3501,(R Z7237 u82 82),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3800,(R (R Z7511 u24 24) u88 88),(R Z166 u36 36)⟩,⟨(R Z1021 u88 88),(R Z4797 u124 124),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z1990,(R Z5408 u112 112),Z1990,Z1990⟩,⟨(R Z2907 u88 88),(R Z6763 u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4098 u76 76),(R Z7667 u40 40),(R u79 Z344 79)⟩,⟨(R u91 Z1274 91),(R Z4976 u76 76),(R u91 Z1274 91),(R u91 Z1274 91)⟩,⟨Z2204,(R (R Z5661 u96 96) u124 124),Z2204,Z2204⟩,⟨(R u63 Z3127 63),(R (R Z6951 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z511 u76 76),Z4304,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1452,(R Z5127 u96 96),Z1452,Z1452⟩,⟨(R u113 Z2529 113),Z6019,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3273 63),(R Z7127 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4544 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1786 u36 36),(R Z5261 u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2719 49),(R Z6408 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3589,(R Z7263 u82 82),Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R (R Z7272 u40 40) u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z750 79),(R Z4552 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1796 100),(R (R Z5266 u96 96) u124 124),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2738 113),Z6455,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z179,Z3830,(R (R (R (R Z7518 u24 24) u88 88) u94 94) u110 110),Z179⟩,⟨Z1048,Z4820,Z1048,Z1048⟩,⟨Z2006,Z5416,Z2006,Z2006⟩,⟨(R u49 Z2914 49),(R Z6775 u110 110),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4110 u76 76),(R Z7684 u110 110),(R Z375 u40 40)⟩,⟨Z1290,(R (R Z5004 u76 76) u96 96),Z1290,Z1290⟩,⟨(R u108 Z2219 108),(R (R Z5703 u112 112) u124 124),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3151 127),(R (R Z6958 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u91 (R u79 Z550 79) 91),Z4322,(R u91 (R u79 Z550 79) 91),(R u91 (R u79 Z550 79) 91)⟩,⟨Z1464,(R Z5136 u124 124),Z1464,Z1464⟩,⟨(R u113 Z2534 113),(R (R Z6047 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3318,Z7144,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,(R (R (R Z7316 u24 24) u88 88) u110 110),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4716 u112 112) u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5307 u112 112),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2783,Z6563,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z238 65),Z3874,(R (R (R Z7539 u24 24) u40 40) u88 88),(R u65 Z238 65)⟩,⟨Z1084,(R Z4904 u76 76),Z1084,Z1084⟩,⟨Z2096,(R Z5490 u112 112),Z2096,Z2096⟩,⟨Z2965,Z6819,Z2965,Z2965⟩⟩,⟨⟨(R Z404 u88 88),(R Z4146 u96 96),(R (R Z7719 u94 94) u110 110),(R Z404 u88 88)⟩,⟨Z1306,(R Z5050 u76 76),Z1306,Z1306⟩,⟨(R Z2342 u110 110),(R Z5740 u96 96),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3196,Z6993,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z622 15),(R Z4378 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1504,Z5184,Z1504,Z1504⟩,⟨(R u49 Z2551 49),Z6164,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3395,(R Z7192 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R (R Z7409 u24 24) u88 88),(R u65 Z65 65)⟩,⟨(R u91 Z948 91),(R (R Z4747 u76 76) u112 112),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u38 Z1880 38),Z5335,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u63 Z2815 63),(R Z6648 u40 40),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z284,Z3986,(R (R Z7564 u24 24) u88 88),Z284⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R Z4926 u76 76) u96 96),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨Z2134,(R Z5536 u96 96),Z2134,Z2134⟩,⟨Z3009,Z6861,Z3009,Z3009⟩⟩,⟨⟨(R u65 Z452 65),(R Z4211 u96 96),(R Z7763 u110 110),(R u65 Z452 65)⟩,⟨(R u91 Z1375 91),(R Z5069 u112 112),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u38 Z2362 38),(R Z5834 u112 112),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3233 63),(R (R Z7054 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z689,Z4486,Z689,Z689⟩,⟨Z1520,Z5205,Z1520,Z1520⟩,⟨(R u113 Z2623 113),(R Z6268 u40 40),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3458,(R Z7217 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3761,(R (R Z7498 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z980,(R Z4773 u96 96),Z980,Z980⟩,⟨(R u38 Z1941 38),(R Z5370 u96 96),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6735,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4060 u76 76),Z7631,(R u15 Z315 15)⟩,⟨(R Z1181 u95 95),(R Z4951 u76 76),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u108 Z2166 108),Z5580,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3073,(R (R Z6918 u24 24) u88 88),Z3073,Z3073⟩⟩,⟨⟨Z491,(R Z4271 u96 96),(R (R Z7819 u40 40) u110 110),Z491⟩,⟨Z1408,(R Z5098 u112 112),Z1408,Z1408⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z5871 u112 112) u124 124),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3260 127),Z7106,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z723 u94 94) u110 110),(R Z4527 u96 96),(R (R Z723 u94 94) u110 110),(R (R Z723 u94 94) u110 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5231 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2680,(R (R (R Z6375 u24 24) u40 40) u88 88),Z2680,Z2680⟩,⟨Z3522,(R (R Z7245 u82 82) u94 94),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3617,(R (R Z7279 u82 82) u110 110),(R u65 Z19 65)⟩,⟨(R u15 Z759 15),Z4662,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1800 100),(R Z5290 u124 124),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2745 113),(R Z6495 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3847,(R (R Z7522 u24 24) u88 88),(R Z188 u76 76)⟩,⟨Z1057,(R Z4845 u112 112),Z1057,Z1057⟩,⟨Z2024,(R Z5427 u112 112),Z2024,Z2024⟩,⟨(R u49 Z2927 49),(R (R Z6793 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4118 u76 76),(R Z7694 u94 94),(R (R Z379 u24 24) u40 40)⟩,⟨Z1294,(R (R (R Z5008 u76 76) u96 96) u112 112),Z1294,Z1294⟩,⟨Z2241,(R Z5725 u96 96),Z2241,Z2241⟩,⟨(R u127 Z3162 127),Z6972,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u91 (R u79 Z557 79) 91),Z4342,(R u91 (R u79 Z557 79) 91),(R u91 (R u79 Z557 79) 91)⟩,⟨Z1473,(R (R Z5144 u96 96) u112 112),Z1473,Z1473⟩,⟨(R u113 Z2538 113),(R Z6076 u40 40),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3323,(R Z7156 u40 40),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3675,Z7340,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4732 u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1856 100),Z5311,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2794,(R Z6587 u110 110),Z2794,Z2794⟩⟩,⟨⟨(R u38 Z251 38),Z3880,(R (R Z7545 u24 24) u88 88),(R u38 Z251 38)⟩,⟨Z1094,(R Z4909 u76 76),Z1094,Z1094⟩,⟨Z2109,(R Z5505 u112 112),Z2109,Z2109⟩,⟨Z2978,(R Z6829 u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z414 1),Z4172,(R Z7734 u40 40),(R u1 Z414 1)⟩,⟨Z1318,(R (R Z5054 u76 76) u124 124),Z1318,Z1318⟩,⟨Z2347,(R Z5746 u96 96),Z2347,Z2347⟩,⟨Z3200,(R Z7009 u40 40),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z646 79),Z4404,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1508,(R (R Z5188 u112 112) u124 124),Z1508,Z1508⟩,⟨(R u113 Z2573 113),(R (R Z6192 u82 82) u94 94),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3412,(R (R (R Z7203 u24 24) u82 82) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3724,(R Z7446 u40 40),(R Z87 u82 82)⟩,⟨(R u91 Z952 91),Z4751,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1912,Z5339,Z1912,Z1912⟩,⟨(R u127 Z2837 127),(R Z6695 u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z294,(R Z4006 u96 96),Z7577,Z294⟩,⟨(R Z1150 u24 24),(R Z4934 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2142,(R (R Z5540 u96 96) u124 124),Z2142,Z2142⟩,⟨(R Z3014 u124 124),(R Z6870 u110 110),(R Z3014 u124 124),(R Z3014 u124 124)⟩⟩,⟨⟨Z463,(R Z4237 u112 112),Z7767,Z463⟩,⟨(R u91 Z1382 91),Z5074,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u38 Z2366 38),(R (R Z5848 u112 112) u124 124),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3238 63),(R (R Z7085 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z693,Z4496,Z693,Z693⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5210,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2634 113),(R (R Z6296 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3467,(R Z7224 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z146,Z3765,(R (R Z7503 u24 24) u88 88),Z146⟩,⟨Z990,(R Z4782 u124 124),Z990,Z990⟩,⟨(R (R u38 Z1945 38) u40 40),(R Z5393 u112 112),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨Z2886,(R Z6751 u82 82),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z328 79),(R Z4074 u76 76),(R Z7640 u94 94),(R u79 Z328 79)⟩,⟨(R u91 Z1262 91),(R (R Z4964 u76 76) u124 124),(R u91 Z1262 91),(R u91 Z1262 91)⟩,⟨(R u108 Z2176 108),(R Z5584 u124 124),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R Z3092 u44 44),Z6938,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z503,Z4286,(R Z7838 u110 110),Z503⟩,⟨Z1412,(R Z5104 u96 96),Z1412,Z1412⟩,⟨(R u49 Z2509 49),(R Z5963 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),(R Z7114 u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4534 u96 96),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1729 38),(R Z5247 u96 96),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u100 Z2689 100),(R (R (R Z6387 u24 24) u88 88) u110 110),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3536,(R (R Z7250 u40 40) u82 82),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3632,(R Z7290 u82 82),(R u65 Z23 65)⟩,⟨(R u15 Z763 15),Z4684,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1810,(R Z5294 u112 112),Z1810,Z1810⟩,⟨(R u38 Z2761 38),Z6535,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u1 Z213 1),Z3858,(R (R (R Z7527 u24 24) u88 88) u110 110),(R u1 Z213 1)⟩,⟨Z1071,(R (R Z4855 u96 96) u112 112),Z1071,Z1071⟩,⟨Z2029,(R Z5452 u124 124),Z2029,Z2029⟩,⟨(R u113 Z2946 113),(R (R (R Z6799 u24 24) u40 40) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z390,Z4123,(R (R Z7701 u94 94) u110 110),Z390⟩,⟨Z1298,(R (R Z5032 u76 76) u112 112),Z1298,Z1298⟩,⟨Z2300,(R Z5731 u96 96),Z2300,Z2300⟩,⟨(R u127 Z3166 127),Z6979,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z579,(R Z4356 u112 112),Z579,Z579⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5168 u112 112),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u49 Z2543 49),(R Z6103 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3328,Z7171,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3682,(R Z7392 u110 110),(R u1 Z40 1)⟩,⟨Z885,(R Z4736 u76 76),Z885,Z885⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z5323 u112 112),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R Z2802 u102 102),(R Z6604 u40 40),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u38 Z263 38),Z3886,(R (R (R Z7550 u24 24) u40 40) u88 88),(R u38 Z263 38)⟩,⟨(R Z1100 u24 24),(R (R Z4917 u76 76) u112 112),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2119,Z5525,Z2119,Z2119⟩,⟨Z2984,Z6840,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z434 65),(R Z4182 u124 124),(R Z7741 u40 40),(R u65 Z434 65)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5058,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2352,(R (R Z5750 u96 96) u124 124),Z2352,Z2352⟩,⟨Z3214,(R Z7031 u110 110),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z657 79),(R Z4414 u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1512,(R Z5192 u124 124),Z1512,Z1512⟩,⟨(R u49 Z2596 49),(R (R Z6207 u40 40) u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3420,(R (R (R (R Z7208 u24 24) u40 40) u82 82) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3739,(R (R Z7470 u40 40) u110 110),(R u1 Z104 1)⟩,⟨(R u91 Z963 91),Z4761,(R u91 Z963 91),(R u91 Z963 91)⟩,⟨(R Z1922 u102 102),(R Z5359 u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2847 127),Z6715,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4034 u112 112),Z7588,(R Z298 u102 102)⟩,⟨Z1155,(R Z4938 u76 76),Z1155,Z1155⟩,⟨Z2146,Z5567,Z2146,Z2146⟩,⟨(R u63 Z3019 63),Z6889,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z472,Z4242,(R (R Z7778 u40 40) u110 110),Z472⟩,⟨(R (R u91 Z1389 91) u95 95),Z5081,(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5853 u112 112),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3247 63),(R (R Z7089 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z697,Z4504,Z697,Z697⟩,⟨(R Z1630 u24 24),(R Z5218 u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2647,(R (R (R Z6359 u24 24) u88 88) u94 94),Z2647,Z2647⟩,⟨Z3495,(R (R Z7231 u40 40) u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z158,Z3793,(R (R (R Z7508 u24 24) u88 88) u110 110),Z158⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4788 u96 96),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R (R u38 Z1950 38) u40 40),Z5400,(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨Z2899,(R (R Z6757 u40 40) u82 82),Z2899,Z2899⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4079 u76 76) u96 96),Z7649,(R u79 Z340 79)⟩,⟨Z1268,(R Z4971 u76 76),Z1268,Z1268⟩,⟨(R Z2187 u110 110),(R Z5656 u96 96),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R Z3096 u44 44),(R (R (R Z6948 u24 24) u88 88) u94 94),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4298 u112 112),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u91 Z1422 91),Z5112,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u113 Z2526 113),(R Z6003 u40 40),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3270 63),(R (R Z7121 u40 40) u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4539 u96 96) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1763 u102 102),(R Z5256 u124 124),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2706 49),(R (R Z6395 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3559,(R Z7256 u82 82),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,(R (R Z7308 u24 24) u88 88),(R u65 Z27 65)⟩,⟨(R u15 Z767 15),Z4708,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u100 Z1847 100),Z5302,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u38 Z2769 38),(R Z6544 u40 40),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u65 Z227 65),Z3863,(R (R (R Z7532 u24 24) u40 40) u88 88),(R u65 Z227 65)⟩,⟨Z1076,(R Z4879 u112 112),Z1076,Z1076⟩,⟨(R u100 Z2075 100),(R Z5461 u96 96),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u113 Z2955 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z400 u88 88),Z4134,(R Z7711 u94 94),(R Z400 u88 88)⟩,⟨Z1302,(R Z5039 u76 76),Z1302,Z1302⟩,⟨Z2338,(R (R Z5736 u96 96) u124 124),Z2338,Z2338⟩,⟨Z3186,(R (R Z6985 u40 40) u94 94),Z3186,Z3186⟩⟩,⟨⟨(R Z590 u44 44),Z4366,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1499 u95 95),Z5175,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2547 49),Z6131,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3359,(R (R Z7181 u40 40) u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3699,(R (R Z7402 u24 24) u88 88),(R u1 Z44 1)⟩,⟨Z889,(R Z4743 u76 76),Z889,Z889⟩,⟨(R u100 Z1867 100),(R Z5329 u96 96),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2806,(R Z6632 u40 40),Z2806,Z2806⟩⟩,⟨⟨Z268,Z3970,(R (R Z7556 u24 24) u88 88),Z268⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R Z4921 u76 76),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2128,(R Z5530 u124 124),Z2128,Z2128⟩,⟨Z2997,Z6847,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z446 65),Z4190,(R (R Z7750 u40 40) u110 110),(R u65 Z446 65)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5065,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2358,(R Z5824 u112 112),Z2358,Z2358⟩,⟨(R (R Z3227 u94 94) u110 110),(R Z7044 u82 82),(R (R Z3227 u94 94) u110 110),(R (R Z3227 u94 94) u110 110)⟩⟩,⟨⟨Z669,(R Z4470 u96 96),Z669,Z669⟩,⟨Z1516,(R Z5197 u96 96),Z1516,Z1516⟩,⟨(R u49 Z2609 49),(R Z6228 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3445,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,(R (R (R Z7490 u24 24) u88 88) u94 94),(R u65 Z118 65)⟩,⟨Z973,Z4768,Z973,Z973⟩,⟨(R u38 Z1931 38),(R Z5365 u96 96),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2855,Z6723,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z305 15),(R Z4044 u124 124),(R Z7601 u110 110),(R u15 Z305 15)⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z4945 u76 76),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2156,Z5571,Z2156,Z2156⟩,⟨(R u127 (R u91 Z3057 91) 127),(R Z6907 u82 82),(R u127 (R u91 Z3057 91) 127),(R u127 (R u91 Z3057 91) 127)⟩⟩,⟨⟨Z482,Z4258,(R (R Z7799 u40 40) u110 110),Z482⟩,⟨Z1394,Z5087,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5865 u112 112),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3251 127),(R Z7096 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z719 u110 110),Z4512,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5224 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2671 u36 36),(R (R Z6367 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3505,(R (R Z7238 u82 82) u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3823,(R (R (R Z7512 u24 24) u88 88) u94 94),(R Z167 u36 36)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4798,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R Z1998 u40 40),(R Z5412 u112 112),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2908 u88 88),(R (R Z6765 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4100 u76 76),(R (R Z7669 u40 40) u110 110),(R u79 Z346 79)⟩,⟨(R u91 Z1277 91),(R (R Z4977 u76 76) u124 124),(R u91 Z1277 91),(R u91 Z1277 91)⟩,⟨(R Z2212 u44 44),(R Z5662 u96 96),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3128 63),(R (R (R Z6952 u24 24) u40 40) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z512,(R Z4306 u124 124),Z512,Z512⟩,⟨Z1454,Z5130,Z1454,Z1454⟩,⟨(R u113 Z2530 113),Z6023,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3274 63),Z7129,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4545 u96 96) u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1787 u36 36),(R Z5262 u96 96),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2727 113),Z6411,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3591,(R Z7264 u82 82),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3614,(R (R (R Z7274 u40 40) u82 82) u110 110),(R u1 Z9 1)⟩,⟨(R u79 Z751 79),Z4628,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1797 100),(R Z5267 u96 96),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2739 113),(R Z6467 u40 40),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u100 Z180 100),Z3831,(R (R (R Z7519 u24 24) u88 88) u94 94),(R u100 Z180 100)⟩,⟨Z1051,(R Z4822 u112 112),Z1051,Z1051⟩,⟨Z2007,(R Z5417 u124 124),Z2007,Z2007⟩,⟨(R u49 Z2917 49),Z6776,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4112 u76 76),(R Z7689 u94 94),(R (R Z376 u24 24) u40 40)⟩,⟨Z1291,(R (R Z5005 u76 76) u96 96),Z1291,Z1291⟩,⟨(R u108 Z2223 108),(R Z5704 u112 112),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3152 127),(R Z6960 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4326 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1465,Z5137,Z1465,Z1465⟩,⟨(R u113 Z2535 113),(R (R Z6048 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3319,(R Z7148 u110 110),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3661,(R (R Z7317 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4718 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z5308 u112 112) u124 124),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2788,Z6564,Z2788,Z2788⟩⟩,⟨⟨(R u65 Z239 65),Z3875,(R (R (R Z7542 u24 24) u88 88) u110 110),(R u65 Z239 65)⟩,⟨Z1085,(R Z4905 u76 76),Z1085,Z1085⟩,⟨Z2104,(R Z5492 u124 124),Z2104,Z2104⟩,⟨Z2968,(R Z6822 u40 40),Z2968,Z2968⟩⟩,⟨⟨(R Z405 u88 88),(R Z4148 u96 96),(R (R Z7727 u94 94) u110 110),(R Z405 u88 88)⟩,⟨Z1307,(R (R Z5051 u76 76) u112 112),Z1307,Z1307⟩,⟨(R Z2343 u110 110),(R (R Z5743 u96 96) u112 112),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3197,(R Z6994 u40 40),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z634 15),(R Z4379 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1505,(R Z5185 u124 124),Z1505,Z1505⟩,⟨(R u113 Z2568 113),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3397,(R (R Z7195 u40 40) u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,(R (R Z7410 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z949,(R Z4748 u76 76),Z949,Z949⟩,⟨Z1885,(R Z5336 u112 112),Z1885,Z1885⟩,⟨(R u63 Z2820 63),(R Z6652 u40 40),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z285,Z3990,(R (R Z7565 u24 24) u88 88),Z285⟩,⟨Z1129,(R Z4929 u76 76),Z1129,Z1129⟩,⟨Z2135,(R Z5537 u96 96),Z2135,Z2135⟩,⟨Z3010,(R (R Z6865 u40 40) u110 110),Z3010,Z3010⟩⟩,⟨⟨Z455,(R Z4212 u96 96),(R Z7764 u110 110),Z455⟩,⟨(R u91 Z1376 91),Z5070,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u38 Z2363 38),(R Z5843 u112 112),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3234 63),(R (R Z7082 u24 24) u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z690,Z4490,Z690,Z690⟩,⟨Z1525,(R Z5206 u124 124),Z1525,Z1525⟩,⟨(R u113 Z2624 113),(R Z6280 u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3460,(R Z7218 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3762,(R (R Z7499 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z984,Z4776,Z984,Z984⟩,⟨(R u38 Z1942 38),(R (R Z5371 u96 96) u124 124),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6747,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4062 u76 76),(R Z7633 u94 94),(R u15 Z317 15)⟩,⟨Z1235,(R Z4952 u76 76),Z1235,Z1235⟩,⟨Z2170,(R Z5581 u112 112),Z2170,Z2170⟩,⟨Z3080,Z6929,Z3080,Z3080⟩⟩,⟨⟨Z492,(R Z4272 u96 96),(R (R Z7827 u40 40) u110 110),Z492⟩,⟨Z1409,(R Z5100 u124 124),Z1409,Z1409⟩,⟨(R Z2477 u44 44),(R Z5872 u124 124),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7107 u94 94),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4528 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5232,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2683 100),(R (R (R Z6376 u24 24) u40 40) u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3527,(R (R Z7247 u82 82) u94 94),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,(R (R Z7287 u82 82) u110 110),(R u65 Z20 65)⟩,⟨(R u15 Z760 15),Z4676,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u100 Z1801 100),Z5291,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2750,(R (R Z6508 u40 40) u94 94),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z200 1),Z3848,(R (R Z7523 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z1058,Z4848,Z1058,Z1058⟩,⟨Z2025,(R Z5429 u124 124),Z2025,Z2025⟩,⟨(R u49 Z2932 49),(R (R Z6794 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z380,(R Z4120 u76 76),(R Z7695 u94 94),Z380⟩,⟨Z1295,(R (R Z5009 u76 76) u96 96),Z1295,Z1295⟩,⟨(R u108 (R u100 Z2270 100) 108),(R (R Z5728 u96 96) u112 112),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u127 Z3163 127),(R Z6975 u40 40),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z567,Z4348,Z567,Z567⟩,⟨Z1490,(R Z5145 u96 96),Z1490,Z1490⟩,⟨(R u113 Z2540 113),(R Z6087 u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3324,(R Z7157 u40 40),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3677,(R Z7343 u94 94),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4733 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u100 Z1857 100),(R Z5312 u124 124),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2797,Z6595,Z2797,Z2797⟩⟩,⟨⟨(R u38 Z260 38),Z3881,(R (R (R Z7546 u24 24) u40 40) u88 88),(R u38 Z260 38)⟩,⟨Z1095,(R (R Z4910 u76 76) u96 96),Z1095,Z1095⟩,⟨Z2110,(R Z5508 u124 124),Z2110,Z2110⟩,⟨Z2979,(R (R Z6832 u40 40) u94 94),Z2979,Z2979⟩⟩,⟨⟨(R u1 Z415 1),(R Z4174 u112 112),(R Z7737 u110 110),(R u1 Z415 1)⟩,⟨Z1324,(R Z5055 u76 76),Z1324,Z1324⟩,⟨Z2349,(R (R Z5747 u96 96) u112 112),Z2349,Z2349⟩,⟨Z3201,(R Z7012 u110 110),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z647 79),(R Z4406 u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1509,(R Z5189 u112 112),Z1509,Z1509⟩,⟨(R u113 Z2575 113),(R Z6195 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3413,(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z88,Z3733,(R Z7449 u110 110),Z88⟩,⟨(R u91 Z960 91),Z4754,(R u91 Z960 91),(R u91 Z960 91)⟩,⟨(R Z1918 u102 102),(R Z5352 u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2840 127),Z6703,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4008 u96 96),(R Z7578 u94 94),(R Z295 u102 102)⟩,⟨(R Z1151 u24 24),(R (R Z4935 u76 76) u124 124),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2143,(R Z5541 u96 96),Z2143,Z2143⟩,⟨(R Z3015 u124 124),(R Z6878 u110 110),(R Z3015 u124 124),(R Z3015 u124 124)⟩⟩,⟨⟨Z466,(R Z4238 u112 112),Z7768,Z466⟩,⟨(R u91 Z1383 91),Z5076,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2367,(R Z5849 u112 112),Z2367,Z2367⟩,⟨(R u63 Z3241 63),(R (R Z7086 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z694,(R Z4498 u112 112),Z694,Z694⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5211 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2635 113),Z6344,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3488,(R Z7226 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z147,Z3767,(R (R Z7504 u24 24) u88 88),Z147⟩,⟨Z1004,Z4783,Z1004,Z1004⟩,⟨(R (R u38 Z1946 38) u40 40),(R Z5395 u124 124),(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨Z2888,(R Z6752 u82 82),Z2888,Z2888⟩⟩,⟨⟨(R u79 Z331 79),(R Z4076 u76 76),(R Z7642 u94 94),(R u79 Z331 79)⟩,⟨(R u91 Z1264 91),(R Z4965 u76 76),(R u91 Z1264 91),(R u91 Z1264 91)⟩,⟨(R u108 Z2177 108),Z5585,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3093,(R Z6942 u110 110),Z3093,Z3093⟩⟩,⟨⟨Z504,Z4290,(R Z7849 u110 110),Z504⟩,⟨Z1413,Z5108,Z1413,Z1413⟩,⟨(R u49 Z2511 49),(R (R Z5975 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3267 63),Z7117,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4536 u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1736 u36 36),Z5250,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2692 100),(R (R (R Z6388 u24 24) u88 88) u110 110),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3542,(R (R Z7253 u82 82) u110 110),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3633,(R Z7291 u82 82),(R u65 Z24 65)⟩,⟨(R u15 Z764 15),Z4692,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1817,(R Z5296 u124 124),Z1817,Z1817⟩,⟨(R u38 Z2765 38),Z6539,(R u38 Z2765 38),(R u38 Z2765 38)⟩⟩,⟨⟨(R u65 Z221 65),Z3859,(R (R Z7528 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z1072,(R Z4856 u96 96),Z1072,Z1072⟩,⟨(R u100 Z2062 100),(R Z5456 u96 96),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u113 Z2947 113),(R (R (R Z6802 u24 24) u88 88) u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z392,Z4126,(R (R Z7705 u40 40) u94 94),Z392⟩,⟨Z1299,(R (R Z5034 u76 76) u124 124),Z1299,Z1299⟩,⟨Z2317,(R Z5732 u96 96),Z2317,Z2317⟩,⟨Z3175,Z6981,Z3175,Z3175⟩⟩,⟨⟨(R Z587 u44 44),Z4358,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5170 u124 124),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u49 Z2544 49),(R (R Z6115 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3351,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3684,(R (R Z7399 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z886,(R Z4737 u76 76),Z886,Z886⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5325 u124 124),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R Z2803 u102 102),(R Z6615 u110 110),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u38 Z265 38),(R Z3898 u76 76),(R (R (R Z7551 u24 24) u40 40) u88 88),(R u38 Z265 38)⟩,⟨(R Z1102 u24 24),(R Z4918 u76 76),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2121,Z5527,Z2121,Z2121⟩,⟨Z2987,(R Z6841 u40 40),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z437 65),(R Z4184 u124 124),(R Z7744 u110 110),(R u65 Z437 65)⟩,⟨(R Z1337 u94 94),Z5059,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u38 Z2353 38),(R Z5751 u96 96),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R Z3224 u110 110),(R Z7032 u110 110),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4416 u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1513,Z5193,Z1513,Z1513⟩,⟨(R u49 Z2597 49),(R (R Z6219 u82 82) u110 110),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3434,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3742,(R Z7472 u40 40),(R u65 Z115 65)⟩,⟨Z966,(R Z4764 u112 112),Z966,Z966⟩,⟨Z1923,Z5360,Z1923,Z1923⟩,⟨(R u127 Z2849 127),(R (R Z6717 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4036 u112 112),(R Z7590 u40 40),(R Z299 u102 102)⟩,⟨Z1167,(R Z4940 u76 76),Z1167,Z1167⟩,⟨Z2153,(R Z5568 u112 112),Z2153,Z2153⟩,⟨(R u63 Z3023 63),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z473,(R Z4246 u124 124),(R Z7780 u40 40),Z473⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z5084 u112 112),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5857 u112 112),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3248 127),(R (R (R Z7091 u24 24) u88 88) u110 110),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z702,(R Z4506 u124 124),Z702,Z702⟩,⟨(R Z1631 u24 24),(R Z5220 u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2658,(R (R (R Z6360 u24 24) u88 88) u94 94),Z2658,Z2658⟩,⟨Z3496,(R (R Z7234 u82 82) u110 110),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3794,(R (R Z7509 u24 24) u88 88),(R Z164 u36 36)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4792,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z1977,Z5402,Z1977,Z1977⟩,⟨Z2902,(R (R Z6760 u82 82) u110 110),Z2902,Z2902⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4080 u76 76) u96 96),Z7651,(R u79 Z341 79)⟩,⟨Z1271,(R Z4972 u76 76),Z1271,Z1271⟩,⟨Z2189,(R (R Z5659 u96 96) u112 112),Z2189,Z2189⟩,⟨(R Z3097 u44 44),(R (R Z6949 u24 24) u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z508 u76 76),(R Z4300 u112 112),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),(R Z5113 u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,⟨(R u113 Z2527 113),(R Z6004 u40 40),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3271 63),(R Z7122 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4540 u96 96) u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1765,Z5257,Z1765,Z1765⟩,⟨(R u49 Z2707 49),(R (R Z6396 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3560,(R Z7257 u82 82),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3642,(R (R (R Z7309 u24 24) u88 88) u94 94),(R u65 Z28 65)⟩,⟨(R u15 Z768 15),(R Z4710 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5303 u112 112),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u38 Z2770 38),Z6547,(R u38 Z2770 38),(R u38 Z2770 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3864,(R (R (R Z7535 u24 24) u88 88) u110 110),(R u65 Z232 65)⟩,⟨Z1081,(R Z4894 u112 112),Z1081,Z1081⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R Z5462 u96 96) u124 124),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u113 Z2956 113),(R Z6814 u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z401,Z4136,(R (R (R Z7714 u40 40) u94 94) u110 110),Z401⟩,⟨Z1303,(R (R Z5040 u76 76) u124 124),Z1303,Z1303⟩,⟨Z2339,(R Z5737 u96 96),Z2339,Z2339⟩,⟨Z3190,(R (R Z6988 u94 94) u110 110),Z3190,Z3190⟩⟩,⟨⟨(R Z591 u44 44),Z4368,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1501,Z5177,Z1501,Z1501⟩,⟨(R u49 Z2548 49),(R Z6143 u40 40),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3372,(R (R Z7184 u82 82) u110 110),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3703,(R (R (R Z7404 u24 24) u40 40) u88 88),(R u1 Z45 1)⟩,⟨Z917,(R Z4744 u76 76),Z917,Z917⟩,⟨Z1871,Z5332,Z1871,Z1871⟩,⟨(R u63 Z2808 63),(R (R Z6639 u40 40) u110 110),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z275,(R Z3974 u76 76),(R (R (R Z7561 u24 24) u88 88) u110 110),Z275⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4922 u76 76),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2130,Z5531,Z2130,Z2130⟩,⟨Z2998,Z6853,Z2998,Z2998⟩⟩,⟨⟨(R u65 Z447 65),Z4194,(R Z7752 u40 40),(R u65 Z447 65)⟩,⟨(R u91 Z1369 91),Z5066,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u38 Z2359 38),(R Z5828 u112 112),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R (R Z3228 u94 94) u110 110),(R (R Z7046 u40 40) u82 82),(R (R Z3228 u94 94) u110 110),(R (R Z3228 u94 94) u110 110)⟩⟩,⟨⟨Z671,(R Z4472 u96 96),Z671,Z671⟩,⟨Z1517,Z5200,Z1517,Z1517⟩,⟨(R u49 Z2610 49),Z6255,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3451,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3758,(R (R Z7491 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z974,Z4769,Z974,Z974⟩,⟨(R u38 Z1932 38),(R Z5366 u96 96),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2859,Z6728,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z308 15),Z4046,Z7604,(R u15 Z308 15)⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z4948 u76 76) u112 112),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R Z2159 u44 44),(R Z5573 u112 112),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3061 127),(R Z6909 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z483,Z4266,(R Z7801 u40 40),Z483⟩,⟨Z1405,Z5088,Z1405,Z1405⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5868 u124 124),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3253 127),Z7097,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),(R Z4522 u96 96),(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5227,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2672 u36 36),(R (R Z6371 u24 24) u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3506,(R (R Z7240 u82 82) u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z173,Z3826,(R (R (R Z7513 u24 24) u88 88) u94 94),Z173⟩,⟨Z1023,(R Z4802 u96 96),Z1023,Z1023⟩,⟨(R Z2001 u40 40),(R (R Z5413 u112 112) u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2909 u88 88),Z6767,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨Z349,(R Z4104 u76 76),(R Z7670 u40 40),Z349⟩,⟨Z1286,(R Z4978 u76 76),Z1286,Z1286⟩,⟨(R Z2214 u44 44),Z5686,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3136 63),(R (R (R Z6955 u24 24) u88 88) u110 110),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4308 u124 124),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1455,Z5131,Z1455,Z1455⟩,⟨(R u113 Z2531 113),Z6024,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3292 127),(R Z7133 u110 110),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4546 u96 96) u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1788 u36 36),(R Z5263 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2731 113),(R Z6435 u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3595,(R (R Z7265 u40 40) u82 82),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3615,(R (R Z7275 u40 40) u82 82),(R u1 Z12 1)⟩,⟨(R (R u79 Z757 79) u95 95),(R Z4636 u112 112),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u100 Z1798 100),Z5285,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2743 113),(R Z6479 u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3832,(R (R (R Z7520 u24 24) u88 88) u94 94),(R u100 Z183 100)⟩,⟨Z1052,(R Z4824 u124 124),Z1052,Z1052⟩,⟨Z2013,(R Z5420 u96 96),Z2013,Z2013⟩,⟨(R u49 Z2920 49),(R (R Z6779 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4114 u76 76) u124 124),(R (R Z7690 u40 40) u94 94),(R (R Z377 u24 24) u40 40)⟩,⟨Z1292,(R (R Z5006 u76 76) u96 96),Z1292,Z1292⟩,⟨(R u108 Z2224 108),Z5706,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3153 127),Z6970,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u91 (R u79 Z555 79) 91),(R Z4328 u96 96),(R u91 (R u79 Z555 79) 91),(R u91 (R u79 Z555 79) 91)⟩,⟨Z1470,(R Z5140 u96 96),Z1470,Z1470⟩,⟨(R u113 Z2536 113),Z6063,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3320,Z7150,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3670,(R (R Z7319 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4720 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1854 100),(R Z5309 u112 112),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2790,(R Z6575 u40 40),Z2790,Z2790⟩⟩,⟨⟨Z244,Z3878,(R (R Z7543 u24 24) u88 88),Z244⟩,⟨Z1086,(R Z4906 u76 76),Z1086,Z1086⟩,⟨Z2105,(R Z5503 u112 112),Z2105,Z2105⟩,⟨Z2972,(R Z6825 u110 110),Z2972,Z2972⟩⟩,⟨⟨Z406,Z4160,(R (R Z7728 u94 94) u110 110),Z406⟩,⟨Z1308,(R (R (R Z5052 u76 76) u112 112) u124 124),Z1308,Z1308⟩,⟨(R Z2344 u110 110),(R Z5744 u96 96),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3198,(R Z6997 u110 110),Z3198,Z3198⟩⟩,⟨⟨Z643,(R Z4380 u96 96),Z643,Z643⟩,⟨Z1506,Z5186,Z1506,Z1506⟩,⟨(R u113 Z2569 113),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3399,(R (R Z7198 u82 82) u110 110),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3721,(R (R Z7437 u40 40) u94 94),(R u65 Z68 65)⟩,⟨Z950,(R (R Z4749 u76 76) u124 124),Z950,Z950⟩,⟨Z1897,Z5337,Z1897,Z1897⟩,⟨(R u63 Z2826 63),Z6668,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z287,Z3994,(R (R Z7566 u24 24) u88 88),Z287⟩,⟨Z1141,(R Z4930 u76 76),Z1141,Z1141⟩,⟨Z2136,(R (R Z5538 u96 96) u112 112),Z2136,Z2136⟩,⟨(R Z3012 u124 124),(R Z6866 u40 40),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z459,Z4221,(R Z7765 u110 110),Z459⟩,⟨(R u91 Z1377 91),(R Z5071 u124 124),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2364,Z5846,Z2364,Z2364⟩,⟨(R u63 Z3235 63),(R (R Z7083 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z691,Z4492,Z691,Z691⟩,⟨Z1526,Z5207,Z1526,Z1526⟩,⟨(R u113 Z2632 113),Z6288,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3464,(R (R Z7220 u40 40) u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z139,Z3763,(R (R (R Z7501 u24 24) u88 88) u94 94),Z139⟩,⟨Z985,Z4777,Z985,Z985⟩,⟨(R u38 Z1943 38),(R Z5372 u96 96),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6748 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4064 u76 76),(R (R Z7636 u40 40) u94 94),(R u15 Z318 15)⟩,⟨(R Z1259 u27 27),(R (R Z4955 u76 76) u96 96),(R Z1259 u27 27),(R Z1259 u27 27)⟩,⟨Z2171,(R (R Z5582 u112 112) u124 124),Z2171,Z2171⟩,⟨Z3082,(R (R Z6932 u24 24) u88 88),Z3082,Z3082⟩⟩,⟨⟨Z495,Z4282,(R (R Z7828 u40 40) u110 110),Z495⟩,⟨Z1410,Z5101,Z1410,Z1410⟩,⟨(R Z2478 u40 40),Z5955,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3264,Z7108,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z727 15),(R Z4530 u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5233 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2685 100),(R (R Z6379 u24 24) u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3528,(R Z7248 u82 82),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R (R Z7288 u82 82) u110 110),(R u65 Z21 65)⟩,⟨(R u15 Z761 15),(R Z4678 u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1808,Z5292,Z1808,Z1808⟩,⟨Z2753,(R (R Z6519 u94 94) u110 110),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z201 1),Z3849,(R (R (R Z7524 u24 24) u40 40) u88 88),(R u1 Z201 1)⟩,⟨Z1063,(R Z4852 u96 96),Z1063,Z1063⟩,⟨Z2027,Z5430,Z2027,Z2027⟩,⟨(R u113 Z2940 113),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z383,Z4121,(R Z7696 u94 94),Z383⟩,⟨Z1296,(R (R (R Z5010 u76 76) u96 96) u124 124),Z1296,Z1296⟩,⟨(R (R (R u108 (R Z2291 u76 76) 108) u112 112) u124 124),(R Z5729 u96 96),(R (R (R u108 (R Z2291 u76 76) 108) u112 112) u124 124),(R (R (R u108 (R Z2291 u76 76) 108) u112 112) u124 124)⟩,⟨(R u127 Z3164 127),Z6976,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z573,Z4350,Z573,Z573⟩,⟨Z1492,(R (R Z5146 u96 96) u124 124),Z1492,Z1492⟩,⟨Z2541,Z6095,Z2541,Z2541⟩,⟨Z3325,(R Z7167 u110 110),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3679,(R Z7350 u94 94),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4734 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5313,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R Z2800 u102 102),Z6596,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z261,Z3883,(R (R (R (R Z7548 u24 24) u40 40) u88 88) u110 110),Z261⟩,⟨Z1096,(R Z4913 u76 76),Z1096,Z1096⟩,⟨Z2115,(R Z5521 u96 96),Z2115,Z2115⟩,⟨Z2981,(R (R Z6835 u94 94) u110 110),Z2981,Z2981⟩⟩,⟨⟨(R u1 Z426 1),(R Z4176 u112 112),Z7739,(R u1 Z426 1)⟩,⟨Z1330,(R (R Z5056 u76 76) u124 124),Z1330,Z1330⟩,⟨(R u38 Z2350 38),(R (R (R Z5748 u96 96) u112 112) u124 124),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3203,Z7014,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z648 79),(R Z4408 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1510,(R Z5190 u124 124),Z1510,Z1510⟩,⟨(R Z2593 u82 82),(R Z6203 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3417,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3735,Z7451,(R u1 Z91 1)⟩,⟨(R u91 Z961 91),Z4756,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1919 u102 102),Z5355,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2841 127),Z6712,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z296 u102 102),Z4026,(R Z7580 u94 94),(R Z296 u102 102)⟩,⟨(R Z1153 u24 24),(R Z4936 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2144,(R Z5562 u112 112),Z2144,Z2144⟩,⟨(R Z3017 u124 124),(R Z6880 u110 110),(R Z3017 u124 124),(R Z3017 u124 124)⟩⟩,⟨⟨Z470,(R Z4239 u112 112),(R Z7769 u40 40),Z470⟩,⟨(R u91 Z1387 91),(R Z5077 u96 96),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u38 Z2368 38),(R Z5850 u124 124),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3242 63),(R (R Z7087 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z695,(R Z4500 u112 112),Z695,Z695⟩,⟨(R Z1628 u24 24),Z5214,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2636 113),(R (R Z6352 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3489,(R (R Z7227 u82 82) u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z152,Z3773,(R (R (R Z7505 u24 24) u40 40) u88 88),Z152⟩,⟨Z1005,Z4785,Z1005,Z1005⟩,⟨(R (R u38 Z1947 38) u40 40),Z5396,(R (R u38 Z1947 38) u40 40),(R (R u38 Z1947 38) u40 40)⟩,⟨Z2896,(R (R Z6753 u82 82) u94 94),Z2896,Z2896⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4077 u76 76) u96 96),(R Z7645 u40 40),(R u79 Z334 79)⟩,⟨(R u91 Z1265 91),(R Z4967 u76 76),(R u91 Z1265 91),(R u91 Z1265 91)⟩,⟨(R u108 Z2178 108),(R Z5586 u124 124),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3094 u44 44),(R (R Z6946 u24 24) u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z505,Z4294,Z505,Z505⟩,⟨Z1414,Z5110,Z1414,Z1414⟩,⟨(R u49 Z2524 49),Z5983,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3268 63),(R Z7119 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4537 u96 96) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1752 100),Z5251,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2695 u124 124),(R (R Z6391 u24 24) u88 88),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3553,(R Z7254 u82 82),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,(R (R Z7293 u24 24) u88 88),(R u65 Z25 65)⟩,⟨(R u15 Z765 15),(R Z4696 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1845 100),Z5297,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u38 Z2767 38),Z6540,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u65 Z225 65),Z3860,(R (R Z7529 u24 24) u88 88),(R u65 Z225 65)⟩,⟨Z1074,(R (R Z4857 u96 96) u124 124),Z1074,Z1074⟩,⟨(R u100 Z2063 100),(R Z5457 u96 96),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u113 Z2952 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z394,Z4130,(R (R Z7708 u94 94) u110 110),Z394⟩,⟨Z1300,(R Z5035 u76 76),Z1300,Z1300⟩,⟨Z2318,(R (R Z5734 u96 96) u112 112),Z2318,Z2318⟩,⟨Z3177,(R Z6982 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R Z588 u44 44),(R Z4362 u124 124),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5173,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u49 Z2545 49),(R (R Z6116 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3352,(R Z7176 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3686,(R (R (R Z7400 u24 24) u88 88) u94 94),(R u1 Z42 1)⟩,⟨Z887,(R Z4739 u76 76),Z887,Z887⟩,⟨(R u100 Z1863 100),Z5326,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R Z2804 u102 102),Z6623,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u38 Z266 38),Z3911,(R (R (R Z7553 u24 24) u88 88) u110 110),(R u38 Z266 38)⟩,⟨Z1112,(R (R Z4919 u76 76) u124 124),Z1112,Z1112⟩,⟨Z2122,(R Z5528 u112 112),Z2122,Z2122⟩,⟨Z2989,(R Z6844 u110 110),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z440 65),Z4186,Z7746,(R u65 Z440 65)⟩,⟨(R Z1338 u82 82),Z5061,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u38 Z2356 38),(R (R Z5752 u96 96) u124 124),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R Z3225 u94 94),(R (R (R Z7039 u24 24) u82 82) u88 88),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z659 79),Z4418,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1514,Z5194,Z1514,Z1514⟩,⟨(R u49 Z2598 49),(R (R Z6220 u82 82) u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3436,(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3746,(R Z7484 u110 110),(R u65 Z116 65)⟩,⟨Z970,Z4765,Z970,Z970⟩,⟨(R u38 Z1929 38),(R Z5361 u124 124),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2850 127),Z6719,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z300,Z4038,(R Z7593 u110 110),Z300⟩,⟨Z1168,(R (R Z4941 u76 76) u96 96),Z1168,Z1168⟩,⟨Z2154,Z5569,Z2154,Z2154⟩,⟨(R u63 Z3024 63),(R Z6905 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z475,Z4250,(R Z7792 u110 110),Z475⟩,⟨(R (R u91 Z1392 91) u95 95),Z5085,(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5863 u112 112),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3249 127),(R (R Z7093 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z708,(R Z4508 u124 124),Z708,Z708⟩,⟨Z1659,Z5221,Z1659,Z1659⟩,⟨Z2665,(R (R Z6363 u24 24) u88 88),Z2665,Z2665⟩,⟨Z3498,(R Z7235 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3799,(R (R Z7510 u24 24) u88 88),(R Z165 u36 36)⟩,⟨(R Z1020 u82 82),(R Z4795 u112 112),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z1989,(R Z5404 u112 112),Z1989,Z1989⟩,⟨Z2906,(R Z6761 u82 82),Z2906,Z2906⟩⟩,⟨⟨(R u79 Z343 79),(R Z4092 u76 76),(R Z7656 u110 110),(R u79 Z343 79)⟩,⟨(R u91 Z1273 91),(R (R Z4975 u76 76) u112 112),(R u91 Z1273 91),(R u91 Z1273 91)⟩,⟨Z2203,(R Z5660 u96 96),Z2203,Z2203⟩,⟨Z3124,(R (R Z6950 u24 24) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R Z509 u76 76),Z4302,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1447,Z5114,Z1447,Z1447⟩,⟨(R u113 Z2528 113),(R Z6015 u110 110),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3272 63),(R (R Z7124 u94 94) u110 110),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4542 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1782,(R Z5260 u96 96),Z1782,Z1782⟩,⟨(R u49 Z2717 49),(R (R Z6399 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3581,(R (R Z7261 u82 82) u110 110),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3644,(R (R Z7311 u24 24) u88 88),(R u65 Z29 65)⟩,⟨(R u79 Z786 79),(R Z4712 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1850 100),(R Z5305 u124 124),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u38 Z2773 38),(R Z6555 u110 110),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3866,(R (R Z7537 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z1082,Z4897,Z1082,Z1082⟩,⟨Z2083,(R Z5463 u96 96),Z2083,Z2083⟩,⟨(R u113 Z2958 113),Z6817,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z402 u88 88),Z4142,(R (R Z7715 u40 40) u94 94),(R Z402 u88 88)⟩,⟨Z1304,(R Z5041 u76 76),Z1304,Z1304⟩,⟨Z2340,(R Z5738 u96 96),Z2340,Z2340⟩,⟨Z3194,(R Z6990 u94 94),Z3194,Z3194⟩⟩,⟨⟨Z618,Z4374,Z618,Z618⟩,⟨Z1502,(R Z5179 u112 112),Z1502,Z1502⟩,⟨(R u49 Z2549 49),(R Z6155 u110 110),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3392,(R Z7185 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3704,(R (R (R Z7407 u24 24) u88 88) u110 110),(R u65 Z62 65)⟩,⟨Z940,(R Z4745 u76 76),Z940,Z940⟩,⟨(R u38 Z1873 38),Z5333,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2811 63),(R Z6643 u40 40),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z276,(R Z3976 u76 76),(R (R (R Z7562 u24 24) u88 88) u110 110),Z276⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z4923 u76 76),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2131,(R Z5534 u96 96),Z2131,Z2131⟩,⟨Z3001,(R Z6856 u40 40),Z3001,Z3001⟩⟩,⟨⟨(R u65 Z449 65),Z4206,(R Z7753 u40 40),(R u65 Z449 65)⟩,⟨(R u91 Z1370 91),Z5067,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2360,(R Z5832 u112 112),Z2360,Z2360⟩,⟨(R (R Z3229 u94 94) u110 110),(R (R Z7049 u82 82) u110 110),(R (R Z3229 u94 94) u110 110),(R (R Z3229 u94 94) u110 110)⟩⟩,⟨⟨Z676,Z4482,Z676,Z676⟩,⟨Z1518,Z5202,Z1518,Z1518⟩,⟨(R u113 Z2621 113),Z6256,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3452,(R Z7215 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3759,(R (R (R Z7494 u24 24) u40 40) u88 88),(R u65 Z127 65)⟩,⟨Z978,Z4770,Z978,Z978⟩,⟨(R u38 Z1933 38),(R Z5367 u96 96),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2860,Z6729,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z309 15),(R Z4052 u76 76),Z7611,(R u15 Z309 15)⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z4949 u76 76),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u108 Z2164 108),(R Z5577 u112 112),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 (R u91 Z3062 91) 127),(R (R Z6910 u40 40) u82 82),(R u127 (R u91 Z3062 91) 127),(R u127 (R u91 Z3062 91) 127)⟩⟩,⟨⟨Z484,(R Z4269 u96 96),(R Z7812 u110 110),Z484⟩,⟨Z1406,(R Z5091 u96 96),Z1406,Z1406⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5869 u112 112) u124 124),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3254 127),Z7098,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z721 u94 94) u110 110),(R Z4524 u96 96),(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5228,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2673 u36 36),(R (R Z6372 u24 24) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3517,(R (R (R Z7241 u40 40) u82 82) u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3827,(R (R (R Z7514 u24 24) u88 88) u94 94),(R u100 Z174 100)⟩,⟨Z1025,(R Z4815 u96 96),Z1025,Z1025⟩,⟨(R Z2002 u40 40),(R Z5414 u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2910 u88 88),(R Z6768 u94 94),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨Z353,(R (R Z4106 u76 76) u112 112),(R Z7672 u40 40),Z353⟩,⟨Z1288,(R (R Z4991 u76 76) u96 96),Z1288,Z1288⟩,⟨(R u108 Z2217 108),Z5692,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3138 63),(R (R Z6956 u24 24) u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4310,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1456,(R Z5134 u112 112),Z1456,Z1456⟩,⟨(R u113 Z2532 113),(R Z6036 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),Z7135,(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4548 u96 96) u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1789 u36 36),(R (R Z5264 u96 96) u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2732 113),Z6444,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3598,(R (R Z7268 u82 82) u110 110),Z3598,Z3598⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37654 ok37654)
