import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s39432 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473723) (lf 7231889378995314442276) (lf 57349)) (node (lf 1035923583015338118) (lf 98959536521240) (lf 7969903274725300846660) (lf 1035923583015338118)) (node (lf 99740291233317385855918146) (lf 7084387492795500675124) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 9224444023324234301610) (lf 122608700391484) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1663115) (lf 3342691) (lf 8707628905994274553894) (lf 1663115)) (node (lf 133602945179827) (lf 112160655638556) (lf 133602945179827) (lf 133602945179827)) (node (lf 981902380672499858) (lf 963882483865796684) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7718199347) (lf 122610311299164) (lf 7718199347) (lf 7718199347))) (node (node (lf 83417800140907063963435012) (lf 14631067738) (lf 882798993238163498) (lf 83417800140907063963435012)) (node (lf 66524279136309) (lf 98967723868206) (lf 66524279136309) (lf 66524279136309)) (node (lf 12765696388745191309338) (lf 120959097602056) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 16846250171) (lf 111055640952840) (lf 16846250171) (lf 16846250171))) (node (node (lf 221207) (lf 119856431841296) (lf 7748515317645549535288) (lf 221207)) (node (lf 1581247) (lf 14630469716) (lf 1581247) (lf 1581247)) (node (lf 1925351) (lf 1004403883113906214) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 7305712375291212873748) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335431) (lf 3195205) (lf 828752495416639524) (lf 1335431)) (node (lf 837765199679471754) (lf 1116992771199516696) (lf 1062957271447568452) (lf 837765199679471754)) (node (lf 5167996997) (lf 8855355988668131672116) (lf 5167996997) (lf 5167996997)) (node (lf 132507057873101) (lf 1004411581708681284) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 112160656195722) (lf 3457393) (lf 990883183661121574) (lf 112160656195722)) (node (lf 64325524299827) (lf 810733700471226396) (lf 64325524299827) (lf 64325524299827)) (node (lf 51133264076821) (lf 1117024662405972080) (lf 51133264076821) (lf 51133264076821)) (node (lf 112434676557187077582389300) (lf 828743699054886920) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5838675991) (lf 1135006070465912884) (lf 93466273841194) (lf 5838675991)) (node (lf 136352328261814) (lf 131953475846196) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241869909) (lf 105013293056020) (lf 6241869909) (lf 6241869909)) (node (lf 141304224653533) (lf 111057654333448) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1564815) (lf 9297969740255699828752) (lf 8117540271112959230008) (lf 1564815)) (node (lf 680003) (lf 98961684070444) (lf 680003) (lf 680003)) (node (lf 7315693637) (lf 1062972118746890278) (lf 7315693637) (lf 7315693637)) (node (lf 3375385) (lf 8707691946493453205524) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11074183301) (lf 3244369) (lf 90167738597412) (lf 11074183301)) (node (lf 11142328850567594819598) (lf 131954818023448) (lf 111058459885642) (lf 11142328850567594819598)) (node (lf 130306960629957) (lf 9150666024534118629430) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449731119) (lf 1004418178912763974) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745222791) (lf 3219847) (lf 8117540261217354580006) (lf 11745222791)) (node (lf 99517816152213) (lf 109961632448540) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415303) (lf 9298276019115222040654) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781975) (lf 972867685371379720) (lf 16577781975) (lf 16577781975))) (node (node (lf 1269787) (lf 131954818441328) (lf 7748515314347014651954) (lf 1269787)) (node (lf 1126004372998078618) (lf 136351925076026) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105181121517887267174711324) (lf 105013293514772) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 2056439) (lf 6789140490831622602772) (lf 2056439) (lf 2056439))) (node (node (lf 105563922071696) (lf 927820693713305616) (lf 107759924707388) (lf 105563922071696)) (node (lf 1026930679425286276) (lf 112163608428588) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6912794663) (lf 105015306321970) (lf 6912794663) (lf 6912794663)) (node (lf 3195173) (lf 8707745989688981749780) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13745036271623) (lf 3490139) (lf 8707809048879858073636) (lf 13745036271623)) (node (lf 131954281660560) (lf 131948912214040) (lf 1062970465587101788) (lf 131954281660560)) (node (lf 7583948877) (lf 1117002671636545600) (lf 7583948877) (lf 7583948877)) (node (lf 70926084186217) (lf 1004421478253002834) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10134659219) (lf 10940022812) (lf 8707691958588081111082) (lf 10134659219)) (node (lf 135802102669491) (lf 9298140883638609985564) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526426882073) (lf 122606552645640) (lf 66526426882073) (lf 66526426882073)) (node (lf 140754200477880) (lf 1062942977795899400) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 33537319477269) (lf 963849490866044944) (lf 990889781536456754) (lf 33537319477269)) (node (lf 35738221912093) (lf 16107765872) (lf 35738221912093) (lf 35738221912093)) (node (lf 843877) (lf 1004413778584485924) (lf 843877) (lf 843877)) (node (lf 1056889) (lf 8117315071340380995604) (lf 1056889) (lf 1056889))) (node (node (lf 125906229436549) (lf 1134992876326060056) (lf 1062964968028782652) (lf 125906229436549)) (node (lf 8486466157489772093634) (lf 1135024762163740716) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7449976939) (lf 1004410481391730744) (lf 7449976939) (lf 7449976939)) (node (lf 3457325) (lf 972858891157831700) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548869) (lf 3277117) (lf 8117333094534983532580) (lf 548869)) (node (lf 32438747504683) (lf 5637505048) (lf 7969939303522319876164) (lf 32438747504683)) (node (lf 120410416455883) (lf 900825490670485556) (lf 120410416455883) (lf 120410416455883)) (node (lf 59930564993069) (lf 115461539381308) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 13624369291) (lf 3260777) (lf 8707664934791293583398) (lf 13624369291)) (node (lf 133603213631667) (lf 131951865233436) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133264076883) (lf 1135019269706186828) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846315699) (lf 122610311397468) (lf 16846315699) (lf 16846315699))) (node (node (lf 83418980840616371454885892) (lf 98966985670700) (lf 909820590197129258) (lf 83418980840616371454885892)) (node (lf 35737953542169) (lf 11677630510) (lf 35737953542169) (lf 35737953542169)) (node (lf 138003542139083) (lf 7785144328) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727732084845) (lf 6979813384) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319067) (lf 864770297587662864) (lf 8707746009480191049784) (lf 1319067)) (node (lf 1581121) (lf 131955757547606) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 1004410480183771174) (lf 1990891) (lf 1990891)) (node (lf 3178761) (lf 8117369114535909539860) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3342661) (lf 7969822192339821985828) (lf 1335443)) (node (lf 8633913991695749628042) (lf 918839882200645656) (lf 8117540278809540624454) (lf 8633913991695749628042)) (node (lf 59928551710789) (lf 9298086853637220974644) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104396091597) (lf 1004418178778546244) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3154255887) (lf 3195253) (lf 7453367402570055188518) (lf 3154255887)) (node (lf 33538930286629) (lf 7084387479601361141788) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327672045637) (lf 981896874993287244) (lf 64327672045637) (lf 64327672045637)) (node (lf 112434676557187076642734132) (lf 945837291111350280) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12282159239) (lf 918836589504331834) (lf 828760195756130354) (lf 12282159239)) (node (lf 33539064487963) (lf 13423263798) (lf 33539064487963) (lf 33539064487963)) (node (lf 68725718605901) (lf 891817739512496148) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153060609606910172) (lf 990907372917112840) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 2214830097) (lf 9150449830861283524624) (lf 8707854095871248138296) (lf 2214830097)) (node (lf 1728707) (lf 1135007169977434156) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 1004403883382341674) (lf 6778560549) (lf 6778560549)) (node (lf 3375389) (lf 909808493555843092) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1006706695) (lf 3227987) (lf 8117450188125295378468) (lf 1006706695)) (node (lf 11745419407) (lf 112155823800344) (lf 972892976018292818) (lf 11745419407)) (node (lf 1062970472097464516) (lf 864793388674187322) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175194319) (lf 1062958376529264710) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187857) (lf 3506557) (lf 91267250585638) (lf 1187857)) (node (lf 101167217918100) (lf 1135017067730141212) (lf 101167217918100) (lf 101167217918100)) (node (lf 135804116164759) (lf 1117012562409111636) (lf 135804116164759) (lf 135804116164759)) (node (lf 2039929) (lf 828753594659684360) (lf 2039929) (lf 2039929))) (node (node (lf 10537361555) (lf 1135019264605519907) (lf 8707746006181656166450) (lf 10537361555)) (node (lf 35738222026797) (lf 113262583201856) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103053652125) (lf 860280998322323492) (lf 139103053652125) (lf 139103053652125)) (node (lf 2023663) (lf 7969732111551181389844) (lf 2023663) (lf 2023663))) (node (node (lf 417827) (lf 981863889644453904) (lf 990900775847247932) (lf 417827)) (node (lf 12027736546106338197510) (lf 138551887888428) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577781927) (lf 1004411580500721714) (lf 16577781927) (lf 16577781927)) (node (lf 3326245) (lf 8117477200926966628372) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1188963496369373188) (lf 3375457) (lf 8707836070477622345764) (lf 1188963496369373188)) (node (lf 63225610018867) (lf 1080981565829988376) (lf 63225610018867) (lf 63225610018867)) (node (lf 7583948817) (lf 9150503900445091135552) (lf 7583948817) (lf 7583948817)) (node (lf 13577380161132323242088) (lf 122609640210514) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12013723795) (lf 981874339434151964) (lf 972870983906459690) (lf 12013723795)) (node (lf 100617327796375) (lf 12214255660) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901657) (lf 105015306240008) (lf 8120901657) (lf 8120901657)) (node (lf 140754200232120) (lf 945853783786012680) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 10478164998020239958042) (lf 7600761199080276983824) (lf 97864320352306) (lf 10478164998020239958042)) (node (lf 68723570810925) (lf 13690896460) (lf 68723570810925) (lf 68723570810925)) (node (lf 942183) (lf 1004423674189283364) (lf 942183) (lf 942183)) (node (lf 1056833) (lf 6567806583544469602324) (lf 1056833) (lf 1056833))) (node (node (lf 1026919682161262724) (lf 12214255640) (lf 1062968266563715132) (lf 1026919682161262724)) (node (lf 8486466157489704943750) (lf 810743596075876398) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960491) (lf 945860937456959544) (lf 7449960491) (lf 7449960491)) (node (lf 3162419) (lf 1062930883168501780) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 548875) (lf 3375425) (lf 801730897652367396) (lf 548875)) (node (lf 58827831877675) (lf 819754091852234776) (lf 945863681672626244) (lf 58827831877675)) (node (lf 120410282221707) (lf 9298023803242437673012) (lf 120410282221707) (lf 120410282221707)) (node (lf 68726792233005) (lf 12818645052) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13758603403) (lf 3195245) (lf 7969822193439333613606) (lf 13758603403)) (node (lf 8929061900174174208146) (lf 837755296490553372) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51132995625029) (lf 1117005970708299854) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528306159701) (lf 14966227048) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 810733704834072708) (lf 113260637044780) (lf 8117540263416377835562) (lf 810733704834072708)) (node (lf 106115288719541) (lf 102266661453876) (lf 106115288719541) (lf 106115288719541)) (node (lf 120410684874907) (lf 860278798225293332) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366077) (lf 909834881834975240) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1826977) (lf 1080943082922672144) (lf 891813888269008952) (lf 1826977)) (node (lf 11806492703664705601568) (lf 138553095848026) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1597603) (lf 945860936248999974) (lf 1597603) (lf 1597603)) (node (lf 3457291) (lf 828743699323617300) (lf 3457291) (lf 3457291)))) (node (node (node (lf 2483101701) (lf 3260743) (lf 828752499174735908) (lf 2483101701)) (node (lf 59927477723173) (lf 1080969471201902616) (lf 1062958371496099910) (lf 59927477723173)) (node (lf 7315628109) (lf 9298140896832749518900) (lf 7315628109) (lf 7315628109)) (node (lf 1080994218402152652) (lf 122608700686404) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 5301985295) (lf 3342709) (lf 882796793409601574) (lf 5301985295)) (node (lf 64325255864357) (lf 9150422815860589019164) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400518164) (lf 9298239989218691383372) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7986798647) (lf 81371645247496) (lf 7986798647) (lf 7986798647))) (node (node (lf 13745439023113) (lf 1135009371618508858) (lf 945853783786094642) (lf 13745439023113)) (node (lf 94905178124558541550665754) (lf 131953610063926) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389369941) (lf 1004418175557320724) (lf 8389369941) (lf 8389369941)) (node (lf 1007735) (lf 118755041148936) (lf 1007735) (lf 1007735))) (node (node (lf 4362346521) (lf 981894679593959440) (lf 1062950674914705464) (lf 4362346521)) (node (lf 11953940561512599404548) (lf 927843783054671916) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 129757741613220) (lf 1004411579963850794) (lf 129757741613220) (lf 129757741613220)) (node (lf 3522845) (lf 81370840268820) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617368583) (lf 3391829) (lf 8117459195324550135844) (lf 2617368583)) (node (lf 12953444497) (lf 1117004865827602456) (lf 115456506396754) (lf 12953444497)) (node (lf 113813078204559) (lf 927851486883987514) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911055) (lf 972888583004946506) (lf 16040911055) (lf 16040911055))) (node (node (lf 1319057) (lf 3408255) (lf 801734199140040746) (lf 1319057)) (node (lf 1499191) (lf 8855355975473992138780) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571222) (lf 1135043453861691476) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528306077753) (lf 828755793682972680) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12550627475) (lf 1117024657037197347) (lf 8707773027779420438578) (lf 12550627475)) (node (lf 33539064504349) (lf 131954281152576) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135028616763637916) (lf 860288694903832612) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1958079) (lf 738671710534139924) (lf 1958079) (lf 1958079))) (node (node (lf 1466531) (lf 9150666003643397701648) (lf 972888576092618812) (lf 1466531)) (node (lf 113812943986823) (lf 1135019264605519916) (lf 113812943986823) (lf 113812943986823)) (node (lf 66528037642341) (lf 97863514710066) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309863) (lf 7969939277134040809492) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2885804043) (lf 3490145) (lf 990882085760368676) (lf 2885804043)) (node (lf 63225878437907) (lf 1117024657037197336) (lf 63225878437907) (lf 63225878437907)) (node (lf 925713) (lf 963875879145603136) (lf 925713) (lf 925713)) (node (lf 1990771) (lf 122609640308818) (lf 1990771) (lf 1990771))) (node (node (lf 14161436819) (lf 12080930868) (lf 93466273480746) (lf 14161436819)) (node (lf 7010591510958326464662) (lf 13690830892) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16644776150) (lf 122608700391432) (lf 16644776150) (lf 16644776150)) (node (lf 8255135803) (lf 882806686598234120) (lf 8255135803) (lf 8255135803))) (node (node (lf 121506572230805) (lf 100065222246416) (lf 909828284765143096) (lf 121506572230805)) (node (lf 95509714830349899919687708) (lf 136353133035596) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 876611) (lf 1062972118612672548) (lf 876611) (lf 876611)) (node (lf 17249018097) (lf 7453250299084138692628) (lf 17249018097) (lf 17249018097))) (node (node (lf 10846928735012479320070) (lf 13690830872) (lf 120954064437308) (lf 10846928735012479320070)) (node (lf 13490503876) (lf 9297996778346138517550) (lf 13490503876) (lf 13490503876)) (node (lf 16846266603) (lf 1004423675531460664) (lf 16846266603) (lf 16846266603)) (node (lf 3326259) (lf 6789149506826970382372) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 8117369123332002562084) (lf 1204357)) (node (lf 90068884532267569981440010) (lf 1116991671687872536) (lf 972885279436898372) (lf 90068884532267569981440010)) (node (lf 8634004080183119200394) (lf 1135017069340753972) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110016824881924623630434348) (lf 129757338239036) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 13758603397) (lf 3342701) (lf 882796790993616934) (lf 13758603397)) (node (lf 31339638579237) (lf 1134992876326191132) (lf 31339638579237) (lf 31339638579237)) (node (lf 46734814781461) (lf 136352864600148) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867061) (lf 738671705165299720) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 810733704834072708) (lf 918833290969448500) (lf 990885383489945642) (lf 810733704834072708)) (node (lf 105565532897460) (lf 113261777895476) (lf 105565532897460) (lf 105565532897460)) (node (lf 9224371956933029675162) (lf 860285395295158292) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672658288700) (lf 1062957271447273480) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1826971) (lf 7527082309176361648144) (lf 8707773031077955321912) (lf 1826971)) (node (lf 1153027620231119008) (lf 819754091852234796) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852597349) (lf 990896932522786854) (lf 7852597349) (lf 7852597349)) (node (lf 3227925) (lf 7748461254658811691028) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630814725) (lf 3195211) (lf 972867685371576356) (lf 4630814725)) (node (lf 1351139265865949220) (lf 113263120072728) (lf 990902975675990090) (lf 1351139265865949220)) (node (lf 13758980293) (lf 7600923349557583544374) (lf 13758980293) (lf 13758980293)) (node (lf 1957999) (lf 122608700784708) (lf 1957999) (lf 1957999))) (node (node (lf 11745239183) (lf 3449251) (lf 8707755006783841157158) (lf 11745239183)) (node (lf 64325524299797) (lf 9150449837458353291292) (lf 64325524299797) (lf 64325524299797)) (node (lf 12618104419557713690646) (lf 1135020364117213262) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16712130775) (lf 90163980304392) (lf 16712130775) (lf 16712130775))) (node (node (lf 48932092846101) (lf 112163609141324) (lf 1062947375842558002) (lf 48932092846101)) (node (lf 138001260109979) (lf 112162668904506) (lf 138001260109979) (lf 138001260109979)) (node (lf 8389369885) (lf 105013293416468) (lf 8389369885) (lf 8389369885)) (node (lf 2105591) (lf 7785480200) (lf 2105591) (lf 2105591))) (node (node (lf 532513) (lf 7600977371862391160848) (lf 972885277557686332) (lf 532513)) (node (lf 112713432342661) (lf 918839882200645676) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274567) (lf 105014769811498) (lf 7047274567) (lf 7047274567)) (node (lf 3473695) (lf 7748515297854340235284) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208417415) (lf 3490135) (lf 8117477209723059650596) (lf 11208417415)) (node (lf 12886327440) (lf 981897974504865816) (lf 990910673062690904) (lf 12886327440)) (node (lf 1071978770998050958) (lf 918844288031883328) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1974385) (lf 1062972121162809418) (lf 1974385) (lf 1974385))) (node (node (lf 3422724115) (lf 10939924496) (lf 7453313361573549899818) (lf 3422724115)) (node (lf 93696104730989123407855638) (lf 981870486714220572) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401685) (lf 122608834625599) (lf 5973401685) (lf 5973401685)) (node (lf 113643749955258445145505848) (lf 909820588183601160) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14698373275) (lf 819734300642705424) (lf 945853786067976242) (lf 14698373275)) (node (lf 68723570860061) (lf 13826064462) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827031) (lf 1004410480049553444) (lf 1827031) (lf 1827031)) (node (lf 8658067569) (lf 747678906030800916) (lf 8658067569) (lf 8658067569))) (node (node (lf 10773348927599370608674) (lf 85764859985944) (lf 111058459639868) (lf 10773348927599370608674)) (node (lf 127008023109831) (lf 1135020364117164076) (lf 127008023109831) (lf 127008023109831)) (node (lf 1621361843598311524) (lf 122607492825138) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3326251) (lf 945837293393559572) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9814001136677396004875) (lf 3195235) (lf 6789167522324991524902) (lf 9814001136677396004875)) (node (lf 92487031319405306755432466) (lf 98966515908636) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102158438002440724053245970) (lf 9298140903429819285568) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7852679219) (lf 1062968272133914712) (lf 7852679219) (lf 7852679219))) (node (node (lf 29139004497941) (lf 1638595) (lf 7969876238833885413418) (lf 29139004497941)) (node (lf 9076653868811560468630) (lf 14630469676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1794139) (lf 122609103093768) (lf 1794139) (lf 1794139)) (node (lf 16980598971) (lf 101162049536008) (lf 16980598971) (lf 16980598971))) (node (node (lf 14832378013) (lf 112159850332176) (lf 1062950674377441336) (lf 14832378013)) (node (lf 532543) (lf 131955220676686) (lf 532543) (lf 532543)) (node (lf 1925349) (lf 1004396186532397094) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 8707628896098669903892) (lf 3187075) (lf 3187075))) (node (node (lf 127005875364007) (lf 14630469656) (lf 7453376426261984362564) (lf 127005875364007)) (node (lf 1663051) (lf 7084369478396991160372) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 1062972119954849848) (lf 16040943787) (lf 16040943787)) (node (lf 3522871) (lf 747687705076613156) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 90117) (lf 3506491) (lf 7305676355290286866468) (lf 90117)) (node (lf 1035927981061849222) (lf 102258474057752) (lf 909834883848290372) (lf 1035927981061849222)) (node (lf 99740291179273090748661770) (lf 7527109350565335220276) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1941613) (lf 108864469516348) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 3178857) (lf 765703203903062054) (lf 11476787339)) (node (lf 102816485367955) (lf 113260167282716) (lf 102816485367955) (lf 102816485367955)) (node (lf 1089988771729391762) (lf 981896882375311436) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880275) (lf 1062970471157170268) (lf 16577880275) (lf 16577880275))) (node (node (lf 83418980732527781374738436) (lf 16107462768) (lf 891806191687614506) (lf 83418980732527781374738436)) (node (lf 35737953558553) (lf 13423198254) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733439179) (lf 122610311200776) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846119099) (lf 115454224334856) (lf 16846119099) (lf 16846119099))) (node (node (lf 221199) (lf 131951059927056) (lf 7969876246530466807864) (lf 221199)) (node (lf 1564859) (lf 16107044948) (lf 1564859) (lf 1564859)) (node (lf 1990887) (lf 105014501015590) (lf 1990887) (lf 1990887)) (node (lf 3318163) (lf 7453286327881157722132) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597575) (lf 3227973) (lf 7231952429390097743908) (lf 1597575)) (node (lf 1053944579064422562) (lf 864793387331960856) (lf 107759925002308) (lf 1053944579064422562)) (node (lf 6241755211) (lf 9298077846437966217268) (lf 6241755211) (lf 6241755211)) (node (lf 139104127639757) (lf 909834889686761540) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112160656146564) (lf 3482023) (lf 91266444918822) (lf 112160656146564)) (node (lf 29140480991253) (lf 8855247889082935050268) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327403610181) (lf 1135039060915486832) (lf 64327403610181) (lf 64327403610181)) (node (lf 112434676557187077582258228) (lf 81367887151112) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 5838921751) (lf 837769597188259894) (lf 1062942978333311018) (lf 5838921751)) (node (lf 136352328261812) (lf 136351522422836) (lf 136352328261812) (lf 136352328261812)) (node (lf 6241869901) (lf 122605479100436) (lf 6241869901) (lf 6241869901)) (node (lf 1153060609606910172) (lf 1062960569982205960) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1826959) (lf 7084369458605781860368) (lf 972878681561825336) (lf 1826959)) (node (lf 1614019) (lf 1080962874132037676) (lf 1614019) (lf 1614019)) (node (lf 7315693605) (lf 105014501474342) (lf 7315693605) (lf 7315693605)) (node (lf 3408153) (lf 828743703081713684) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221666949) (lf 3293521) (lf 7453367401470543560740) (lf 13221666949)) (node (lf 11745452199) (lf 136352864600088) (lf 1062960570519355466) (lf 11745452199)) (node (lf 14832738501) (lf 9298276005921082507318) (lf 14832738501) (lf 14832738501)) (node (lf 110620845065368920025317422) (lf 1004421477447696454) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13892706439) (lf 3375485) (lf 8707836071577133973542) (lf 13892706439)) (node (lf 101716973625493) (lf 981894680399265820) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441649815) (lf 981902372551442516) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781943) (lf 990882084149297160) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959660571) (lf 138551888207996) (lf 7969876243231931924530) (lf 3959660571)) (node (lf 1126004372998013082) (lf 138550948364346) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 139103053766861) (lf 122605479559188) (lf 139103053766861) (lf 139103053766861)) (node (lf 2056431) (lf 738671706776043540) (lf 2056431) (lf 2056431))) (node (node (lf 303139) (lf 8855364976076177129488) (lf 909835981346619452) (lf 303139)) (node (lf 1026932878448541828) (lf 113263120072748) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911047) (lf 122607492366386) (lf 16040911047) (lf 16040911047)) (node (lf 3227941) (lf 882786898610257940) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9739988966106397196292) (lf 3539291) (lf 945846089486581796) (lf 9739988966106397196292)) (node (lf 16107700368) (lf 136347495596056) (lf 120954064535644) (lf 16107700368)) (node (lf 5302231057) (lf 1135017070146060352) (lf 5302231057) (lf 5302231057)) (node (lf 7584194665) (lf 990907379560972370) (lf 7584194665) (lf 7584194665))) (node (node (lf 10403094675) (lf 837759151358033948) (lf 882798990016872490) (lf 10403094675)) (node (lf 101717107859607) (lf 9298239962830412316700) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901717) (lf 105014500835336) (lf 8120901717) (lf 8120901717)) (node (lf 1153058410315055288) (lf 93466273333256) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 51131384569877) (lf 1116971880478343184) (lf 8707854092572713254962) (lf 51131384569877)) (node (lf 68723839311917) (lf 16644636792) (lf 68723839311917) (lf 68723839311917)) (node (lf 876645) (lf 945860936114782244) (lf 876645) (lf 876645)) (node (lf 8658034753) (lf 747678908983590932) (lf 8658034753) (lf 8658034753))) (node (node (lf 98967120789636) (lf 360472) (lf 115456506216508) (lf 98967120789636)) (node (lf 7896134315035445444742) (lf 1135026961187029036) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255283307) (lf 891817741928415288) (lf 8255283307) (lf 8255283307)) (node (lf 3359023) (lf 990873288862040084) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 90119) (lf 3309885) (lf 765702103586127908) (lf 90119)) (node (lf 25841543503883) (lf 117653515894808) (lf 8117513256112264724548) (lf 25841543503883)) (node (lf 129206509478091) (lf 7527136372163099492404) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727060930637) (lf 118760074313788) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624500363) (lf 3309929) (lf 801732000922091558) (lf 13624500363)) (node (lf 6863008549520194945170) (lf 136349911810076) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48933972369477) (lf 113263120121934) (lf 48933972369477) (lf 48933972369477)) (node (lf 16309182643) (lf 129755190755432) (lf 16309182643) (lf 16309182643))) (node (node (lf 83418980840616371656237060) (lf 100066497314860) (lf 909820591002435626) (lf 83418980840616371656237060)) (node (lf 66524816023605) (lf 131953073193006) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733373595) (lf 12818743304) (lf 121510733373595) (lf 121510733373595)) (node (lf 70926889558125) (lf 129749620326408) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1319063) (lf 918813493921415184) (lf 882806689819557944) (lf 1319063)) (node (lf 11806208975238779568160) (lf 136353804124246) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925283) (lf 1004411579695415334) (lf 1925283) (lf 1925283)) (node (lf 3211529) (lf 801722104512135188) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 8117396144929766834212) (lf 7158066364012550996100)) (node (lf 33538124898341) (lf 927847081589604376) (lf 8707854103567829532742) (lf 33538124898341)) (node (lf 59929625469003) (lf 981883680853753908) (lf 59929625469003) (lf 59929625469003)) (node (lf 139104127590605) (lf 1004423676336767044) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3154239499) (lf 3228021) (lf 7748515307749944885286) (lf 3154239499)) (node (lf 33538930286613) (lf 900822190524940316) (lf 33538930286613) (lf 33538930286613)) (node (lf 51132995510293) (lf 1080976068271833164) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147479) (lf 990873288056143880) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642887) (lf 927843788759089210) (lf 882803388063383602) (lf 14429642887)) (node (lf 67624059232307) (lf 112162400469046) (lf 67624059232307) (lf 67624059232307)) (node (lf 51133398229021) (lf 1004411578487455764) (lf 51133398229021) (lf 51133398229021)) (node (lf 139105000063196) (lf 1062964968028782600) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 4362346525) (lf 918844284810657808) (lf 990893080876646456) (lf 4362346525)) (node (lf 1613893) (lf 864793387331960876) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 105014769451050) (lf 15906676933) (lf 15906676933)) (node (lf 3391773) (lf 945837291111677972) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1543577607) (lf 3277139) (lf 882795693897973796) (lf 1543577607)) (node (lf 16040452263) (lf 963882476215304216) (lf 990907373722501202) (lf 16040452263)) (node (lf 1695823) (lf 9150449853951027707962) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 1062972120894373958) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140973577) (lf 3539325) (lf 1062940779310055462) (lf 1140973577)) (node (lf 828761849185206420) (lf 7600977378459460927516) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 135804116066455) (lf 1135026961187029076) (lf 135804116066455) (lf 135804116066455)) (node (lf 66528440393833) (lf 91263491948552) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10537361547) (lf 1135019264605519939) (lf 882803391284674610) (lf 10537361547)) (node (lf 35738222026781) (lf 12885590080) (lf 35738222026781) (lf 35738222026781)) (node (lf 138553297944780) (lf 1004396186398179364) (lf 138553297944780) (lf 138553297944780)) (node (lf 2023647) (lf 8117306064141126238228) (lf 2023647) (lf 2023647))) (node (node (lf 1351843) (lf 1080943082922999824) (lf 108858631045180) (lf 1351843)) (node (lf 12027736550504384708614) (lf 927853678659469356) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15503777959) (lf 1004418177570586674) (lf 15503777959) (lf 15503777959)) (node (lf 3162407) (lf 909808495569223700) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1188963496839159814) (lf 3408225) (lf 972867687250853924) (lf 1188963496839159814)) (node (lf 63225878454323) (lf 1117010363385823256) (lf 63225878454323) (lf 63225878454323)) (node (lf 925773) (lf 9298077853035035983936) (lf 925773) (lf 925773)) (node (lf 16175194349) (lf 1062964973599031378) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161207443) (lf 1080953531236483100) (lf 990885382684377130) (lf 14161207443)) (node (lf 135801968418983) (lf 12482723884) (lf 135801968418983) (lf 135801968418983)) (node (lf 136903762043081) (lf 105015708942344) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056315) (lf 1062947375842476040) (lf 2056315) (lf 2056315))) (node (node (lf 10478164998020038606868) (lf 8855139796094808195088) (lf 1062947376379822130) (lf 10478164998020038606868)) (node (lf 68723570810909) (lf 117661435084876) (lf 68723570810909) (lf 68723570810909)) (node (lf 843843) (lf 105014367158308) (lf 843843) (lf 843843)) (node (lf 17249050873) (lf 6789167512429386874900) (lf 17249050873) (lf 17249050873))) (node (node (lf 1368103) (lf 12482723864) (lf 118755041148988) (lf 1368103)) (node (lf 119310502125765) (lf 9297969756748374245422) (lf 119310502125765) (lf 119310502125765)) (node (lf 8255266859) (lf 1004418177973239864) (lf 8255266859) (lf 8255266859)) (node (lf 3227955) (lf 81371645935636) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 7231925407792333471780) (lf 77978150488493595035746308)) (node (lf 58827831894059) (lf 864790088797028376) (lf 8117540277710028996676) (lf 58827831894059)) (node (lf 129207314800843) (lf 918844287226576948) (lf 129207314800843) (lf 129207314800843)) (node (lf 110016824881924623630630988) (lf 14966128700) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10537279621) (lf 3244397) (lf 8117396146029278461990) (lf 10537279621)) (node (lf 8929061901273685835922) (lf 864776894657429532) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045651) (lf 1135020369217814606) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528306159669) (lf 129750157590591) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 85771907383428) (lf 131952334995500) (lf 972870984980430890) (lf 85771907383428)) (node (lf 136901614297269) (lf 105565196386356) (lf 136901614297269) (lf 136901614297269)) (node (lf 138003407855771) (lf 1004393986301149204) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727329235005) (lf 945863679390810120) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1269911) (lf 1116971880478507024) (lf 7969903268128231079992) (lf 1269911)) (node (lf 11806492703664705568800) (lf 136355548954736) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8929278100447367282850) (lf 1004418176765280294) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244303) (lf 7231952420594004721684) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 882795691481989156) (lf 4630585349)) (node (lf 1351112876580225060) (lf 1116998268757737496) (lf 8117540281008563880010) (lf 1351112876580225060)) (node (lf 59929625468997) (lf 7084387493895012302902) (lf 59929625468997) (lf 59929625468997)) (node (lf 1135039063399416012) (lf 1062957277017636932) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 81605370723237347941498886) (lf 3252619) (lf 8707745999584586399782) (lf 81605370723237347941498886)) (node (lf 64325255864341) (lf 9297996768450533867548) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 981897974504915022) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 747687700647411720) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143619751945) (lf 918839888039215168) (lf 972875381952970802) (lf 18143619751945)) (node (lf 94905178124558541550600218) (lf 136351656640566) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6241820701) (lf 972882532805312532) (lf 6241820701) (lf 6241820701)) (node (lf 1007727) (lf 1062970465587003400) (lf 1007727) (lf 1007727))) (node (node (lf 270361) (lf 1080973871396290576) (lf 891820483057057852) (lf 270361)) (node (lf 11953940565910645915652) (lf 1116994970222805036) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892455) (lf 972882534281707562) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 1062930883168141332) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4765048839) (lf 3359063) (lf 891802893152731172) (lf 4765048839)) (node (lf 16174817455) (lf 1135019264605519896) (lf 1062964968565866578) (lf 16174817455)) (node (lf 131405532684431) (lf 1135017069743407162) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911023) (lf 1004423676739420234) (lf 16040911023) (lf 16040911023))) (node (node (lf 1204243) (lf 3441023) (lf 801734199945347114) (lf 1204243)) (node (lf 31339772796967) (lf 9298077833243826683932) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061472918) (lf 9298239996915272777818) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528305946681) (lf 93462515236872) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698111123) (lf 1135039058432458864) (lf 909824989048946738) (lf 14698111123)) (node (lf 68723570860085) (lf 136352327729216) (lf 68723570860085) (lf 68723570860085)) (node (lf 1135028616763637916) (lf 105014366797860) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 9445859000902036996286) (lf 6272640663966070390804) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1351717) (lf 9298239956233342550032) (lf 990902974870536252) (lf 1351717)) (node (lf 127008023060679) (lf 113255335444524) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196226605860044900) (lf 122607492726834) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326247) (lf 8117513229723985657876) (lf 3326247) (lf 3326247)))) (node (node (node (lf 5033287691) (lf 3514795) (lf 1062939679261524004) (lf 5033287691)) (node (lf 92484965266054652776169490) (lf 1135039055815114776) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1513271052682756112) (lf 981890277923520576) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 7986913395) (lf 990910678095855704) (lf 7986913395) (lf 7986913395))) (node (node (lf 7748434236364146507923) (lf 12215148598) (lf 7305793452179133595690) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 13825065004) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354006221000) (lf 108864469516296) (lf 136354006221000) (lf 136354006221000)) (node (lf 16980599027) (lf 891813885987192840) (lf 16980599027) (lf 16980599027))) (node (node (lf 14832345243) (lf 102264245534736) (lf 972878680487854136) (lf 14832345243)) (node (lf 95509714816837451367415836) (lf 138552156323916) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 942115) (lf 105014367256612) (lf 942115) (lf 942115)) (node (lf 17249018049) (lf 7748398204264028389396) (lf 17249018049) (lf 17249018049))) (node (node (lf 10847144907794593103878) (lf 13825064984) (lf 129749620686908) (lf 10847144907794593103878)) (node (lf 118760746303684) (lf 9298023799943902789678) (lf 118760746303684) (lf 118760746303684)) (node (lf 15906726091) (lf 105015709335608) (lf 15906726091) (lf 15906726091)) (node (lf 3359031) (lf 747687702123823140) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 801730900605157412) (lf 1335429)) (node (lf 102816082649227) (lf 864791188308672536) (lf 990899677141106756) (lf 102816082649227)) (node (lf 8634058123378647646346) (lf 7600977391653600460852) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 110016824868412175078228012) (lf 12818743356) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 85771571773572) (lf 3211631) (lf 891803990382575654) (lf 85771571773572)) (node (lf 64325255864371) (lf 6862999529118679597084) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135158293) (lf 138551887888468) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528305913909) (lf 747678904554258440) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 98966516703364) (lf 107214463991860) (lf 8707854088174666743850) (lf 98966516703364)) (node (lf 1116998273120780468) (lf 12080283700) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 9224371956933029609626) (lf 1004400583371014164) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672121417788) (lf 107759924707336) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1237135) (lf 7600869285471334072336) (lf 7969939296925250109496) (lf 1237135)) (node (lf 565315) (lf 837768490630152236) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 1004423674323501094) (lf 7047258181) (lf 7047258181)) (node (lf 3277077) (lf 7969822183543728963604) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1220741) (lf 3244363) (lf 990882084149493796) (lf 1220741)) (node (lf 1433647) (lf 13422460952) (lf 8707854105766852788298) (lf 1433647)) (node (lf 130306960629963) (lf 8855301946572114755638) (lf 130306960629963) (lf 130306960629963)) (node (lf 7584211051) (lf 909835989198389318) (lf 7584211051) (lf 7584211051))) (node (node (lf 13892722831) (lf 3506553) (lf 8707773021182350671910) (lf 13892722831)) (node (lf 64324987297813) (lf 9298023790048298139676) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311441748167) (lf 9298140911126400680014) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130743) (lf 882795691481792520) (lf 16712130743) (lf 16712130743))) (node (node (lf 48932092846089) (lf 113263120072739) (lf 97864319991858) (lf 48932092846089)) (node (lf 138001260044443) (lf 113262180548666) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725718556749) (lf 122605479460884) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105583) (lf 129750157590536) (lf 2105583) (lf 2105583))) (node (node (lf 10805813393) (lf 918813494458548240) (lf 990899676335603772) (lf 10805813393)) (node (lf 1026932878649893058) (lf 927847081589604396) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047274535) (lf 105014769909802) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 7969876226739257507860) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355901063) (lf 3539287) (lf 909817291662245924) (lf 13355901063)) (node (lf 16107700398) (lf 1080977167783411736) (lf 1062968266563846232) (lf 16107700398)) (node (lf 1071978770998018190) (lf 927851487286640704) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129856946281) (lf 111063493148746) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5570207763) (lf 837759150552727568) (lf 7969822195638356869162) (lf 5570207763)) (node (lf 93696104730989123407757334) (lf 1080949679992766492) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106603545) (lf 14966128703) (lf 48934106603545) (lf 48934106603545)) (node (lf 136905775325369) (lf 972870983906312200) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8043618171440365453450) (lf 864770297587499024) (lf 8117540267814424346674) (lf 8043618171440365453450)) (node (lf 35738221977645) (lf 1638484) (lf 35738221977645) (lf 35738221977645)) (node (lf 1827023) (lf 891817740586237988) (lf 1827023) (lf 1827023)) (node (lf 1056893) (lf 7231871355800711905300) (lf 1056893) (lf 1056893))) (node (node (lf 10773348923200854310916) (lf 837755296490422296) (lf 972892974139195452) (lf 10773348923200854310916)) (node (lf 118211393151111) (lf 136347495596076) (lf 118211393151111) (lf 118211393151111)) (node (lf 1621361844068098150) (lf 105015708975160) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3375405) (lf 8117540251321749930004) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1171595) (lf 3228003) (lf 765703200144965670) (lf 1171595)) (node (lf 92487031319406406267060242) (lf 102265050841116) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 102158438020455122562727954) (lf 9150666030031676768320) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986896947) (lf 118755041148991) (lf 7986896947) (lf 7986896947))) (node (node (lf 46731190542357) (lf 13691543628) (lf 8117450191423830261802) (lf 46731190542357)) (node (lf 1515577) (lf 16107044908) (lf 1515577) (lf 1515577)) (node (lf 51133398278219) (lf 115461539381256) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 1062950674377408520) (lf 16846315739) (lf 16846315739))) (node (node (lf 14832345237) (lf 113259361976336) (lf 101162854875192) (lf 14832345237)) (node (lf 516155) (lf 136353267253326) (lf 516155) (lf 516155)) (node (lf 1990885) (lf 860285396503117862) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 765693308298412052) (lf 3219847) (lf 3219847))) (node (node (lf 127005338427527) (lf 16107044888) (lf 891820485338775620) (lf 127005338427527)) (node (lf 50033081294923) (lf 819754093865517108) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250187) (lf 105015709433912) (lf 16846250187) (lf 16846250187)) (node (lf 3359035) (lf 8707610890496253411364) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 7453250307880231714852) (lf 155653)) (node (lf 8486322024707295297670) (lf 105557411594264) (lf 8707773037675025088580) (lf 8486322024707295297670)) (node (lf 99740291233316286277107722) (lf 837768492375031860) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 62129722712141) (lf 122608834625596) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13624270987) (lf 3211625) (lf 801731997163995174) (lf 13624270987)) (node (lf 133603213615283) (lf 10469670940) (lf 133603213615283) (lf 133603213615283)) (node (lf 1089990970752647314) (lf 1080976074177642572) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880243) (lf 1062972122370768988) (lf 16577880243) (lf 16577880243))) (node (node (lf 83418980840616371656237074) (lf 16644333688) (lf 8707755008982864412714) (lf 83418980840616371656237074)) (node (lf 66524816023607) (lf 112161863598126) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003542139091) (lf 12818645000) (lf 138003542139091) (lf 138003542139091)) (node (lf 9298289549712696230074) (lf 118753161871368) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 516111) (lf 136349106503696) (lf 8117450199120411656248) (lf 516111)) (node (lf 1564855) (lf 16643981396) (lf 1564855) (lf 1564855)) (node (lf 1892547) (lf 122606687060006) (lf 1892547) (lf 1892547)) (node (lf 3326211) (lf 7748434233061047418900) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1204363) (lf 3260741) (lf 7305739405685070168100) (lf 1204363)) (node (lf 1053937981793255562) (lf 1135009369000722456) (lf 1062957271984472132) (lf 1053937981793255562)) (node (lf 7315497035) (lf 927840484922605620) (lf 7315497035) (lf 7315497035)) (node (lf 139104396091621) (lf 1004413780731969604) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 112160656195716) (lf 3539313) (lf 1062940778772791334) (lf 112160656195716)) (node (lf 64324987412517) (lf 9297969746852769595420) (lf 64324987412517) (lf 64324987412517)) (node (lf 48933972254741) (lf 927853679062138956) (lf 48933972254741) (lf 48933972254741)) (node (lf 112434528969722038816768052) (lf 882786895388639240) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12282159251) (lf 1135007172595253302) (lf 828760191998033970) (lf 12282159251)) (node (lf 1531963) (lf 138550545711156) (lf 1531963) (lf 1531963)) (node (lf 8389369947) (lf 882810540257738772) (lf 8389369947) (lf 8389369947)) (node (lf 140754468946156) (lf 111058459639816) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 8191210140627507527822) (lf 9150404794865009737744) (lf 8707836081472738623544) (lf 8191210140627507527822)) (node (lf 1630403) (lf 1135006070465789996) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 122606687518758) (lf 7852564549) (lf 7852564549)) (node (lf 3424537) (lf 882786895388966932) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221798021) (lf 3342673) (lf 7748515306650433257508) (lf 13221798021)) (node (lf 11745452175) (lf 138551887888408) (lf 8117540285406610391122) (lf 11745452175)) (node (lf 15906480325) (lf 900825491073138746) (lf 15906480325) (lf 15906480325)) (node (lf 16175194347) (lf 1004423676470984774) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892968591) (lf 3391869) (lf 972868786762481702) (lf 13892968591)) (node (lf 828761849185206420) (lf 1080973872201596956) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 135804250415255) (lf 1117010363385823316) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577650871) (lf 90166933094408) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107144219) (lf 1080976068271767587) (lf 8117450195821876772914) (lf 6107144219)) (node (lf 9224227823600260169882) (lf 13423345728) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733389981) (lf 860278799299035172) (lf 121510733389981) (lf 121510733389981)) (node (lf 2056415) (lf 7231862348601457147924) (lf 2056415) (lf 2056415))) (node (node (lf 319523) (lf 9150512881256066826256) (lf 945864778902454332) (lf 319523)) (node (lf 1630279) (lf 13422460972) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 882810542271004722) (lf 16040911015) (lf 16040911015)) (node (lf 3260709) (lf 891794097059708948) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9739988966106397196292) (lf 3244381) (lf 8117540260117842952228) (lf 9739988966106397196292)) (node (lf 1466419) (lf 138546787287064) (lf 1062970466124005468) (lf 1466419)) (node (lf 925775) (lf 7600977398250670227520) (lf 925775) (lf 925775)) (node (lf 8657969261) (lf 1004423677276291154) (lf 8657969261) (lf 8657969261))) (node (node (lf 12013707411) (lf 864780749122306076) (lf 891806189405831210) (lf 12013707411)) (node (lf 135802102669479) (lf 11677319212) (lf 135802102669479) (lf 135802102669479)) (node (lf 5973385241) (lf 122606686879752) (lf 5973385241) (lf 5973385241)) (node (lf 136905708208312) (lf 97860561813512) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10478164982626875818004) (lf 85771570872336) (lf 990889782341763122) (lf 10478164982626875818004)) (node (lf 68723839311901) (lf 16913072252) (lf 68723839311901) (lf 68723839311901)) (node (lf 942181) (lf 972882533879054372) (lf 942181) (lf 942181)) (node (lf 1056881) (lf 8707610881700160389140) (lf 1056881) (lf 1056881))) (node (node (lf 125355399856260) (lf 11677319192) (lf 990910671452045372) (lf 125355399856260)) (node (lf 8486430125394151096454) (lf 1135039055815114796) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742795) (lf 1004411580903374904) (lf 7315742795) (lf 7315742795)) (node (lf 3457327) (lf 8707854076080038838292) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 155655) (lf 3326269) (lf 8707628904894762926116) (lf 155655)) (node (lf 58827026571307) (lf 136347495268376) (lf 945863680867319876) (lf 58827026571307)) (node (lf 113813212455051) (lf 864790090139303988) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727060930605) (lf 122610311200828) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10537279627) (lf 3342697) (lf 828753594928267302) (lf 10537279627)) (node (lf 8929061901273753084066) (lf 138548935098396) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327403610195) (lf 981897981886939214) (lf 64327403610195) (lf 64327403610195)) (node (lf 1126035163082014898) (lf 129757338239080) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 99516339626131) (lf 102265520603180) (lf 8707809052178392956970) (lf 99516339626131)) (node (lf 66524279119897) (lf 136351119769646) (lf 66524279119897) (lf 66524279119897)) (node (lf 138003542139035) (lf 860277698713649172) (lf 138003542139035) (lf 138003542139035)) (node (lf 70926889492541) (lf 7785119752) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1319055) (lf 927820693310373904) (lf 7969885253729721565240) (lf 1319055)) (node (lf 11806492703664705601592) (lf 131956025983066) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990851) (lf 909832139229970470) (lf 1990851) (lf 1990851)) (node (lf 3293449) (lf 8707664924895688933396) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3211591) (lf 828752498369429540) (lf 1089541)) (node (lf 59926403964965) (lf 105558753935384) (lf 1062958370959196230) (lf 59926403964965)) (node (lf 6241755205) (lf 1080962874132299828) (lf 6241755205) (lf 6241755205)) (node (lf 9298240007368016167116) (lf 107759119401023) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5301723147) (lf 3277173) (lf 7969876236634862157862) (lf 5301723147)) (node (lf 64325524332597) (lf 7527109337371195686940) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327672045589) (lf 1135019264605585484) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121147447) (lf 81370839941128) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429905047) (lf 981886984287633466) (lf 891810587452342322) (lf 14429905047)) (node (lf 33539064422427) (lf 113261912113206) (lf 33539064422427) (lf 33539064422427)) (node (lf 68725718605853) (lf 1004413777510744084) (lf 68725718605853) (lf 68725718605853)) (node (lf 140754468831452) (lf 115456506216456) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 270365) (lf 927851484065415184) (lf 1062950674377801784) (lf 270365)) (node (lf 11953940565911115702338) (lf 109963645501484) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15906676901) (lf 882810541734133802) (lf 15906676901) (lf 15906676901)) (node (lf 3440925) (lf 972858889278554132) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617319431) (lf 3293523) (lf 8707745998485074772004) (lf 2617319431)) (node (lf 131403384938639) (lf 981896874993221656) (lf 990907374527807570) (lf 131403384938639)) (node (lf 5302214727) (lf 9298023806540972556346) (lf 5302214727) (lf 5302214727)) (node (lf 16040943823) (lf 108864469893190) (lf 16040943823) (lf 16040943823))) (node (node (lf 2214731785) (lf 3359103) (lf 801734196187250730) (lf 2214731785)) (node (lf 99517749035156) (lf 918820091528314908) (lf 99517749035156) (lf 99517749035156)) (node (lf 9076798002144061571270) (lf 1117024657037197396) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 70926621122665) (lf 882796790993436680) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12550643867) (lf 1080977167783411747) (lf 8707755013380910923826) (lf 12550643867)) (node (lf 68723839311931) (lf 117660629778496) (lf 68723839311931) (lf 68723839311931)) (node (lf 121510666272924) (lf 860285396368900132) (lf 121510666272924) (lf 121510666272924)) (node (lf 2023615) (lf 738671709728833556) (lf 2023615) (lf 2023615))) (node (node (lf 1368227) (lf 1134986279256752144) (lf 1062958370958917692) (lf 1368227)) (node (lf 118211393167559) (lf 112155823800364) (lf 118211393167559) (lf 118211393167559)) (node (lf 1108016365720617126) (lf 972882534818578482) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3211559) (lf 8707773011286746021908) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1188963496839159812) (lf 3440993) (lf 990882084955062308) (lf 1188963496839159812)) (node (lf 63225878470707) (lf 1135024762163740696) (lf 63225878470707) (lf 63225878470707)) (node (lf 630801) (lf 8855365002464456196160) (lf 630801) (lf 630801)) (node (lf 17248952557) (lf 1062972121699680338) (lf 17248952557) (lf 17248952557))) (node (node (lf 12013756563) (lf 1335340) (lf 93465468174378) (lf 12013756563)) (node (lf 135801968418967) (lf 12885426220) (lf 135801968418967) (lf 135801968418967)) (node (lf 136354006221000) (lf 12818284552) (lf 136354006221000) (lf 136354006221000)) (node (lf 8389615707) (lf 97864319909896) (lf 8389615707) (lf 8389615707))) (node (node (lf 10478164998020239958036) (lf 9664036880) (lf 882806686598266936) (lf 10478164998020239958036)) (node (lf 68723570745373) (lf 119860458373196) (lf 68723570745373) (lf 68723570745373)) (node (lf 843811) (lf 122606553202724) (lf 843811) (lf 843811)) (node (lf 17249050865) (lf 765693304540315668) (lf 17249050865) (lf 17249050865))) (node (node (lf 30239724199943) (lf 12885426200) (lf 120953259130940) (lf 30239724199943)) (node (lf 118760746303684) (lf 9297978763947629002798) (lf 118760746303684) (lf 118760746303684)) (node (lf 7181262891) (lf 972882535221231672) (lf 7181262891) (lf 7181262891)) (node (lf 3277107) (lf 1062930883705405460) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 7453286336677250744356) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 109963242799128) (lf 972885278631592004) (lf 90068884478223274941366282)) (node (lf 8634058124478226456770) (lf 109963243061300) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 110016824881924623630630956) (lf 129749620351036) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13758505093) (lf 3260781) (lf 828753597881057318) (lf 13758505093)) (node (lf 1482805) (lf 109961632120860) (lf 1482805) (lf 1482805)) (node (lf 51132995624981) (lf 119860189937748) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727597867109) (lf 129755190820972) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 98966516703378) (lf 138549404860460) (lf 8707836073776157229098) (lf 98966516703378)) (node (lf 136902151184567) (lf 13423247412) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029675210) (lf 860280997248581652) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68726792364093) (lf 990899676335603720) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1269903) (lf 1134986279256424464) (lf 8117477220718175928376) (lf 1269903)) (node (lf 12953526433) (lf 138554572243056) (lf 12953526433) (lf 12953526433)) (node (lf 1876069) (lf 972882534013272102) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 7305739396888977145876) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483200005) (lf 3342663) (lf 891802890870947876) (lf 2483200005)) (node (lf 1351139264859291684) (lf 1135012667535654936) (lf 972888577166475338) (lf 1351139264859291684)) (node (lf 121509793849541) (lf 7527109351664846848054) (lf 121509793849541) (lf 121509793849541)) (node (lf 1135037413930598604) (lf 1062972120760156228) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9731956875) (lf 3375481) (lf 882796794214907942) (lf 9731956875)) (node (lf 33538661720085) (lf 900825489059872796) (lf 33538661720085) (lf 33538661720085)) (node (lf 12617969311018801217558) (lf 1080977167783460942) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16712130803) (lf 765702099425329160) (lf 16712130803) (lf 16712130803))) (node (node (lf 31337759285257) (lf 927847087293972544) (lf 990889780730888242) (lf 31337759285257)) (node (lf 102816351084699) (lf 105565599039546) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389369933) (lf 1004421474092253204) (lf 8389369933) (lf 8389369933)) (node (lf 14093889000144529899582) (lf 120954064437256) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 4362346513) (lf 1117002668415320080) (lf 909834881834975292) (lf 4362346513)) (node (lf 97926681115943859833552900) (lf 1135009369000722476) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449944167) (lf 990896932791222314) (lf 7449944167) (lf 7449944167)) (node (lf 3408159) (lf 81371645575188) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208351879) (lf 3408215) (lf 8707755005684329529380) (lf 11208351879)) (node (lf 16174669969) (lf 113255335444504) (lf 990910672257384536) (lf 16174669969)) (node (lf 1071978770998051014) (lf 9298077849736501100602) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040714415) (lf 111063493050442) (lf 16040714415) (lf 16040714415))) (node (node (lf 1543675923) (lf 3506559) (lf 828755793951522858) (lf 1543675923)) (node (lf 30239992635415) (lf 8855364982673246896156) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076798001593970114710) (lf 9298276025712291807322) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66527500640313) (lf 882798990016725000) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12550627467) (lf 702640708586242064) (lf 945853785262669874) (lf 12550627467)) (node (lf 33539064438813) (lf 138551351017536) (lf 33539064438813) (lf 33539064438813)) (node (lf 138553297830044) (lf 122606552842276) (lf 138553297830044) (lf 138553297830044)) (node (lf 2105473) (lf 6567788569145960087572) (lf 2105473) (lf 2105473))) (node (node (lf 55528894341157) (lf 9298275985030361579536) (lf 111057654333500) (lf 55528894341157)) (node (lf 118210990497927) (lf 1080977167783411756) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282196226605860044900) (lf 1062954527366152242) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162411) (lf 945837292588253204) (lf 3162411) (lf 3162411)))) (node (node (node (lf 5033385995) (lf 3539297) (lf 90167738957860) (lf 5033385995)) (node (lf 92487031319406406334308386) (lf 10469343260) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 50033618231379) (lf 1116998268757901376) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255348851) (lf 118760074444888) (lf 8255348851) (lf 8255348851))) (node (node (lf 1220629) (lf 12483584058) (lf 7453367404769078444074) (lf 1220629)) (node (lf 9076653869361651925142) (lf 688172) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136354006221000) (lf 122608834625544) (lf 136354006221000) (lf 136354006221000)) (node (lf 16980599019) (lf 909828284765110280) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805813397) (lf 105562780467216) (lf 990893079265771576) (lf 10805813397)) (node (lf 95509714830349899516968988) (lf 13825114190) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 106994141370981130044981282) (lf 122606553301028) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952513) (lf 8117333085738890510356) (lf 17248952513) (lf 17248952513))) (node (node (lf 10847144912192639614982) (lf 688152) (lf 7785480252) (lf 10847144912192639614982)) (node (lf 14497161414) (lf 918844286823923758) (lf 14497161414) (lf 14497161414)) (node (lf 15906726059) (lf 122607895380024) (lf 15906726059) (lf 15906726059)) (node (lf 3424567) (lf 7305658340891777351716) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 8707664933691781955620) (lf 1138823)) (node (lf 129205167055019) (lf 927841584031383576) (lf 8707854102468317904964) (lf 129205167055019)) (node (lf 8634058124478159274122) (lf 918833285667848244) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110016824881924623227781164) (lf 14966227004) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 918820095555354756) (lf 3285391) (lf 909818389160493094) (lf 918820095555354756)) (node (lf 33538661834789) (lf 7084360458003596869660) (lf 33538661834789) (lf 33538661834789)) (node (lf 51133264076869) (lf 1117010368754810966) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727329169461) (lf 765693303332175880) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237015) (lf 1080962877555081268) (lf 990885384295252010) (lf 1237015)) (node (lf 1116998273120780468) (lf 117659824472116) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 9224371956382669815962) (lf 860288693830090772) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792886373586534460) (lf 1062958370958917640) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1564823) (lf 810727103401459728) (lf 8117513249515194957880) (lf 1564823)) (node (lf 581699) (lf 864790088797028396) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 105014501376038) (lf 7047258149) (lf 7047258149)) (node (lf 3293461) (lf 8117396136133673811988) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1351813) (lf 3178833) (lf 90166933291044) (lf 1351813)) (node (lf 61026049777679) (lf 117661166649368) (lf 990902976481296458) (lf 61026049777679)) (node (lf 14832738507) (lf 9150449851752004452406) (lf 14832738507) (lf 14832738507)) (node (lf 7584211023) (lf 1004413780866187334) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222795) (lf 3539321) (lf 909818391979180070) (lf 11745222795)) (node (lf 101716973740197) (lf 918844285615964188) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415315) (lf 9150666037728258162766) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880279) (lf 891802890870751240) (lf 16577880279) (lf 16577880279))) (node (node (lf 84628054252200188107210772) (lf 113263120769102) (lf 7305793456577180106802) (lf 84628054252200188107210772)) (node (lf 855786745484361882) (lf 12482936890) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 68725718556701) (lf 1062954525352886292) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105567) (lf 6272631656766815633428) (lf 2105567) (lf 2105567))) (node (node (lf 12953329821) (lf 8855355968876922372112) (lf 107759119401020) (lf 12953329821)) (node (lf 918844288368394372) (lf 1116998268757737516) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7449927719) (lf 122606955954218) (lf 7449927719) (lf 7449927719)) (node (lf 3522847) (lf 8117450179329202356244) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 8707773020082839044132) (lf 13356032135)) (node (lf 16107552912) (lf 1117005965339246616) (lf 118755041280088) (lf 16107552912)) (node (lf 8781650092016033906830) (lf 109964048367680) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211053) (lf 122609103437898) (lf 7584211053) (lf 7584211053))) (node (node (lf 3422740499) (lf 864780748316999696) (lf 8117396148228301717546) (lf 3422740499)) (node (lf 101717107957927) (lf 1116978477548601372) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901719) (lf 105013292728328) (lf 8120901719) (lf 8120901719)) (node (lf 141303956054201) (lf 990885382684229640) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1286173) (lf 109960826650640) (lf 8707836078174203740210) (lf 1286173)) (node (lf 35738221977629) (lf 14362935382) (lf 35738221977629) (lf 35738221977629)) (node (lf 761945) (lf 1004411579561197604) (lf 761945) (lf 761945)) (node (lf 8658067521) (lf 7748380189865518874644) (lf 8658067521) (lf 8658067521))) (node (node (lf 10773348927598900822020) (lf 864776894657298456) (lf 990907372917112892) (lf 10773348927598900822020)) (node (lf 127007486173319) (lf 138546787287084) (lf 127007486173319) (lf 127007486173319)) (node (lf 1621361844068098148) (lf 122607895019576) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3391789) (lf 972858890352525332) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1269899) (lf 3260771) (lf 7305676356389798494246) (lf 1269899)) (node (lf 102816619602099) (lf 105563585773596) (lf 102816619602099) (lf 102816619602099)) (node (lf 133605361377491) (lf 927853686846767180) (lf 133605361377491) (lf 133605361377491)) (node (lf 8255332435) (lf 118760074543192) (lf 8255332435) (lf 8255332435))) (node (node (lf 46732801155093) (lf 13825761358) (lf 882798992432857130) (lf 46732801155093)) (node (lf 35737953558581) (lf 16643981356) (lf 35737953558581) (lf 35737953558581)) (node (lf 67626206978131) (lf 118760074313736) (lf 67626206978131) (lf 67626206978131)) (node (lf 16846315707) (lf 107756703416328) (lf 16846315707) (lf 16846315707))) (node (node (lf 990879889489084564) (lf 9664364560) (lf 7305793459875714990136) (lf 990879889489084564)) (node (lf 516151) (lf 138552290541646) (lf 516151) (lf 516151)) (node (lf 1876163) (lf 1004400584578973734) (lf 1876163) (lf 1876163)) (node (lf 3252619) (lf 801722101559345172) (lf 3252619) (lf 3252619))) (node (node (lf 819750800901554310) (lf 16643981336) (lf 8707755023276515573828) (lf 819750800901554310)) (node (lf 58829979639883) (lf 9150404814656219037748) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846250155) (lf 122607895478328) (lf 16846250155) (lf 16846250155)) (node (lf 3391803) (lf 6789167521225479897124) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286725) (lf 3178813) (lf 7969759141945038684196) (lf 286725)) (node (lf 1400875) (lf 13422133272) (lf 909834884653596740) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 9297996781644673400884) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129722712109) (lf 122609103093820) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 11476885643) (lf 3228009) (lf 7231925408891845099558) (lf 11476885643)) (node (lf 102816619585683) (lf 119857237147676) (lf 102816619585683) (lf 102816619585683)) (node (lf 8929206034056095482002) (lf 1117004871196672076) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315731) (lf 120959097798748) (lf 16846315731) (lf 16846315731))) (node (node (lf 83418980840614172431630340) (lf 16912769148) (lf 891806192492920874) (lf 83418980840614172431630340)) (node (lf 66524279136281) (lf 113261375242286) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733439131) (lf 129755190755336) (lf 121510733439131) (lf 121510733439131)) (node (lf 2072701) (lf 120952453562376) (lf 2072701) (lf 2072701))) (node (node (lf 10551816850932691550222) (lf 138548129792016) (lf 882806689014251576) (lf 10551816850932691550222)) (node (lf 1564847) (lf 16912449620) (lf 1564847) (lf 1564847)) (node (lf 1892515) (lf 882810541465698342) (lf 1892515) (lf 1892515)) (node (lf 3350935) (lf 7969795161945964691476) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3293509) (lf 7453313358275015016484) (lf 1335435)) (node (lf 1053944578863022218) (lf 109964048203800) (lf 8117477228414757322822) (lf 1053944578863022218)) (node (lf 51132458688581) (lf 8855364995867386429492) (lf 51132458688581) (lf 51132458688581)) (node (lf 132507057823949) (lf 945863686705791044) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1171471) (lf 3178869) (lf 91267250225190) (lf 1171471)) (node (lf 64324987412501) (lf 6863008536317934354460) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327403610133) (lf 8855365009061525962828) (lf 64327403610133) (lf 64327403610133)) (node (lf 112434676543674628493180980) (lf 909808493555515400) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14429642899) (lf 864793393975787578) (lf 7969822200036403380274) (lf 14429642899)) (node (lf 33539064487979) (lf 105565330604086) (lf 33539064487979) (lf 33539064487979)) (node (lf 6241869853) (lf 1004410478975811604) (lf 6241869853) (lf 6241869853)) (node (lf 140754468946140) (lf 972892974139195400) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 2214830105) (lf 7600896307069098344464) (lf 972878682367131704) (lf 2214830105)) (node (lf 1663171) (lf 864791188308672556) (lf 1663171) (lf 1663171)) (node (lf 7852564517) (lf 860285396771553322) (lf 7852564517) (lf 7852564517)) (node (lf 3490073) (lf 891794094777925652) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1105927) (lf 3162451) (lf 7969876235535350530084) (lf 1105927)) (node (lf 16040452267) (lf 927853678659469336) (lf 8707836095766389784658) (lf 16040452267)) (node (lf 15906611405) (lf 7527136375461634375738) (lf 15906611405) (lf 15906611405)) (node (lf 16175194343) (lf 108864469794886) (lf 16175194343) (lf 16175194343))) (node (node (lf 7600842263877932630150) (lf 3416479) (lf 990883185271996454) (lf 7600842263877932630150)) (node (lf 101167217918116) (lf 1117002669220626460) (lf 101167217918116) (lf 101167217918116)) (node (lf 118211661586583) (lf 1135024762163740756) (lf 118211661586583) (lf 118211661586583)) (node (lf 9150697582724241866934) (lf 1062939679260966920) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6107389979) (lf 1080976068271767619) (lf 882803390479368242) (lf 6107389979)) (node (lf 35738222026805) (lf 112163071557696) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053766813) (lf 1004393987374891044) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056383) (lf 7748371182666264117268) (lf 2056383) (lf 2056383))) (node (node (lf 352291) (lf 9298086833846011674640) (lf 972886377069330492) (lf 352291)) (node (lf 12027736550504854511682) (lf 131954818023468) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577781959) (lf 891817741525762098) (lf 16577781959) (lf 16577781959)) (node (lf 3309861) (lf 891794097865015316) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1188959098322862084) (lf 3318163) (lf 972867686445547556) (lf 1188959098322862084)) (node (lf 32439284441139) (lf 981902372551442456) (lf 129750157590632) (lf 32439284441139)) (node (lf 647185) (lf 8855355995265201438784) (lf 647185) (lf 647185)) (node (lf 8657969257) (lf 115461539561554) (lf 8657969257) (lf 8657969257))) (node (node (lf 14161191059) (lf 927831143905607708) (lf 909820588183748650) (lf 14161191059)) (node (lf 135802102669463) (lf 12080021548) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426865689) (lf 105014769303560) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153058410315055288) (lf 882803388063301640) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 85837127663781805736280084) (lf 7084252365015470014480) (lf 1062947375842918450) (lf 85837127663781805736280084)) (node (lf 33538661785629) (lf 113263388508236) (lf 33538661785629) (lf 33538661785629)) (node (lf 876647) (lf 990896932388569124) (lf 876647) (lf 876647)) (node (lf 8657969217) (lf 747678909788897300) (lf 8657969217) (lf 8657969217))) (node (node (lf 1026919682161262724) (lf 12080021528) (lf 118754235842620) (lf 1026919682161262724)) (node (lf 8486466154191170060422) (lf 1135043453861691436) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742763) (lf 1004413779926663224) (lf 7315742763) (lf 7315742763)) (node (lf 3522863) (lf 990873289667346452) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 6789203550022498926628) (lf 155659)) (node (lf 32438613270539) (lf 138546786959384) (lf 8707809066472044118084) (lf 32438613270539)) (node (lf 129207314784459) (lf 9150449850652492824628) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129722466349) (lf 6979838012) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13758505099) (lf 3178861) (lf 7305739406784581795878) (lf 13758505099)) (node (lf 8929043885775664726162) (lf 810733698323677212) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972369429) (lf 1080977173689270350) (lf 48933972369429) (lf 48933972369429)) (node (lf 68727597867123) (lf 12818743400) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 99516339626117) (lf 112161125400620) (lf 945849388021465130) (lf 99516339626117)) (node (lf 66524816023577) (lf 100067638165556) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003407855819) (lf 1004392886789505044) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727329366109) (lf 891820483057057800) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1564833) (lf 79170474704912) (lf 8117459206319666413624) (lf 1564833)) (node (lf 96718788228421268288241696) (lf 136354072559706) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990819) (lf 1004413778718703654) (lf 1990819) (lf 1990819)) (node (lf 3326217) (lf 801722105317441556) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3227975) (lf 8707691955289546227748) (lf 1409359877)) (node (lf 59927477723179) (lf 963875879145439256) (lf 108859436630086) (lf 59927477723179)) (node (lf 7315497029) (lf 1135006070466052148) (lf 7315497029) (lf 7315497029)) (node (lf 1135039063399416036) (lf 107764958167108) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5301723143) (lf 3309941) (lf 8117450189224807006246) (lf 5301723143)) (node (lf 31339638464533) (lf 837755298235498524) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327135043605) (lf 9298140910026889052236) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986896951) (lf 1062930883167813640) (lf 7986896951) (lf 7986896951))) (node (node (lf 963870385950048390) (lf 1080966176089964602) (lf 909824986230259762) (lf 963870385950048390)) (node (lf 67623924949035) (lf 117659958689846) (lf 67623924949035) (lf 67623924949035)) (node (lf 6241820749) (lf 945860935041040404) (lf 6241820749) (lf 6241820749)) (node (lf 1056887) (lf 1062968266563715080) (lf 1056887) (lf 1056887))) (node (node (lf 2214797329) (lf 109960827142160) (lf 101162855235640) (lf 2214797329)) (node (lf 11953868503918561476612) (lf 918836583665713196) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15369543845) (lf 891817740988891178) (lf 15369543845) (lf 15369543845)) (node (lf 3490077) (lf 990873288056471572) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3342675) (lf 882795694703280164) (lf 4764803079)) (node (lf 8781505959233624260750) (lf 1080976068271767576) (lf 1062964968028962898) (lf 8781505959233624260750)) (node (lf 131405532717255) (lf 918844287629230138) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943791) (lf 122608835002438) (lf 16040943791) (lf 16040943791))) (node (node (lf 1187983) (lf 3383707) (lf 7231925411090868355114) (lf 1187983)) (node (lf 101167217803412) (lf 8043699236229295472668) (lf 101167217803412) (lf 101167217803412)) (node (lf 8191327264458147414166) (lf 1135039055815114836) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528306077785) (lf 801734195516096520) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 14698127515) (lf 136347495596067) (lf 891810590539431986) (lf 14698127515)) (node (lf 33539064504365) (lf 119859653066816) (lf 33539064504365) (lf 33539064504365)) (node (lf 138553297944732) (lf 1004400584444756004) (lf 138553297944732) (lf 138553297944732)) (node (lf 1958111) (lf 8707601874500905631764) (lf 1958111) (lf 1958111))) (node (node (lf 1400995) (lf 9298140877041540218896) (lf 108859436351548) (lf 1400995)) (node (lf 127007486189767) (lf 1080976068271767596) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642343) (lf 1004423675128807474) (lf 66528037642343) (lf 66528037642343)) (node (lf 3260711) (lf 909808496374530068) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1138699) (lf 3473761) (lf 8707854084876131860516) (lf 1138699)) (node (lf 63225610002451) (lf 1135026961187029016) (lf 63225610002451) (lf 63225610002451)) (node (lf 7583932433) (lf 9150512907644345892928) (lf 7583932433) (lf 7583932433)) (node (lf 140753663541484) (lf 115461539659858) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14161240211) (lf 11678277678) (lf 1062942977796046890) (lf 14161240211)) (node (lf 135801968320663) (lf 1638444) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564376776) (lf 107764957872136) (lf 14564376776) (lf 14564376776)) (node (lf 8389615675) (lf 101159096745992) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361557) (lf 98965710602256) (lf 891813885987225656) (lf 10537361557)) (node (lf 95507501207548606221221916) (lf 131955086458956) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 942187) (lf 1062954526426628132) (lf 942187) (lf 942187)) (node (lf 17249050817) (lf 7231889370199221420052) (lf 17249050817) (lf 17249050817))) (node (node (lf 56628540203047) (lf 1638424) (lf 1062970465587003452) (lf 56628540203047)) (node (lf 118760746303684) (lf 837765193840148526) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040960235) (lf 1004421476508172344) (lf 16040960235) (lf 16040960235)) (node (lf 3309875) (lf 6272640672762163413028) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 7969795170742057713700) (lf 1138821)) (node (lf 90068884532266470469812234) (lf 918833285130780696) (lf 8707836088069808390212) (lf 90068884532266470469812234)) (node (lf 8043708269824413548682) (lf 1080973873812209716) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 110016382146554406048989228) (lf 129755190755388) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13758603409) (lf 3309933) (lf 8707691956389057855526) (lf 13758603409)) (node (lf 33538930286643) (lf 1116978477548273692) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327135158341) (lf 131954818023508) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867093) (lf 129757338304620) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 98966046916740) (lf 837768497676632116) (lf 972870985785737258) (lf 98966046916740)) (node (lf 136902151184565) (lf 112162266251316) (lf 136902151184565) (lf 136902151184565)) (node (lf 8191345281055680184474) (lf 1004396185324437524) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658419804) (lf 107759119400968) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1564827) (lf 900818891184701456) (lf 909828286778523704) (lf 1564827)) (node (lf 17248559289) (lf 138555109113976) (lf 17248559289) (lf 17248559289)) (node (lf 7315726437) (lf 1004421475300212774) (lf 7315726437) (lf 7315726437)) (node (lf 3195157) (lf 7453313349478921994260) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630683653) (lf 3162443) (lf 909817289648865316) (lf 4630683653)) (node (lf 1351139265865949226) (lf 112163608428568) (lf 972888577971781706) (lf 1351139265865949226)) (node (lf 130305886871749) (lf 9297996782744185028662) (lf 130305886871749) (lf 130305886871749)) (node (lf 1135039063399366860) (lf 107764958265412) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 9731956871) (lf 3424633) (lf 8117459196424061763622) (lf 9731956871)) (node (lf 64325524299813) (lf 864776895999770652) (lf 64325524299813) (lf 64325524299813)) (node (lf 12618104419557713788950) (lf 1117005965339295822) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16712130791) (lf 828752495148040200) (lf 16712130791) (lf 16712130791))) (node (node (lf 48929945329673) (lf 1080969474624847936) (lf 97863514685490) (lf 48929945329673)) (node (lf 138001260109995) (lf 13423296570) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241755165) (lf 1004423673115541524) (lf 6241755165) (lf 6241755165)) (node (lf 2105595) (lf 129749620686856) (lf 2105595) (lf 2105595))) (node (node (lf 270353) (lf 1135017066924834832) (lf 945863679390810172) (lf 270353)) (node (lf 125907840344261) (lf 109964048203820) (lf 125907840344261) (lf 125907840344261)) (node (lf 7986815079) (lf 1004423674591936554) (lf 7986815079) (lf 7986815079)) (node (lf 3440927) (lf 7453367392674450538516) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355835527) (lf 3424599) (lf 7748542328248197529636) (lf 13355835527)) (node (lf 16174817425) (lf 963883575726948376) (lf 8707854113463434182744) (lf 16174817425)) (node (lf 999912930287337614) (lf 1135009369000935482) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8855513644349823500462) (lf 122609103339594) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1812111379) (lf 3539327) (lf 7231952432688632627242) (lf 1812111379)) (node (lf 65424633258023) (lf 9298086840443081441308) (lf 65424633258023) (lf 65424633258023)) (node (lf 1777753) (lf 122606687084582) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950812216) (lf 891806189405683720) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698111115) (lf 9663873040) (lf 8707809056576439468082) (lf 14698111115)) (node (lf 68723570860077) (lf 13691846732) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827035) (lf 882810541331480612) (lf 1827035) (lf 1827035)) (node (lf 8658067577) (lf 6789149498030877360148) (lf 8658067577) (lf 8658067577))) (node (node (lf 10773132750418740527108) (lf 10469212184) (lf 1062960569982206012) (lf 10773132750418740527108)) (node (lf 127007083520135) (lf 1117005965339246636) (lf 127007083520135) (lf 127007083520135)) (node (lf 1621357445551800420) (lf 105015306780722) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3244331) (lf 8707809040083765051412) (lf 3244331) (lf 3244331)))) (node (node (node (lf 5033517067) (lf 3162467) (lf 1062939679798427684) (lf 5033517067)) (node (lf 92487031301390908245950482) (lf 95667980976156) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102158438020456222141603906) (lf 1135012667535818816) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679251) (lf 122610042863704) (lf 7852679251) (lf 7852679251))) (node (node (lf 15944596496389) (lf 12886237248) (lf 7748515309948968140842) (lf 15944596496389)) (node (lf 9076653869361651826838) (lf 14362001452) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16644776136) (lf 111063492804616) (lf 16644776136) (lf 16644776136)) (node (lf 16980599003) (lf 972878680487821320) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506840682645) (lf 13422952464) (lf 101162049568824) (lf 121506840682645)) (node (lf 1564735) (lf 119860592590926) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 860280998456541222) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 765693307493105684) (lf 3162371) (lf 3162371))) (node (node (lf 100617059360903) (lf 14362001432) (lf 129750157590588) (lf 100617059360903)) (node (lf 14497161412) (lf 927851486078681134) (lf 14497161412) (lf 14497161412)) (node (lf 16040943819) (lf 1062954527768805432) (lf 16040943819) (lf 16040943819)) (node (lf 3506487) (lf 7969741127546529169444) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 801730901410463780) (lf 1204359)) (node (lf 129204361715851) (lf 1080963973643681816) (lf 990899677946413124) (lf 129204361715851)) (node (lf 1679437) (lf 8043699249423435006004) (lf 1679437) (lf 1679437)) (node (lf 139104396091627) (lf 891820491177246788) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 112159850840196) (lf 3408241) (lf 972868784883204134) (lf 112159850840196)) (node (lf 33538661834773) (lf 900818891990007836) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327672078421) (lf 1080983770759037018) (lf 64327672078421) (lf 64327672078421)) (node (lf 112434676557187077582389332) (lf 801722100888010760) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3691192343) (lf 1135006073083625524) (lf 1062942977796407338) (lf 3691192343)) (node (lf 136351858475188) (lf 119858847760436) (lf 136351858475188) (lf 136351858475188)) (node (lf 1810525) (lf 81368088805396) (lf 1810525) (lf 1810525)) (node (lf 139105067180253) (lf 108859436351496) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1826967) (lf 8855247882485865283600) (lf 945857084602859576) (lf 1826967)) (node (lf 614467) (lf 918833285130780716) (lf 614467) (lf 614467)) (node (lf 7852630117) (lf 1062954526560845862) (lf 7852630117) (lf 7852630117)) (node (lf 3326229) (lf 828743702276407316) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1613957) (lf 3211601) (lf 1062939679261163556) (lf 1613957)) (node (lf 11142328850567594852366) (lf 119860189937688) (lf 1062960569982451786) (lf 11142328850567594852366)) (node (lf 15906480331) (lf 9150512902146787754038) (lf 15906480331) (lf 15906480331)) (node (lf 7584210991) (lf 945864786217418822) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892706443) (lf 3187075) (lf 945847188998209574) (lf 13892706443)) (node (lf 101716973740181) (lf 927851484870721564) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441748119) (lf 9298239990318203011150) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880247) (lf 909817289648668680) (lf 16577880247) (lf 16577880247))) (node (node (lf 84628054252200188107210760) (lf 13423108180) (lf 7453367409167124955186) (lf 84628054252200188107210760)) (node (lf 1126004372998078634) (lf 131953878499386) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 68725718491165) (lf 1062972117538930708) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105535) (lf 6567779561946705330196) (lf 2105535) (lf 2105535))) (node (node (lf 12953329809) (lf 9298077826646756917264) (lf 1062957271447273532) (lf 12953329809)) (node (lf 8412634141899923931268) (lf 1135012667535654956) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798631) (lf 860288695843356722) (lf 7986798631) (lf 7986798631)) (node (lf 3178789) (lf 882786897804951572) (lf 3178789) (lf 3178789)))) (node (node (node (lf 891803995751956615) (lf 3440987) (lf 8117513238520078680100) (lf 891803995751956615)) (node (lf 131954281660560) (lf 119852807913496) (lf 1062968267100749912) (lf 131954281660560)) (node (lf 647245) (lf 1080973874617516096) (lf 647245) (lf 647245)) (node (lf 7584211049) (lf 972892981051457618) (lf 7584211049) (lf 7584211049))) (node (node (lf 5570453523) (lf 1335320) (lf 828755796904312874) (lf 5570453523)) (node (lf 101717107957911) (lf 1134992876326518812) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973401625) (lf 105014366601224) (lf 5973401625) (lf 5973401625)) (node (lf 140754200477912) (lf 93465468026888) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 33537051025429) (lf 79170474541072) (lf 972875383832248370) (lf 33537051025429)) (node (lf 68723839311925) (lf 14631370842) (lf 68723839311925) (lf 68723839311925)) (node (lf 1585337443753328672) (lf 909832139095752740) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 8658034801) (lf 7969741118750436147220) (lf 8658034801) (lf 8658034801))) (node (node (lf 88255274414894044026257412) (lf 109961631989784) (lf 115455700910140) (lf 88255274414894044026257412)) (node (lf 127008023044231) (lf 1117010363385823276) (lf 127008023044231) (lf 127008023044231)) (node (lf 1925227) (lf 882810542673657912) (lf 1925227) (lf 1925227)) (node (lf 3440941) (lf 8707836061681529323540) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1400971) (lf 3309923) (lf 765703203097755686) (lf 1400971)) (node (lf 100617462112403) (lf 13423050780) (lf 100617462112403) (lf 100617462112403)) (node (lf 1089990970954113218) (lf 112163608494156) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8255332403) (lf 122610042962008) (lf 8255332403) (lf 8255332403))) (node (node (lf 46732801187861) (lf 1335380) (lf 8707746001783609655338) (lf 46732801187861)) (node (lf 31339772813337) (lf 16912449580) (lf 31339772813337) (lf 31339772813337)) (node (lf 12765696388745191374874) (lf 122610042732552) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 16846250203) (lf 108856349261832) (lf 16846250203) (lf 16846250203))) (node (node (lf 270363) (lf 117657408552976) (lf 7453367412465659838520) (lf 270363)) (node (lf 516143) (lf 14362001492) (lf 516143) (lf 516143)) (node (lf 1876131) (lf 860288695038050342) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 7231925398996240449556) (lf 3285391) (lf 3285391))) (node (node (lf 1035927981531652258) (lf 16912449560) (lf 891820486144081988) (lf 1035927981531652258)) (node (lf 58829174300683) (lf 9297978767246163886132) (lf 58829174300683) (lf 58829174300683)) (node (lf 15772246187) (lf 107764957872188) (lf 15772246187) (lf 15772246187)) (node (lf 3440955) (lf 765702100633337892) (lf 3440955) (lf 3440955)))))))
set_option maxRecDepth 524288 in
private def p39432 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15e411692e521b6076c11287bf04761de43e581f28f073bdc2b990290f0e16543c185ab234a252c93987c30efa224c08c9193234e4c242f286630c29154e0ae84f90e0e154a4a5c57f0af208b497292cb21b51e0e77b85732052070c3c391a70b2a4bb477b91830f0e04648c9839f234e16543e38783104e0ec41d98427095e46847cd803b02f64c44089477f83861efc40f888303ba0ecc34d85d88ae73bdc3c3811923260e7c2ca85af0b5a460c8d284290762207c41087790ef61f2c43b878b110a15cc3bf89472122252c96a918d0b72466c98b52d58afa15dc02e83f707cd466e2bf85790aee071c0e490db224e090c111827d03fd252e8d3857d0af619dc98a92fc928f07142dd804d03e6019c98085d68eff15fc0f145738afe15cc0f1c03d03c515ce8d38ef70f0e04648c9839f0b5e460c2ca85ad234a10a41d8881f0ef2211c2598947129620943bf88ad0f9617942bf857d0af20a540f082c122e63e6c38884af260e1a9c11785690ae6436c03f8225259a00ac11d9091008e07ca4a5c0d3262a03c48cd849708f1251e77b85af23061e1c08c9193073e16542d691a508520ec440f877910ee469c2bf85771bda449c97581c90cf24c5c2dc85bb231a49fc84846e98df21d4a372c6e90e721b923c3c03300624bfc8c141198102469c2be857902320e6c1d09183233616ac8d284390836140c28791a10e1e10c4331894b128e1db439141198b2a04648c185af0b5640a48d28439007e4bc43e48787109e4b52978d2f324e54b56331857d0af2020420c844b083613e48d385950afe1f043bd883f110a175c2b485b90b764634848805d0056034c96a84312342140c8cd847b09363e6c974c17b01454b5623980c9013d326e98187c2823302048d385950afe15f42bc92f110462094413877d0efe1e0c44988ad0f8e4ba408c91a11936106c20f92d50b5a46943878663007a184c2b7930d0d4d4b568d385952052070c9764c9b8232469c97483ab25aa10fc8d091a7234a1c3c1fb86631936325c98fc76d0dee1c8a98ec13d10a6233c3d052d5823246848d392e907560fdc2168c7e8233469c97480811dee4bc4410877b0f16207c3bc884707564c7427c850325aa466c7cd867708f6003406980df224e046401d817b013a03240334119887615142d880410582046298ec0810afa15e421e841aa5d312bc25484971f3646848cd80e725d14bc62ca857d0af20ec41d9841f0952125c978841aa5d315f42bd849725d14c6e2ba9319911e22fc43b5317873e17942ba53158cee19e48cd80f1224d4c4e38784ad0d4d4c463e38783104e0e6c8d3859501ce466c24b83b2a61f070c15b822b03bd4c3614a81e2a617026c0b7817503494c263889172a60f0ec430d930590464c0e4598892a60308ec064865904b94bb697681dc83b707142ca85af0b5640a48d292f303b54bfe2d79028a5fb120c8cd52fb8afe15e411252f9856e4bde38886a6a5cf198c2eb47d5a5ce1f5297ad1a525e708c48b952f1a342140c8cd52ef8efe22b435352ed856e45ca975c6c5025a0bd2974d19b0a06121241bc83725cf22fc40f52e5845a01fc86d52e382f6044a970c5a5006e12bc1da458d8b1a15ec96fc44307854b76344870305214b6e24d80db02114b662d382bb03bd4b5e362812d09a14b5627c850323360e8433b80db08f54b4e084879b8f8a22743cd52bd82421aac09f86d9116b1e9c43988ba8fe70df408f86ad05b61b6408dc7f3119e22d208ac11b0032045294bc07f0135187621292968c330e9c95e45638c3a158c30c52d1a58e0442967c5e50856186a95ec5ff01161062003c007000a4af2966c07f2597090c11252c98222009496380d101354b1e07180e103494b163f488bf114d4b0e2dd92b50bb24ac695887ca88b3195422c52c18ab6195422e5005845e4022396d005045e40da1dec3a307791cae39587370e594afe02d802aa52f00240019296a57b19e413b52bb8ab611623e9c7870fa520ce4338832a5274a4c3ea52b9917e20da95bc3a3078520ae3bc882aa56b001c00085bb03e54a66003800505424a62959c3a30b5e0f0a958c8bf11054abe2f385e520094ab645f87d4a557009408c52a9905a20e2953c0070006179c10a52a58bce179487a484b8efe212a951c00900024a862dc83c8a53f11041e1529d8ef6221294dc5d90ad21a7a94cc3270cf209e23f6c77f0fd920b63bd882ca52f1794201529583960b0c0f14849907622cc42443c187460f02949c8bf111d1f3646087cca52316bc2d69220a51f072c0f1528d81ca04620f2c1cb03c94a2e45f87caa5131fac3ebc8b30fad4a1e0e581e8a50b16ec2ec4637824e04ac01546338c6e15e431952838252049401552818dee053c28c527f80ba080a0c2c557081211620c1c18503061bbc199871b24fb1fec46788c2987b0de41c84a33857e2886072828e94372884519830d0602286a519ca21187a0bfc5194a2186160bf41848a20a4f7139427184d914d549e60a5814f083549d62548491233d49ce0e181daa01f403c939927520820a6489d500fa01e0ab414b82a9203d49de39f8737029a0d0293ac29b05624042939d273201f49d415082b7201d49d6818829d225149ce8109125054a45ea938d1770cc645e2937c471135549b623689b2a4d300fc934526b80760462934c4390785) (q (ReplayFast.packedGroup 6 0xea49b253098b964c220f1c1cb03c528863b48a20a5fb17b49a541fb818207ea1d3c3a725f94bfe1d392fea6431a2c990519b874e466a970c39b25c14b760e892dca5970e9c965477f873a1dfa2c6c03f0b194a062a39280a52b010494a424f870e093a22ec55b08b908860e78220844b073c1124223839e088a934c3a724d10efe1d183be8a2b155c28a43bb87460eea20ec3a70839105e1d38416882b0e9c20a4a3383a228ca22bc55b08ad11562ad845488b7156c22d42f3870a0bca17bc38505ed0be61c282f888ff0ea423f434587060d1219fc383067d0cf61c1833c8407073410141ff839a07fa102c1cd0409089e0e7822685170744145428f83a20a3a243c3a9090d12061d4848083fb07340fe43e7874a0f9a26ac55909a9134e2ac84d289a3156426842f1870a0bc217ac38505e90a4e0e88292851b0744146429183a20a42114c1cf04510fa61d283e887cb0e941f243e1874a0f821f1c3a507c510661d3841888370e9c20d448587521212266c5590999133e2ac84ce87330e041cc53ad8c92061228ec5570a3914662ab85188a2f155c28b451b8aae146a93cc3a724f14e5e1d29396a6c316b4893534d87524d822c8c1cf2699008e2c8802283cf072c0f352d78ab24b5a3e5c1d10f954bae1c292eaa65f036413b932f02114eae09e886d0f4b22e43d242018b9608023dac7b5030d4ea601b83b2a74f04249d2d347076521663fb887310b11fd645c87f4a7471a949d0c3b3273f209c457536d81b22ae27aecf5d26d94e76122808304494e6e3ce88aea53f16ac94f53998c3e18942c9424d8ea609340d2539780ba172c1f4539583a21be43798292a727030405e802aa7234bb49b943b387360eca9c7c7690abd26e623589b8a71b4e3424684a709463ee29c6d38d0936125c7dd538d9fa212bc90450ad968a27bc1818b28a1571bdc2a3872689070ea42414f5fa15642b42578f5ea157129c2518f5a9ebb4e347ae84af21554e3624d84971eb54e2e1b0853318954e262bb81e4a70f126c9055385895e126c906538390ea1ec40b353818ec2138c9b981ad10ea05943d8c81d0f61312e0dc8c4aa6ff051c378847509fd4df637c833ea6b34d648228f45092a41229bdc1cb04864b5400e8220a6f3191c3228592a6ef0524015537590da22de45c88b6a6e706b4299855ea6e34dc44f6830513d14dc61878307164d4d0e2d79342a6df3f0c90c848f24214d9e7f3921f0932493255cc39b006e041c9a383b289071a2c2414ab1a6ce27f254bcbb315722ac41a48a96a6db3d9c85f849921694dae6a18e71093238e29b4cfb523c612648e0448381e2120a625c7690abe464c61e4bbd874e17fc2c94bb398962ef41a58bb28b0b00ec94b40238b0a008c10152df807e4b7a1a0c38306811f6640787d8a6cf2d4c1818b32878701141e1536581ce12129b1c55909e1086e149802b043605541a153618aae156423f535f8b9217143a94277839209da625c35506c2312a9aec3a901ce120a9adc6f906814d669ac8f4709223d2a9acc4ab0932417a449c76d11254d5e3b78398a6ab0ea424153538b5a07929a8c5b9009e176403491ff91161e36433878c8cf747fc22692068b7f16fc33d82d70aea07d43e9888086870e0c1a1534f87061be41a1534d8bfe022c1134c0f8eae1a6438c4bfd8b3617621d7c39b075d28662cd83b29423286c5088a1917f20c3c5fe4a1986060c1c6074a1194362864508830514254d2e0e38077042d07a60e581e8a69316841da482790ce209a0f3c5af008a079a3cec8670f3907a601e81e8a68f20a43cfc80f0f3d4d163a187370b5a19ba9a1c04503c93ca67948f35092e3c529a0d341095a125479653419e52126c79a533f8b02160c382533d8af215ec382527f8b9649fa0fdc7470e8607ec127533b89c6157a99cc76f0e51227e46288c7113d0e463ad837903720d8c1c853378eba0e3a99ac39b085e16841d853338b3e1c4430d5331a55a1efa997c7e90f294cb6972876b0ea54cae1d2855b0ab20fa209dc13b026e3e4a994c137094e041a993c07704294c9633c84a701b21a9c96282788fd322fc3f45323a09a167c827532181e2121a16cc37d05b14c6601983b100ca4c5e2b98820a62b136426f8a4894430de4510531180660ec2986c3a500ae03141f44201839a01741258200a6130b7493f52ff8102105a97ec14f0296105a979c5590c6e00ac0a481a4937311c423289b8a5e320443f1c8cf0fc54bb643587ab918e1eaa972c6f50de6164a052c5f70cad0286050801701494b560e68200a597020420c527f839a49fa8d0c6f70a8e1ca222cc55b018a11628cdc0810835464e40c887190e621c2893c03d03c928860dc8392928f00ec963802a912719143a948858aae0e0c38187528f971a2c078828e8f1715d498c861a8f0f0a9c25780d902111e0e2ce81dc8eff170402983ca8efb49cc3bdc0670ef31f042b9c8c10f15046608c91a283b70adc11881de823316542bf857b234e3bdc3c3811923260e7c2b9902903861e0c84885bb009a076c8c1877f0ef21f2c0fa82d10ef6077414a82bb054a3e6c51091268ef71f043bd878b110a251a0edcef70ae640a43c381192326469c2ca85ab234a17940ed92730f8645cc3be87111126252e212861a83b716ac8d28ef70f06424402685bb0ae640a40e187870afe) (ReplayFast.packedGroup 6 0x4c4aa42c0b5016e00aaa41c6c305f15206359812305b551fe1b6820927d551f629c8168a8f7048435584b6a8f3099416654778a722e1a9e2c359278951d6a3687f910e951ce941802b04fe0bd24a3c07f039e251aa38c465158951be0d681450a4e4d269a4855ea8db0c1c08f86ad05b551aea3591ad0da6499aa35c6cf0daa46c2a2fd45f148551a65f185271531519e09684d4993b06cc09f4a3da8ce32742748a3ca8cf137426f8a42a77f06cc9df54658d561b5aa31c0ef01d60692a30c5350a6e148c5704a738c1e29ca64cc4e51931517e2718a3aa8bb06c41af875d06120e3aa2dc75d0dda14a49f25459870605340d2541181861924a08541b829a0d0a207c14f081e146a65ec53109ca312a4e8c2250c9a506a4e2c9c513a2119c65e49c588e211944e254578caa031422d53f385824fcaa2ac043022d514e0dc937184120d24378814726e20ccc3fe8812a8a301fca27c5f504495136978823ea89706e49b853b58a864ed2a24c45f08da26b29e3c14d26b510462088159278e0d0aa23c195271e0d0aa22c04d03e9510e0cd82f8a8831bb438d543f8e821afc362935d0a3150e629881b3287150f6072828aa87704b4269543989ca4c4e2af93130e3150de16c94358ff21cd20c1c209030550ce0a6817c882310440ab851aa86350bc09f53c3a78605a29e2c1430dde4f140b4542f8f4a1e42983c04d0b764c1aa16c03b013550ae94e87bca8534a74410542789ca4df2a12c03f253d508e9638116a7f30e0c9fc5421a3d63eb425791b8a83f4c4c2af541d86c25022a0dc5ff25755066314940ea82f0f4422b54158c5219ba9e3c225044217fc9e35413a51e07a400b92faa8230f4422d540f8e521d0c337540d81f60592a05c80f0a01502661e8169280f1ebc40c42618cb20982a02d3d70765500e37c8726a803024c97953e982864fa29ffc149029600aa9f4c35927d14ff60d282e9049d4fee0a6934e8d7b1af43a953f98dfa0d049fbc6850ea54fd6320823ea7e7010494353f18bb24fbe94e87c08e031c041a153bd86ca4ef29f6c74306854fae0a193e98dde0cca9f3c5f504454f9661e93e38e364f8644d8812a7bf082419953dd90f6215c25c53b58dee053c9da53dba53a22429ecc03f07794f5e3e48828a7ab0e3c3d3813ea7a74a0c17b53d18e0614729e7c6b3024612e29e6c7ab02d14f2e2bd828ea79300ec04e53c782b2146a9e2c71b27871ec446553c1828e1bc419953bf824204fa9dec75d18794eee2d681e8a773053c28d53b78b960f9a9dac4090a354ece204845883071bbc38d818311861f8c11f53b182b21c0c28d53af879a115a9d6c1ab27031d9c61e48178c9619ba3f0cc3d04721f8440b53718ed230f29b7c45904b94d269768168a67702ec9d65337828605a2994c0810145229640d88a48f471eac3d147a78f4e2062993c64104814c9644d887ea633157c38d9313913621aa988c8270f6d1f663ec87b8a61f21e4434530b8106022c95d53078f021eda43ec18710f94be6324845aa5b316949d152cd8c9219ba964c5390abd4af6078868b0521086e0e8821aa54300ec964424d870e093294dc03b26152ac61cd93069433166494d48d78a664e022dfc1c50b7d23560e4932491a70e6c98c477d80621df2468c4e12579233e9c6936e919b00bc99448c78ec24cea3f9c3070fe523162cf93129183169c97c48bf80662862449c6f5112522e69b88ab091670de499b48ad87364d22451c39b262122862f6932690e70e749504867806a4b62430c5a7261d1e0e0e187828f0f00dc3c3481d839e4b32139c1c904e5075e0e181d687270de41c9423f86fe08fa10bc1c7042d08660e38218842b071c10a4407873e101a1e3c39d078d0f2e1ce83ca85b70df416d41f5838a07d20f9c1c503e507c60e281f084830dfc1204403873e100a0eec1c303b907660e181d883bf070c0ef427b839209ea13cc1c904f109d60e48274871f0de41c7438d86f20e321c5c37907150ec61cd83b0875b0e6c1d643b587360ed223cc3a108f10f261ce83c888ef0e8423b4793903a1e4a40dc81d1035201640e88048ff320743fc47e7903a1f9a0c3c873030d1ebe43987ae901f21cc43047a790e61e9a009c80f00252036407880c8f93203c3e4478f901e1e3a3f8c80f0fe11e0643387809087219c421484d90ce213203cc8a300f1227645188a08fcb228c3f247e191461f8242bc8b910ad226e46388c490bb231c42e4851918e21423fec8c70ff91f7646387dc90f3233c43c4785919e1e12429c8cf10a51fee46787fa910322744564809913a2022059c8b3016521964598864908322cc420483b916620ea321c8c10c8520fe460883e8f7722fc3dd4777917e1dda423c8bf108d1cd646b873490ff234439a487d91aa1cd243dc8d30e6921e646687348c87226c321457590fa15d243bc87b0ae91ef643c85748f7721dc2ba47b9910215d23dbc87f0ae9061e3dd81868f671ee40c347938f7a061a3c8c7b7030d1e163d9818681671e4c05940798f2201e2009c78500251e063c080128eef1ddc00941db8386167c0ed539d80864ada198c37b06610cce1bd8332880b0e7c2024401873e100223dc3a108f54e3e0e7939ca53f0e8c94f537d83724e3a9b2c38326f94d5e1c09356a5bf0e8c96f43c387460f0a5dec1cf17794d6e1c1935aa697))) (q (ReplayFast.packedGroup 6 0x9c61c283871b8a35346ea81fd04e2160401c8383070e00741148ce91b4e53a4116927284e30e141c381fe84df0e0c1c28387051a0a2c2c1801f040909a61348e2f1ad63a2c6828d111c8e013c01c8385070e09c472a81ff07060e1c2c085b304de088c6dc42719a221d440d08385070e07fc2c0845b259509a671d827119de09a4683426b864e2eb2134c26919ee537413585e719cd09ae1348cf707f21a041354d01a53a175a135c039070a0e1c0fe81ff04d600742c08cfb1056106c40f8503076210cc68043f984d20e6c61a81c90f7a20b4135cd11070a0e1c0fe81ff008e00742c08cf319ee1064225887284d300e41cd8c3503920fe421485e50c0209ac13487b90f9249ca61acd110b7233ca300c74707061d441c283871c9216043008205003a0882135c42929a509a61c1838504d609a461a4e4987060e1c116822319cd09c671d8cde84df179c1cd81c907060e1421480770762207c3dd877704e209bc61a4e3b9a22537c70f8d5b1c9200e4a708e3b08520ec441487c90f060a7470154e180723444a6e8daf045a538493954df9a221d4439f94df1aae35bc33783f10cc610bc64254e9806653863e388272669537e2dc804f0062537ca7094e78f7e1f1c3e0882b0f1a4a74a72c87300ce538e23485d6a9c31e0c14e8dfea9bf5384a6f88a2a9c300c42dc804f070e0e0441488210f1e4a74130c06704c2175aa6fc42f0062013ca6f882b10e653843e3878d08c6019aa70c783053a385aa6fc0310b72013c1c283810f121efc44180690f06176414a830d0d920c746fb54dd87060e1ca6dc5ff011608a26bbc31b070a0e1c6bb94d78aee07faa6ac031054a1e0aa53c4250c2d4fbea1585d8a59f4fbc2eb4d9f8bce1eea6cec79d021136662f684029b23006495b4d779aee0c6a6c1c84b27362332425c599054e360a418c84b106136362ce93f10f05361e3bc927292b702c40c3495992b20c144ad4d838cf253226bdc6810f7535de1c283871a8b4adc00a81fc9a230e141c38ce38b960174102479b806a0abc09a879a9963160400e820498f717cc8cd431b9af6344463d8d991b22361c021831b196210c46cf85ab256d32c66bd8d111b22361c18d8043256e36446c3831b18f61d1c3a8873f0b5636743378d9f0e46198c6c18cb0863752bc6a2831b0062338a18dcd911b0e0c6c2228d9e863736446c38c7b1b3252bc6a2831b052a10e46c68d83259e52d41168d76a59f168c0ef8c9b259d360e63d8d990e2a360a6d1c01d013936561c3838104b1364663d8d99085a535263dd4af1a8a0c6c14a8c7b1b22361c2d4803903be1f1c41383b11b22361ca6b8d7b1a2210846c6803b02f64ca26c8d4d71af634443a881a10e7e1d34021939d253e368c2bc83bd1b3e36743378663294e10946c692cb2336116c28183eb1b22365436f848d0d9e3332a53cd7b1a22010c94f8d9f29ae367433194a7273a165463d94af1a8a0c6c14a94d98c2e22643e481d8a9af535c2218d86a9af107ca6acc7b295e351418d82950b52534e01c81df299b1f1c41383b0a80f501c0b354c78d9213da6bdcd7b1b4612bc6c394c70b56367ca538579095a366463d94cd1b3a1f0c981849b1b2252bc6a285a70cc6185c20f84251b1a533e281919aa98f35ec6d184ad1b3212bc96f8d86a98701dc2f684049af7530ca6687c511020c6c14a94af1a8a00d43e3879d0212533c6d194c706360a546bd86a706ca360aa68c34b06ca315aa67d4af299e3512a66d4af1a8a00d4a6694cf8b3a3672a66d4af1a8a0c6c14a8c7b03bd532e1ce85b90f75532636784a70d49531e63d838115d931ee63d8d82a98b111495b54b9885e186a6bdc679297235eaa61c0db01b236446bd94c187060e14a5fc0f10d160a4aa5ec5f30c5952ee01f92b6a9730e0c1c286710cee0a4c0788d90a94f179ca538d76a96f11141df54b18006001410b928904f131eea578d45046208aca584c3b98f60c1c61d47e78fce1cd2a5ac383070e35faa59c74d0dc152c66cf94ad1aed52be3a8873f070e0e0412d93610cdd52b61c1838727cd52ae1938bb4a9530c14181810727361a92a53c383070e177c2f2822901163632a52c17b24d5216642c94808f37041c3cd8782a94716e402783caa93f041c3cd81dca92f16e45fe549389764d72a47c68101be11e25fcc0e7022d0c6e5fc8d7b291e0c6aa48c8810f892fe65fc8d45070a0e04a4b831a9aff01fc1104bf9a50e35ec0f38d87294635fc1c283811b46524c688949f006e12bca528bf90cf209dc3f787e90f3a229c08386a5061e5242943c383070a0a34145857b00324a1aa52d48f054e35eaa49cda307060e141c0943d0636524c6bd54a39b3a16742cd8d4503ce361a6bfc38507020c646bf54a18cf21a92a4fc383070a034c06c828b1af509860648260a92b216425c4d7fa92a0e046bf949d93ce0c0c589549b870a0e0418c431b9b460e141c08d9d29322c8c18d86d11afd526639f83850e9a0e0418c86e0a92f0a64a485495a91e35ec1c283811b46524e14d9491863235faa47c383070a0a34145943d0af6006468892871b460aec6a2547b89c251ea4d9c37b0dde21e24d6c9b308e211944d649b39366119c647548da7ae49ca9fbc68927ed1c6e377871aa9170134019806929134c5c1d752bf834a518c95f548782b21c0c28c53138eb6) (q (ReplayFast.packedGroup 6 0x1a4422e859d19d230d401892730f7e1f1c3e0882b0f1a4a7472a4c359c8e1a4422e859d03a60c6c6798d07186a20d43e4826f03b133ce22e8e470bd61a442ce80dd083e0c6c93987c7104e0ec46778cf31bab09c46ea4ce98bd60c6c6888ce89cab16e402794e49c9b00941494e478c06391a64dcc9b0c2d20b6027882c8bd703742f584451c8f1d4439f866f1c9938fe2dc92e69c47019c67bd1ff0bad314641583c88c031a4406e831b088a10e43008d068bd731442f58cf719de117418d8d111c3e16e4348859d009e539c9394cf78bd63144348845d0b3a33dca4692a899ef17ac628869108ba167467b81df053a33b267bc69108ba167406e841f299917ae62885eb0d2211742ce80dd083e0ec441487c906363144348845d03a609bc3c145eb863617ac348845d03a6037420f8d111c3e36b41168e33087e09bc711878300ee17b422694ed0f7d31463488039006233bc06e844518a130d618d845d0d2200c461a8039000203746888cf31c3e10fc4168e2299e7111406e4c518d2200c401c845d01ba0c6c6888cef19e6341c21c861d19ed2fde1fa83c0905b11341e4445d86363444723869103a603743a383830ea206840cb83870702341401894f3105a3a2c2228447087e09bc717851b08ba39541f892a9089a2fdc6468c5b18a220a40dc87c926e2077a416c691063620b411693f0905b3414a79882d1c5e4aa441193032546037420f83870702185c32c825a905b4a8c18d8d111c8e341402780dd083e10e472a844d29d636e403b840306360e141c38839105a38fc1e454f38d22074c06e82690b46111474554eb8bd60c6a9f8c5eb1b714aa6348803101ba107c1d852a38bce17946dc94dd1ca9356e19394b08d234fc4348461d889a187495492a28d231a4400080dd063634446b58d5b19be355ca7585eb1a9153c69b08e32a9df16e42eb53db8b2e16e433185d727b6185aa76d2b908051a4634880dd063634441c18385070e07f40ff8047003a160411493f11ad6356c6a48d5729d7107c21c84451abe35bc2f2844d00ee21cca6bd2a908053a0e1938b3e8d230c6c74186911ad53a0e74193f18d220c6a741c38706360e140ff85b30b36037420f83b110424a7472686590ba635463648d509c9b0e1c1c0825a95631c3c5584e03a99a077266fc0390066337a6f1c5890451371e06d94c11cdd36fe06c80db1a9a53046b14daf856207726d3c03307664c5c03340dd86361a4406e4d7790661eda3ecc5ed0fb24bf2694c033105220843c7929d00d20c1c5fe4691870a0e1c3484cb19d2a12a47414691a9ae1a4239ac5810c691a461c2838703fa18ee00a81e48bd70e0c1c28387044632c411040dd9aee0374134c2690b3a166c6ab42699c5e16a46b540dd9aee0c6c06e826887971fd43c842699a22391c71781a1070a0e1c1c081fd03fe00742c0825b25f210641f88e55089a108463e40dd863635dc1e5826f04d2037214bc5810c5909a618d8d77052e1b241c2838703fe16cc13494ec852f1b241c2838703fe09c42d9826919de37149f894d484d300e40ee87c1253a2ff206ec31b1aee0f2c0e1829704d209bc72694ef073600e40ee87bf0f8e1f0441587e9104e4a746d388a3117e12bc24b8de329d62ff42eb86cb0d9a1a443dd863b1b7e0bec18d8d1106ee52b46948daf057e17ac6e38e030e6a0c9c3fc827904ea037416d54eb870a0e1c71fc5b303fd378e6888de30b7238fca6082c69bc72ff42eb86d11bc636fe02794ea9b4f09bc1e58d11070a0e046798da7064236faa77cd7729de534ea6981dca9df1f0494e831b1a2235dc70f85b90bb20e141c086d10642377a726c31b1aee0f2c134826f1c9a22343e481dd03b200e4a568dad045637fa726ce4d29db35dc71b54d3806233ba726c31b1a2239342dc94d30bad53ae23083c8a9d315dc2c08630a9a70c6c6bb826f079616e401c81dd0f8e1e343df882b29a6342aa70c383070a537e0728292a9a7013c0338469079122d645a813c87970f2c6ab549d8e261a9aa4cc5f3259535461c2838111720c846a843cb9a22356c6b58385070e337c0fe81ff04e2005400e801f0b02160c1e58d4c9af7220435243cb87060e1c1148d490392013c2dc839b2932207c41583c90796112c259841926aa357c6b185ed1af552661cd88bf1ae612a42578d6725c63432508c50308fd0a5e14b826f142138eea4e8b0e942335ac1c283811ae6526459186d1063a354214bc26f1a220e141c382971c8e387c726839b007228443648cf303ba1f1c3e08827253a22fc5fe8497095e16cc71f8d29040a039c00a8116942334441c2838116461b4418e8de2852f0a5c71d9499070a0e04508831d1be54db6257936c9c770e141c083191c75369e01c8da703b9392602780689c7716e401c873f0e9a1b845918dbf009e07743df87c70f8220ac413929d07920ec423085d69b7f342c3688cea852f38bc67785b9070a0e0401881dd0f824a742ec86c914220c746ef426f852a09bc6df8d4d052e526c6a84297852e354a6dfc2951b7e38ec14c8e48a92f005400f81169c93526c6fd4e3b84de375a6dfc29504de0a94158949b1b7d369e3e0929d292d33a61388dc699cf50140ee427187060e141c38ce903f909a61c18385070e09a41388ce719d3007c149858303fd339e1c2838703f90fe6027813500d1) (ReplayFast.packedGroup 6 0x34343e986009177220444a47d39ae61f4c2d2803b052a354c3a383830e7e0c9c45d80d317da044c0bd872718ad2fb61c183810e26359c0bd8aaf06ca312245dc3270cf209e43f787eb0fd221343eb88a711751f4e01d87d291771a9c38387110e2635bc6b3817b11764bf46af826f09f2140c23d8d62976703d41664ba9887a533a553c2790fe21ee2468c7e9100d22ee1c1838111762acc1b18aa891770e0c1c0836106da3132028c1c500e20144009484981ce044a3e9c4970952358c6b380e725c517561c18385070230cc61b8365154d11763e9882880c7018c2ea845d1ae518161ac8c488c0352d46a4445d80c653042ea88bb0c020a546ab845d29c234341c183850526006406980251ac6125c33b86051aa21a92302c037092e22bc3ce882702124b840ae841f01451176a608d63092e19dc14a839b0b1211746a486051ade2ea44248bb30d4e229c423847b09f2466c6af85ed11a12ecea608d630cee125c2c4845d1a922ecc424c41f088e10fc6b38d5f00ee17b427d847b109210125d4c6051ade53046b184970cee0a540028dbf1a1a354c5d4882511021a9c38387131ace111c2f54ba98b12358c24b8677052a0e6c1da841f17521a9c5d9c7070bd52ea6453803b08ba35243a3819711a217b46af808118f64ba428c48d181ba07143dd85bb1ad518162c4845d1a9253046b184970bce18140028d530e2208bc4688827085e0ed2302c58908ba35242f394c11ac6125c33b82951aa61c4411786a711a222ac426930308f64ccc27c841f0c091806a608383070a0a2ca1e828d0032034c012860091a3225ca5c46058852466c6af46019ae6358c6ab8d0d093200dc338818f032e354c15c86050c0235bc2f584471ace05f43898163154918163a3873f0e0e1c9439386a7088e22bc051879d02ba4b6a2eac5d5250d1806257803707060e0415c87110d22301c60888af069636722eac8d1174e22eca608295057a2ecc2ea8ddf1a3a37a45f68dda8bab2ecc15e829511a22e9c45d94c101ba07142ea8e271a4a37fca5a83a10cee1a446d688a70bce1eec2dd8e2e8bab0a5406e81c5073617546978d210cee125ca5a87111a2a1a9c2f388a70f7616ec69c45d587361cfc30187470e4a0a541c2874d006e12bc2ea8e670cee036ca5a86e11b72384411787110d2218144538be70c020c145d44bed8d2222bc41388a9885e4b82302c385070e0e045f994a917d9175639f86030e8e1c9414a80dd038a1d342dd86d10dc2175433b8e090e222e5a2eac4af07361a9445388af11521eec413929d25c218142ea4bb3857a0a545d388bb298238dc6a08e6f1bf6371c24c8d0b026a2ae2468c8d126c23a52468cba7117653041c1873f0e9a0e04a7893611a7a39ac01b84af01b619dc5d98df70566385c37088d11d152ece15e9286974f0e0c1c282c1287923463688bb30d4a4e6c08448bb917616642d28e2e917738dc2cd8e8e80c7074c13480631b29203e00c8025013d14062f3861684c3007404f42118032009404e406384c2084469c8501101e084406e803901920abc0ee87c70f1a018c6824501901e098410888bb007253047338e8f0576140245dd4c11a5e350424b80c901ba33740268da6901f098410894c11c4e349401a8ba71b2a38dc5f7850183ba19dc24d80db074203740e283770f7e1f1c3e288470f3a220423c847b25b6041c35286a709c21aac09086ed0a5a05140d387570db2234445d804d101e061c3bb80730a012fbe064803501ba07743e3878d19de018e026813500c52e9e15d8e369183179c30d835925f91a4624d867725ed098610882611c5d180606e81c507060e141c08ba71756084e0f782130f7509861c28383287a0a5401c8261063b22c43e481dc84c30e141c1943d057e0a54a7085890ce20394a60803b04c20c7422e8e8f0d4e18046d5871325c636d2300c6c9070a0e0430088b91bb5180633882950d4e1c1c01c886111821f1c41383b5083e3a2c2f5c57b0b1218d222ec383070e088a18ed4c1070a03941308039070650f414a94e10b1219c43a3819703ba1f1c41383b50d4a107c18e85191d0e466c2138e5a863b00ec97142618076098401d849709524b8c73142619cde12449718e86842303740e28383070a16ec130839b00720844a7080e5287a19c42c4857b052a1e0c3df87c70f821eec413929d007603742dd87470e7e0ecc1d885d7083e181432c811302f61c9c3168cb086371b44352421184c253041088d2f0636125c6a0431b80720e6c06e85bb070a0e0466e804d117e207c414882125161f2494e81f50f062ff418082950d920c7468e421184c200e410887830f8e209c18d84af07650c6e01c8783298239bc3e3882709320eca108c26100720e6c06e85bb298207141c18385070e0a5415d828b051a034c01286710b1208a46dd8e6f09320c6c93983b3103e1eec106821117dd0c6e1cd80dd038a1efc3e388470f76209c23d85e70bda0ed427c8e951cb6107c63d426187060e141308295287a38dc15d8d2484df10fc63d4261a9a633bc3e0929d0f8e1e3406e85bb070e0e04026803104c103763488c3501ba00e4018860119dd037672385eb0636375406e84450d2211742ce81d301ba107c18d826f0f061efc3e387c110561e34413929d19d20ec46774ce98d2211742ce831b1a2239549548e1e986b)))) (q (q (ReplayFast.packedGroup 6 0x29b621e92fe94c31c1c2a54a5b80a617041e4447781021072057c5590aae3a44057841f08ee38c453385a514b6395c74684271d0229842a6854b02ba05ec3838d3b006e38dc5268e6907524c849a68dd30ce2391a526c6771cb64b6a057c0af1c6211de42f8e8108ee3a443a787450e7a156c4318e8d0e4619bc3878cb908ca333a431c03f0b56531242fc03f253e297a402c5590aae12049a6801f0b064caa23bce9108ee34ec24d84ad1cd23a042c6934c88ef3a4470f8e6909263a047478a5e815f3a4453080af08ee29b46fa447788ee39dc39e874b05f6385a23bc0af007235b401b8d3b1d22169439e874b09ae1b7c1d68825110229b46fa86d31d0e1a9459186790582374a057c0af08ee1b249b184e91ced11de74888050cee11dc2d283b5104a220434f885f10c63a343888e1290c71c1c74084471499217e27d870f1cae3a3421f8de8900b11dc74885a5076a2094440881f0fd220a40578cdb0ab2155c73483a92642374c53786790f3e16941cd82a70f0e036435386a5034e05146dd827904ee14b427f8359023e217c43187f5100a1e4ca36805127d511de74885a5076a209444088290f3e15642ab84771cd20ea49908dd30cf239bc7408e1f1a760a9c3c385390d4d39be7488825110220a43cf85a51cde1c1c2ac855707524c846e98e1f0a9e34ec0ae87869cdf3a442ac855707524c846e986790d3e1b2466184f11cdd4b8e09081b309be1d6c954d3ab0abd11de74885a5076a207c423867708f6036c69d80d308ee09b46e9873d0e96155c6548e6f26c61b8415f81150132045a951c579044d2986257849714c234ea52fc7450e7a155c2218a5ea50f4bbc41247358aee1cd271bc295057638da723c2a70aae111ca128e470a961534718870702ba1694353939b0f0d3a3e2208e8b8b564e72743c2ad1c2539be2ab873d0e9639dc36f84dd1991391e2ac8557095e126c7188e69253e00642404cb1876a4f5c61b4a6f9c3e34ea532ccb11051295e2ab8adf0a4e332a524c5570ab6022c2ff841c882b10d420a4961803a026a057ca571cd2155c72389610e0e153c524844302f602bc71884991a75295e5248e471c3e34ec22180af14ae38c2057ca491c8e1d3c39e84470cde02ba530ce1f1cd129362ab854a92c32584524ca49149a391a52fc7250a9529362ab8a4d0a9510562ab855b082e105400b8579256d296e53384291cad296622f8465149d291e523846b14b525865248e470e9e1cf44b08d3b0cde02bc52b84431c6102be2ad8a5508ca2982056c0ad015e1dda4b0ca4912c2155c70f8e69149a29bc23a8a64949b1d1439e87249493391c22385570ab6292452c845f149929266f48e5714be25842ad8e1f149211d47344a5f9a7639bc6f48e571c8e155c2ad8e91284a38c42578a5f149329241fd8a549cdf111c7234e6b8ab2155c7044e6781ca045a731c7450e7a1c9a72dd39b0d4d391e3a2873d0e4e3a047238e810aae29bc2988a5e9c8f14942908a649c6f4eec6b64e2f81624fd2536c039006e35b494a8d3a82074d1c0814a6981621904a264a678aae156c97f4a57895e3a42525c767071925862ac855b14ae282c4b0846514d1258652585590ab6295c2ab8a670e9e1cf433784670c0618a44b08a6d04ae149451781b906c636fa525c55b0ab2295c2ab8a6725fe292c1fd8e569c4f361c0364e1f8ab2155c7084e178dc24d8a708c0e7090134be2ac8d2f274538261d493209bf70aec0ee4df78d924d8a6f4c5570ab6377e2f984148e3b1d6c38e4ddb95be37562928ad89b8f1c0c0ac83429b830d941ac8a229b7f1d7437693e49b7719fc37782789b7301749db4db58a621a5c46393750dad36aea388abe9b3b1dc437346e98eda1ba26cad4290bad35ce36a85d89ad71664a644d67864a089a6b1c05303e5357e35694369aa71624113484d909a1fba6a8c7710dbe35363a4866e9a931c4c56f4d3d8bea18c269cc243289d34be36484f09a4b160496a4d1d8bfe106a688c4f71a221dc43a94d19829e1472688c4f70d7213ba686c5e50cc6529a683c5b9009e0f22416c5b9105920c623d883110e5341616e820299e71be43924cef8b765112674c5b90bb1337616e828e99631e7c0834c7b8e821ce43924c578d8a519a624c3f707c130de01c81de97d3037c14e827917d2077a61ac02501451f363e687c0986709e43c38bfb86b21a9a5f9c5a70cf2077413b8be98fd21efa3e9c1ab28111eb645b87ac84db037c340847a8427180403187d31b8237fc69080390b520a8c0ee87c7104e084c70b826d085e22b2136c26d1a41084e01c85a91b82348415181dd0f7e0e6ca568dab059a084c136c4af1c35084e06e81c507060e141c38bfb180a2fa41368212976710a42f2861a845303740e28383070e07bc0f687b90eee177c03782288fa718040318bb3059a018c6e2829d070652d43e98dac97df04dc0344bb3859a2eca5f6c00f04f12ece1c18bb317de346414e8c05064e2fb25f7c38307020ad46028c0d06922e825d9cbb31a3212bc6eb4bb3853a2ecc5f684af17e616a401c838307022fbc74a82310bca10a40ef87c32606186c5cd834d17392fcea568dba97df36eca6e8e5a97db52d468a4bb3853a0e0c3e9460180c6354c6a68601054235ca300c3831aa6018c6a68d570c0252d46a487d3864e2c42300cd4d1766) (q (ReplayFast.packedGroup 6 0x1a9c09086cd0dda4f726bec1e70ab2155c240801f04060c4c2784d798ab2156c1f583e099eb058c3898a4c99cf33d4537c5b90b7629bc6738d5d895e3692673c5b90b76339c6d24d47803e080a69fd3631b2d34be16882dd1b92036413b4ce794de00dc2dc85bb0dce365c2b085691a5d336601b83b3103e1fa406c827728da2ae266bc5590ab633649cb8cd694df16e42dd8561128a1ef46248e1f007234b46d2849719cd1b9e53785b90b76369436784d70e961cf436f86e714c529be3a584d70e7a1b7c3738a6e9a6f208c698d3030c25346e0bd81148dcf16e42dd8da50b7216ec24684a71a6234b209cc5b90b76346c6cb81391a5a1b9c2468da48dcf16ec2dc8cd51a36365c36a874b0e7a1b9c5c24139827234c670f87bc94d737249cb8d7c8273346c2dc85bb1b2e335409c874b0e7a1b9c36a855914d613645314d2d8ab2156c6c993971c8134ae24d8da499eb4d0c6f44ce58ab2156c67a939719c9349e2b081dd0f824a7433185dc9a371cf42ac874b1a2f1b842784d139c0a15642ad93971b0933562ac855b1bca4e5c6c0456d8aae09bc2b68cc10e8a066466a85f500fe344a66ac0af128a36942cc85590ab6345c9cb8d5d1c7a37246d88cf503860e7c33c85ed19a9345e2cc8d471b1e35f46bc81c3073e19e42f68ce519ab1ee43e494d48adb33043de8945015e155c2d9856d0ad616ec2dc8c491b4a09bc6fa8cd51b1635f49958047003a339401894d50f7e345c6bc80770eee037c70f8d929a2f1d140cc85f51a270d041134cd5815e15642ad939714be16e46e482a50aae09bc6fa85690ace36c403b8e05064e08ac10b94b1255a1efc4304cd1857e399a667d28b0f1133063de8cbb857e0394659c03b022d31e601c8ce6989315642ad8e4e956301fc1124a5f8bea207241ac78f106929266598531197525462108e5290ef16ac01f94b68f7b350c3de8d3f015e2514687887710c6349a4a6c255013d21de2ab826f1a5a167401c8421076220a43e481dd056e348a3dec0af128a343c2ce85570ab6297c6a187bd1a5a292497f894d1a2e107c21e8d27045a34dc01c8ab08f7b251468781c3015e167452f8e171a8625441cf887726061ef494e84250cc6174c3098c490e1e349c42f8d3688ef155c2ad847694bf17942f38d2d1492345a4eac03f078125362ab855b08724bfa4a4d42b0bad25161f6894526c234fa4a2c3ed0c0625244a28d269293297c4ea494587da156c2ab8d43129a4bfc69685e5073e254405785991c2e10a463c89490cc62514624494987da156c2ab8d43129a4bfc696842918f21794301839f12a202bc2cc8e170e8a1cf432c8c491a461c944a44c7987da156c2ab8d43129a4bfc69685e50c060e7c4a880af0b32385c3a2873d18f219642e988831a461c943dd89498e22252263cc55b0aae4bfc69685e5073e385c3318945198125361f68951015e166470b89d50e9e1cf420f843d0886111c6968d271a7e19bc1cf85e50cc625343de8c49199d25362ac855b038a2534689844d1a55312643b87b72606209c3098697075925462ac85570cee19e46988e091a350fb64ea855702f60fb4223854c87db27540bd85570a9a02bc4ea8c79252a387c01e841f12a20fb47368e97092e19dc1d6882511024bdc94743eda52a1d3c39e866f0e961b849b1873d0e961b844ea8443007a02bc2ac855b1bfa33441f69389189133463318ca092a31d3c39e866f088610f40578c791c3e1d2c71a8de91bc238a47128663074217943708e390da219dc4a88cc18f76220c2e94c798b2e166474b4c4387d60f025f3c5e50f752b8e0e385971b3d27563a2873d26c21c8c9b089d515c63a5c74487151c392b8e571870f0e263862571ce850e2238324eacae326c202bc39e874b252a1b844ea8e851d1237c43688be71886449c2bc881d1b6e08bc7064c439be2067c3a582f71b36310c1698dcf01ca0b049e593f293ab1cf43a592950dc202bc63c8cd51c3e36a44ea8e6f0a4233424eac0af0aae156c27d8dbd1c3a381c36892ff1982025c23389d49b7b02bc3a7873d1bba3a5c72e8a4927e236f26eec6d1092633426d4cddd1bd636a427d8de69b5337e4057874f0e7a29246d493f18cde08bc3318be499ab155c5c84c7983224a5439e83990aae4fc4a048ae119aa31e41b093f51bb950262938a8ca7eb1b4470e4cd3861204f43d3838e95c734dc9b08d3f1a861c3c3a2873d0e4634dc69f80af0e9e1cf40c881990aae05f4337866319a62b8a9f8c55728d14fae06f8681154d4f96012801702254ede2338bd8a6eb50a45fe5371a8520ec297bc29505861a943688df8a5d30104947529f8ab2156c2dd85b91c953a46026877c99a7149c6694e8d81be09e2743c44d14b52fee1a88bfa9d03333c4104e778b7601340f94e718b3a49ca725ce4b272e3682737ce710da237aa734c5f5044d395e02093529c9f16ec2dc8e479a8e4e5c6ae4e3795da38c60dc87690726464c9be4e178ab2156c2dd85b91a2634ae9cb8d2a9c2715642774dfd9bfa1b443678dee9bfb39fc36a8dfc9beb15642ad85bb0b72363c9cb8e3c9bd315642ad85bb0b72374e6c493971c41365e2ac855b1b2e4e5c7214da58ab2156c6d293971c9d35b607282909a77366c9cb8e4499b717d43174ccfa53a174a61bc5a9186d331645b887a94df13a42ac84df1989) (ReplayFast.packedGroup 6 0x464e5748afd060e278a6fad37d232637d28ffd1ff00cd4f76368925ea797009404d53bd93c6137c57b53ad8d5a1b629d1d3a3209210ac82153a3885210cc82c536380664d8a9c4d31125c14d8e033934da62e228a998c14d06814cae21e92caa643331436c52f78d320c2c8bd52e795da2bfc1a68aeaa5a701fc04f4bb997a22ebc1a68bb8a56b03a4147529f8686506c0aa80a2999f00cc0268e77199e019a940cafb16de18445ca4e97806e12bc33c92d89ce308ec73b4e6f8b76175c441888b2516209c95a83b09cdb1fa413c4e5d8cf2036413c4e53a51639da6cacd95076111766f2845d1ced393e5aa836d14f9392e15e83409c8f03645354e4595fe29d41b28aec9c8300741124e3f8af615dc16e8d05003e0a4a464c75d119138f61d093ea949b126c5264e298b4653625f4c68117d11f661cf87d88637166418d43f3892a0fca710c59725cd1a4615c86909b531d5c6d44e1f835a51f270cc75b28711046381841091ab0a9c46a4e178946372a6d0c5a11b4134b60768d2c99eb06b467a4cb18b5232c2433c03510cd384e2cd93a88dd30e0c3744e078b2e38fa5d9c5a1176534362cb8d0c92b70dfc4ad4c9989d232626f3c5a91bcd38161b093ac9bf300c4738440f8a8a103a6fbc1ab277922fe1cd88be9143071c4504df58ed20e321f6c0f507d937ae05d92f89bd3155c9404de780720ec26f2c59b1145378601f8439265137762338b669ba712941d94dcb8b4a0eca6e4c503083536f629094269b6b103405f84569b631b14a1d4da989c636d26d2c6ad05b1368621483ac9b3f053c28c4d938df6364a6cbc05b07c5364e0a7847d0a8a14626c8c5f70839363e2a284849b17170c1f24d898ea21d242ac812b09a6361602b81a49b0336047c3829d1e91360615a829f202d35f60dd80b7034935e625484af1fc5359e18981fe9abb16ec0f94d3f857e05f2696c199032e34ae9fb82909a4f156c05d81a49a2f06c409e4d13839a0e942e592e499eb149c2af4ce7835606d40d8895499cb3394219842923a533968dd842b236928b627285331fb5284e6728a13181a03e45164a1381fe03ec5094ce593ba2a7407e8ab699af17fc04585490a8e106a66ac64d0b2533260d68769283932de044850b083532c601c8cb0988701fc1134bf78e761d0c3914bf38ed61b7a464c5290dda5104a2d88c902fe502a5e1c1bd073129be240857b1b210f0e2d783c294d719e413b43c7889a0f1a51dc4651785272e06d80d91b95253e01a92d303b9246e5ba8465170522262328a8290cf0abc0ee48598ec251ba3cdccb508ce272a23bc1c310ce4cc445043fd87e213ba1fcc02f07f1008e011859b10b2165c431847687e70ae467a4023804615b44a283fd07e61e6c6ae88588f3725146bc8d971b161cf42ac874b1a2e35e46cb8da5093634b49a685831af90fce011856d26860fca34fc5af008a2fda1f9c3fd004615b44a28ce510b21a7c6cb83f3026e28ea34fcce5004615b44a2802f0e7a15643a584f10d923694370869f052a0af49d1867914d51a7e34f82b91a251a7e9d1891b19cd0ff66d288051a5a008c2b68945093620141fe8d2c882b15dc89343fd87420ff436486cf1a7d0ff61d28ce70ab615649cb80230ada339409c873d0e960ff436f85d91116209c45f88590b5e011462143fd827217642ad8cb70aae33244a78ce50272220c44588890f76209c44083fd117e1a7c6c788590a4a10546cd456d8ab2156c72344778ab2156c725402380461ef423b8e1f1a5911de67280310b3a070c09c83a11b4a19dc2b68d8b08ee1eec3df8a6e88ef177c23b8cd71c7915b66d286770742008c3cd87bd0b3a070c67281390e8a1cf42ac855b272e2fcc2b687bb0bbe33543e38827117e216474785ab088a1c9c31a4cd599ca00c42ce8a6f94de07722b6cce5006216743df81dd056215b466a4bf39b4a19dc1d0859d038604e46d08d270f76220c5f94d278bbe179423b8d8e97e7167409c92e71b4121662ac855b1ba51e6e3de85590ab6387c696879b272e369424984971c8a217c710479b8f7a387c6968d8b1b4a123424b8d971b120fac709402380461e6c6958d2c8f3715642ab8481269a369400f8583095a12bc9958e450b1a3882011cd271ace365c67280310b3a36040ee87bf0f8a1fa442388810f36527c6c28cd50262008c5358d931b3e21645f98da49b3f15645bf485990b212d26c9c68104ee11e4a4086b32929008e16e80231b4a339c6fb86a49a4f036c06c8d271a5a1a2c5354d859b163394018859d03ba1f0494e87c7104e04e42ac83b30bb2362436483eb09e9360615d8da49af3129c6d24d6799ca04dc2ac89f793ee13644fa4d2fa59e0772693c5590aae034c06d84871a59339e2ac85570cee19e4696932114d5335e2f6881d1b61312624d86a48dcf1fa40e487bb04f2177c6b341398dce16e42dd8da5027225146248a6f856e344a09cc5b90b76369409c86e7052a16cc15d82a7189229ac5378015251d29be9958d051b1529ae2ac855b14d51b9e2dc85bb0ab21b9c6cb8a6f1bd2339466b89451892218c01884f1253e1b246934cd78b7216ec6d285b30dce365c5378de91af2362c09c8cd70b6e16d42b085690ab2155c0178ce7189207743df87c70f8a1fa4423879d110234bc6c08d2d1a8e12026c0c0db093611e4083847b0d4a))) (q (ReplayFast.packedGroup 6 0x573e1048e2e98b7316c62f55cd8ece0e4aae5c5a9254d57262698a3cab8f03940894c5b88ca316a9c1d3830abd28b607d8a2cab8b1f7411b540d834e5032adac17b27f656d2ae1cbc7158a4e2c64b489d913a19a2ae0c7670cd156fe39d87490dc156f62048456ab77082486a55b9811e02549414bdba6ca2f6c9ad55b78a9a55fc6e395b5ab620b32ad9d5b3085a108c8da55b3a3a610848dd55a38e860544ad18344ab63568c14955af85260b32892c4d722494c4e34b84e30a624c4aad6d2bd18ad560e02981f4a5931d5c27492c8a7d30c342748a0ca4fb49f49f4512598ce28f24b3c1b1034e259a4d5cf91224a0a8c810471791361c5a4d4d5a3005526960788484934751244d5496384fa560c1a0495992c6256418783071345258e4d4896306062692ad5c3db00bd56a63d7816a9b0f361c0344da3802a368aad3c18b05ed5696140868c9d1b19e4746541f8a72507aad1c7510e9e03a4a7355a18b560fc2acfc4bb07e156762e183e8ab370f3427855998176115aacbc033006200bc7a24c41816e017a518c5a1085e517a50fca1f060a28c261dcc411875075e018877b03ad56560dc81ad03662772ac9c5270a663252ac8cdb11479563e2e183e0aa7715dcac74c67875254ea632cc6708ca11ac632558f8af2195aac5c5a126c54bde1af92f6aa3301f403d81a492f75464ac5897aab1b00fc04d558b88be25e22fcc5f90449562629b8b68ab0f021c0d2558582de028aac1c19305e9560600a801d0145549ea938c58aaff00ec0518025022555e61839578aafb1d5c27485350abd37d618784e90a6e37d2aabc0fb0a7a1d6c27295568a5314a4a20550b8dde0d5c70c4167861e059a93ed27d0e35059e27381668e631a643b087309c3f14e4a858e1eaaf717e4111554782421aac273830d2a8d55e63ab81a709ce03ec34b88b4aaef29e4abac0fb163555ce2328a38aae300f494b53318e861cec39284470e4d0a161429330aadf074417c556d89ca281aab5d3fb15d54aa63ad92a8aad300841f2556781ca5292ab2cdc70a9922ce2c185890cad059e07d81b106ca14f4459881510321e943d78166916b047c35688b497370c2459148d191a20dca548ca91151e0d2c5cd4a9186ba0d1c548556385ea0bcc09492d497b705541124a0d8eb603e429c9556941328245ed8a0caac3047c9d54e3d839238f2954c1b309ca03f429892a89b5306cc6d4555f8bde18baaaec14d04fa0d02aadc1cd03a20bcaaacc5f91561555e0d3855f10da21ac3d287ab02cf059c09e47318e62157aaaac85d10fd554e2f78630aaa300c43bd8df899ab194466a554f850a0d02aa6c7570d2e1b5aaa5cfd709163f02aa4c36b1525551e07e869b1169551601d811287530ea41d284ccaa8707441d4868b0b2528262718bdb141155060b980a2aa7f0a0417a553d857241aa9d5c4e5036603ec9d5937289ff1bc40a384feaa7718dc2695539818e0692a9bc69b0d322e1a607c52f0a622f42398c86d10d622dc44d86d70e62303aa82c4d32a0a1332a9ac083044954ce9aa851caa6303f454253d582424f52a97c69d164554b634c869716354c969929440aa571ff43da5529946e117c51c552788be316aa0fd41f0e35549604b8a7eaa2303f4a8847298a921ca2a91c0fb02d554860a785450a35547e2a393b8916b22d436b551d804a007c0634d5f823e357aa8dc12d05f154662368ddcaa2f069c3ab853909d22b6ea0f871c896f048c25b4aa3aa2e2b6c551551781f203ec6164adb81fa2b6aa8ac73b0e92544e18b86e0aa2314c49714b2f823e0484597550f862a1b82a86c4470c65542e976855ea9031d845c94835809e528c41a8066a86b0df43599435290154263ad85310abd310618783031881349e0dd8d26aa0f14e41b28df4aa0b049c242550384fa4d6aa80c27d26b653fe0c982f8a9fb047c6d25337835a0d5499b54fb8a3614540a99354a9f31e9c68b44b98d5612e2a7bc11f02794dde03e857f0afa024c9bb54f58b7236328ffc04f23fe53baa79d2c7025d53c619a81a4a9db1ab418386d8a9d72f7429a8bcc97b713942748bda9c4f00c4713542fa85e04f2a73c0ed0349539638a87112355536628f8448a9ab12cc27a54d3885222b2a67c15902a21212a66c0311bf2013c3bd54c9825a0bda9e1c03903b94a9e01c93c29133223c44c92ad0f924a9c9394d638b82358aa46c4e917bd4f0ea468de682ff05149e1944082db117c5b7416b82d605fc0b654298e861cec39241678302059a658c2bb095e32c25fecbfd28520eb2a62c51d0a9d52e66138467133d52de3b193d4a963260c232897aa7e310849f854a988ca2d22a53c0590405527e4fd8b5106062cc29eac1b127a952564f780f914fd2e264fd8b9309c22e22a3ec9fb09ca2e0a636c60d0c1e3222633cc6708be31b2a38c15906894e8e9d1905d209a109c837546980ba4b5298bd31700d94fce02c93f2a8cf18343078b72a8bf01349b1544d8b7639dca1dd2b10bad270e4e1845f137925262dd8948a8731ab46d4543780b6130c1f34c999932517aa13c78900cd50767df8d791fd5502e3ab8a0b8d5a047c43e4961802a258226ec4dd141550261868ae697bf283426f8bdea7eb10a4451477f8fa220cc3bf53f385c6080a9f8d2cb20b93aee0178ebaa7d70c1c574531da63a12e29bec0e5051d) (q (ReplayFast.packedGroup 6 0x5a4621f968f8102027ab46c4bb08fd1a4e34987baad1705eca16568984760972b43c07b01024aea422c0670f1e2112b42c445014155ee3408276a89317942024d298b76013440f8d2925165112985c6492616513a63ec7110b3e18524d1c9a32892119c63e54dbaaf6536c95d5683870a1aec3a94d1d81163472a97c05d2a5d5a0635c86e0acf3006c013809ea027404c15d82a51efd54be2e583e4a0273d141539012a8f74fdc14653279fca3f042138fcca0bf1a5ca9746838d0e1a0c3a95045892641126f7c49720bd37b64208822909b06a41b68168906319e406f8a6b109a11e236cc10d021e4e4a33ec34101e61c0c37e847e8cbf02c499344fd9bde37b40d243798ed206e41c98815116e1aac36c9677024259e418786ab0ed206e41bc84650cbe38c41c9881510221e9442b88791a2e12e4a3d867d09fa036c0278830acf30c3cb3c567f8d6e1ad42c9567d8bea310ab3dc773062e2f0ab3ccc9d0f4e2882b3bc1210d561d8c1c988150f4a215c45b8d1728f6126c36b44b98242138425c55c1818a1954ae08458aceb1d042758bf2aa271dbca895673879a515ab38c30f144159be013841aacdb02ec32492bb0c921db4337966904dd59ae012841aacd31db485556678eda19ba432c4c700b60f9a036c6b909a501ae036800100d5150625692e110ca1502b32c5a50f0e19e472d565d8b8e1d4aa9bd5372cb90f062d583c0acc716bc1e05661892212a4928565faad24e14a0e565d96462e1434e8b96acb7073412755c18b22093a02bc05707c506d60da8c3caad357049114c198b0e55a2604d65b18120d8c60c565b86b60da463156598aee16043175657a0e65956805822f2079594e0d4836d02fd59462f8862eac9f1d0c39b866e94d30c8c975410b94d2512a082c10b000a0412b04c34d14f52cd653e8b5506b22cd26e9c02f1ba51a462cf8690aa7f16a4b044967835e259aa8fc6bf2a7d53f618394fc9c2f00cc70b54c980621e0a142c6fd0509523637b951ea8d31b14a6452bf8b9651a2207c6ff081d0e961d292be954f072455348c1845e23029fec38727f92f7e32a864904b513765ef948d09b959363b0855eac97184c98283acac93184c41f8890a2ff10948bf564782f655fab22c43d2651590e5e58465179d59065408b3906962d1ab1fd1b91c0640e24a0c465128158f6467938d094a122c7ec563b956e149c6395639827e1e9c1c5486590ca208ab1bc0890a22056a701c5a90072380aae0d25109323faaa8ad5c12a2a3d42ae0c497095e3d1a9d0c5a5006e12bc9d086a882db05b423595c0ac6b38c453e5633857a0be2b18c5c503fd229645295cc860b2d145b18305165158be5a28b63061e27bab16c27d26c949ee93d962b93ea13a45c25629a05a08b486f4a3b94762f1ab13c59d009e1deab12c9f1168e0c0c595562395da278c1878afc999f3bec84b9189199e46b2b10d62115f505b60b68b78ac43119457955c188ca2d9a452c8a52b81587e5a28aef06c229faab9cb9316a20c3c4fd4a41aae629026ccc0771b31587624784a12499586e253849f091a3f4ab0cc4a909223cb2b06c1bf26ad50163a1873b0e4d32ae82f8f4b093641c2652ccab08ca32921d1c3a507460fc261bcc370b5200e4a025315ac1a0c8283ac5a520e92dae98a8b6a8afb15f4a14561793e22dc41878b46ac2b01347ae56139f263e8c24b8f988afb19ac2be5611859e571c163560f859e583616e82cca5b3125c96c560b884210bc79156098b42166c83956078b3a168c2d49220a177108485d56058b8a4b522bed4290afa4cc4aa956038b763632b00c03325b115f62be9428a33f58042578499233d58068c5849b23013ba633b86791dd156d684b822d20f1562eac58ea51d52125c758558bab1612bc24c8f2cab173c6c24d8f12aa2b12648314c65885e562a61ac019186915f606880cf26c25454ada824704a219542be862b0b560fdc26b93610e861cecabf8727059e147c17d8e3118c957fe57d846b15e156d606880cf0c561d0c39d95b50e4d57f633b86a6906f20dc20155fba08a3d1424d904e8afb1d0c39d87270afe15f42bd87510e9e4fec049808d02f605cc16681a501d24a0c1494e918b3a3a42afcca2709ca3172aebc34b2bad57de6258aecaa2b5454a1455f58c9a466cacc55c396c211945ac55b796ae11ac5b055b1992e11946455515a6621d0c39d87270e9219ac2f7863101a254545f9857f0afa15ec9b080cf0ea21d3cada824704a256dc0bd817327f6024c04682cd034a4a0cad855b79932570a643cc7f09c6321aadac66b0bde18c42bd93612ab2096c9ab83112b6a56daa8ac66b09ee545412d86552be5577e7188c58ab87570c5e08c5918fe4e2c55e55c388d6570caef55f396c22d64af8c46116ad28761828a1cabdf01343bd55ed809a57a2af5c59d0ef557a62d1877b80621dec0ee40a5889e0292af3d04d21fe08ac8df5317914600cc98b55e5845647a24d4c1d11351269601b84af25b11a2e34589a4abc700d47524ff99ff208b483f53d79e1647cc81f91bf006637949eb87829d6f3b441168eb6abc3435c1169022abb3576455a8bb706aa3112aefcc5f08d63162aeec7e31c5d576e2938ca8abb357641b0834b1759576654a83491555575e0a187d298730c1c61c55d5860e22d2ae9d4630901574600d80270145) (ReplayFast.packedGroup 6 0x1ca20c7c221017e536a028ce0b034234cc0c78383070a0e1c73e82b90dc6359401a85a700a207743df87c50f9222041978e790e221a44603892117fe2fac72f94c11b9a036433c832703b501460288d570e8e1cfc39394250e4906860c780511aae06840f38d6483df16ec9f741a18706063c1c2943d1b9a0a743a3873f070239f40d08e730e4e1c4c6038c1106922e920d0c1a11cbe039c0c794a483b708a46d941a19cfa0e0c0c78385287a373414e80511aae1d1c39f8381034239cc7478e790e4a1c441188ba48343169c28f87132d5e1c9c60888b1180e1f241a481d8831f0a540ed8dcd2982397c0d08e731c16063c6998ba71aca39f4b5785a711621f241bb81d8831f382c0d08e7303b63734a608e5f0e8e1cfc0c7819701ea058c24a817d1cfa1c9c6a441a19c1639f40ed8dcd2982397c14a80511aae06740d0873f031e065c1c2874d07020cbc73c87110d4a34cc18e81ee8d4b53842bd86a4863b19dc24d831c865f01444318d5683df07bc6b2431d8b4e00d418e86a683b70cbc0ed46e380a24d0c6ab46a588864e72197c32f1c160ddc1c185d5864e2baa1bbc23104560ddc73c41ef857a13f437188b880a3014473c936103dd16f6069848483df07bc73e4377a95a36ca0f7cd651c16014473c838728a236ccb638dcd0cf20a9401c85a90456218419387bf0f8a2fa495688811cbe4bf472885f304de2ea4b62949d1ce501460288e7c83b752bc6b240519c1616f46b2803900a2125c72f94c11b9a0ddc33c85a10c060e6c06e81c50e8e0e0c39f83870e2208c40ed87250f7e1f0c3f4930317663944a6e8db30bce0c9c95387bb03de2fc22dec051092e397ca608dcd095e34cc07384a91ce6180c06e819d0e8e068439f818f032e1c9470594b5294a05ec6d982c3064e13f416985d486ef0a84705405180a20cbea5a8db280a3014473a8e5f085e33f2028cd330bce16841d580dd06ee018c6e688a9054e036433c80370736071440f8829104a1fa43dd879f00a2220453582790b7a1e1c08386a50d4e050c19781a7281539d60738e75085210cc7288e730a062ea42c484849ceb53046e686790bce16841cd80dd038a39d42dd8ae30aea207c3f683b52532382ab63c3ab00c533f633b8e75073603742dd8ae3103e379467e56c5892e12a472f85031ce51af62ac86bcad874fdc149462d8af618b2b60c24925a95afe26583e8ad7b06ec0be56bb879a0fbc21c959894e330ec538494b8bca252a692c2431a4a207252cc37d023e1e4a523ca59148d21460c983408963157c258885110d55ade3ae81450a5a1f4ab49c6bf05ee0be41408322acc74d0c1f8554f8dfa553ab2dc7732c2706fc1cc5587879a566237fc7730dfd39060ff81fd0b023902abdc7731785552e3b996b6a91b053ca468547234205f4a79c43f2d25539e31492ef8a921caa041c2210106561a961c31128d14a9e33c832704e9491e18b86e4a33f141423f5075a33e584a744d52d16493a1658b830d16e129463458c56942f285c5cd8a50942f0c2c1878a169cd7037cabd4e658be6106a719c1b12ced38aea7981a49c1b162c2bf863498ab31545e8834d175d31561b1834918a90ea61d484d1034a039ca424dff83a6404c8a582a31f8537c62d0859b0b4a499a464c59b20e90fee1fd88c89b9f073cb2d4dc59b624afca344db7870a0494a738dad8d760bd26cdc27f05e10efe02285af077d355e6ab80631b8a52d46d683271bfd355e1c18aeb1bfe52bc6ab8231045638cca568dac9ad316ec2eb4d3b87060e1415f828a9a07209c1d9448f891e3f7c90b8499248d123eaa584a5091e483a660c5e70c3525461d6939f0635253e681894f1ad225140178cc11b9e02bc69d8e2b073625442cd8de5103e20a4410882b0f1e4a7472a8d9b004601bc0e287769b3702bc69d8e2b12a2166c4a78d69007a33041f6819103324d8c064817d013534ee4a793431ad134e60229662929f02bc2ce8d391a7638ac4a7855b1b36198c742844508d6590a69ccd390cb202bc6cdc94f0272175c44687c91bf2340a69dc9510b52253c95349518aae156c20f92ff12a134e62ce80ae998315642ad804d009e34ea4a7c94f2d7a36da41bc421106e379a4a7ce890b4e1d140cc8e0d056e08c4742807f28a217d469c82270476366c1a08e6b1cca02bc09c894f198237c436892c31b19253e15b96bb0b4e373c01a849b03ba253c3e2836d25dd5af61158e0c9b9f036c06c8dcead7719e433b8dcf9b9e39ac7324adb8eb62b6ab5cc0db093611ee33b847a9f0b5ae47c784971f095ae6257849922b152f62d594bc90bb1dd4337485590ba2152329c3870ca61d4a9a4c1ad2691054e0ab8152ad6713dc27883cd2d65114622a845125755aceb59845aad6f0c545e144138df6164c209851aa7c705649e8848327c55ad60ac93e38e060d02465c8cb103630f20a9c153005511460ca84510a390e3e9f1838eacdf59bc2c956b3833613529e8c15927a11bfe18b83988df71bec37f8592ad63192495d56af8b4e124c38982b72bf95ab605d845aad57006c0148112ad5312ec2818dc90b1211fab53c243257d5a9601e809a9083210441756a38cd61d4ab50c2c11ccd5a7e11d8ce2ad3b12ec277483f8ace184a41cc83f10715a6e32496998ee219bab4bc7710d721b7ab4ac01f02255a4e040803b013d))))) (q (q (q (ReplayFast.packedGroup 6 0x24c601388f6924b20ec6cc4915804e23bc485c23b04b124262728e308d4b23bc11d825a83ab1d640ea42d78d02356c5f4402791da4c4c2bf858b004e095c31782d7120e183448a893085af1a94989857f0b16009c12b862f120e07440e7833f0dd65b5cb7688ef0c7e1d64306891511de0dfc0e881cd214a44e416b890111c221e429688c328811a9635290f111e51a96989857f0b16009c12b862f1212249448586a50c1a24c2484c8ed120e15fc2c5802704ae18bc98981d103961834498890906220b1a498c8ef039e24c48775313804e095c48150f183a207340e7833f067a1d04a7f4923a0f63fcc11690a4923f0d5c334c20921dd07563349440804f23bc11d825d11da07544838027123e23d242cc915120d1a9649283571245075646c81d1039e06dc483891511be0754162890509d21a9447a96ed2dae240442c88e08d4b1bbc98988fe83ab23b4483891511be196447781d1039607340e788f10d4a1b2401388f5041241ec8668fff21da099c0ea8cef25621772013c1d1004e073c00d96d701351a96478890711de07440e789050d4a1a6447090f12dae24c610488f4923f23bc0e7835704123b4a48ac1d1039e23b41b6835711ea5b5c47042c5acf60b12486cbff09e10b160e881cb062e5aac1624909921a242448b8357123d243648a835306d2243248ac915069e24c2477c8ef282a4dfc23388d8a82b373c12a88fd08ca240a9bfcdcf11f9254e3b6941491d724dc3b48953125e23ac29c95d69b9f031432a8dce90ab21549bf5709a3e240ec1529134ae0f009c00d809a8e371d6438d56ed82b25bb2398c4e90e615c161888bc2ad8b1d0439c96c506815c0e1d1809327fd51e608f87a50fea04f4a7e80f528f109d60fa856904e95c062d495eeadff12ec6dc56fd86820cf4b7dc5fd1561345e26f8d16adf3090c12d56f782f602049e456f58ace34dab79c4ab09324672b78c5bb0b3a1762081c03702055bbe238899cad9b1d2439d86deac7b11c4235898aa71b1adc2e6410382060eca467d38d119e58f4b664ee99dd23bb43408f2ca417128c246920a8913127c24e848924215bb60e881cf0e060d12b75c51d0a2e1bdc2aa56e9add20d7c1ae8adeadd330bc1b28aa0adcf2a145a59507170d5b9627b8db0adc7095c19056e1a0524694b6fc22d21b523e63b886de87470e8c47c4eb79d6e3bea23ac6b308e95b763b586e0a8cb062c1cc425f8ee61dc412f53898d760bda9a6c75b0abd3f4e7e98fbd092e4d9a6d4c7391b514c46019934c8d2b1a543479388896f1ab425b4e13a376125c8ee4da98e821c9a25bc3071b5111d623a84b69a7f06f40a68d3e9b4b166c70985b92621046ea32811b1b49345e0908d16aafb06ccabe56b78eea2f0a38bc71710d5501e1b296b6836b501c0da47198dda1d7438c56db83321d4a9e1c5a927855b6635d82f2a5130c9c13c928925f95b5e0a6833cadab111c0515273856e0ad47f04c9b8062168c64d92729c3f1d6c70f56d384fa0bcc178874110a14b8e29292e2a7eb16849fa56d18b5249ca9a6d34d00d15b3e27d94c2ab071704ac156cd9fc21264924563d89ae58f2b65c4f90a954fa61ab81828d4b0db49f443cb8d4a0f2ab64c2e504055b1e1b6817e8e37183438d56c583120e62b57c1bd26ad58ae8ef91ed092246f2b03c193031605f288dd2452426125c92c506fa00a47bc875822d2075401688d900520dd446e11582312235503e3b6940eab5b192422a52c1818a4b0269fc343067a1cdc69f8bc2a02f0adc80b553f829204340be48b58d0e11fa273c69709ce22d2a9cc4eb2d2d54de0de817caa3704843d288571a2e125425a52f795da2bfc57e92f715cd53c67d9903f057647da79fcf3f056e0f2a79fd4f11ea20a8479f54f1853e0ae480f54e18e421c7c3a94ded9bda11caa6dca812a0e2dcaa60c27d06454d260a1853706aa4d22a57c523163d2b6629185370a5e2b62a4ec0890839404e29a852f170d2fae8098beaa9330c2417f8b26a84317bc2f88752993b13a408f83071939502ea8c9538a7df0c3458953dd86d64fa29d2cb7508be2da256dc69d09ca14c456d537585d253c2991c4e32c553f7e7ef89faa533278c5768a7515fa2bfc2749506a527119c5bc44d1824e13428d7d6072a7e4c8a4cfc46d133d406e9ee925a9fbf2e4c1868b209e9b50847a68fa509463ed27a6c4a5094e4702747c9f109d22dc273ec6b90d8a0c7a679c76f19e539e67e1849f1f7939d673a8fdf09463fb273ac4a5095e497a110c225044217f41a04e73a53a35a2737c5c70d720fa2728c42f1ca1397e2b782789ca3109490144d18d7213426d9cdb31ca2128c2578fdc9ca33fac252925c9b670b0c6d94e0b887e52626ffcf4d053e406a6e6c037076102d605d80b5083136ce8d184a3235d35ce33c82789acb166c7374d498b3616ec6ca4d3382be035c0844bed864e2fb410b4c798b5231e267ec6492b39227e05d96b08cd3227c3344c07a74a04125ffc6c52a352fc69ba8de497d737fc8274ba7879a5ab2490c5bb1ae522a62fd85090835218604585ff04491ca634184848dc7140c24246a5854a0adc15d8f7c87970f2c15182b522750f2e7da829d1f1d0dde14a9536865f47c425791ba863b047c1e594fc845308bc30d929325f905a60a1835902d105fe296817e83b756b497541a18ede) (q (ReplayFast.packedGroup 6 0x272a120c017004a045a058c0b10c820902524c5310a422f8a4e7cca914ce025c2ad89cf0a42149465c84671399273e2ab855b1392119c52449c9939214c44e74a2986f602c4a9593de942f285c6348a29061a302a533cca914ce155c5694ca98a3e398a569cca90a6214846574acfa6262b4c2928ace995332b42928ca8a627149c29c8cae959b2b3429995da959b2b3c2908acc9cb316242bd863094cf299c2118e59085a389272cc8631cb1008e026804f0045098600a82609cb310c42118e58a5e7138c9b94dc19b82276c1a689dca5cb0c44b62896305ea1cdca3252c98cda5a8a953c6210c4e164a941c5570afa1dac37b87230ea6482e311862b125d467e18b960ca1e34c8c5c284e513f943361c087750d05404612b88b89fe332442748a389c3f19e42cf87110bce1a9c45392ad0fd22fb26fbc0db093211e26d7c5a5095210cc38792871159366e6e38292943320944108881253a28623e5c7cb27a108fe11f873327bd361627093d49aef016c6c24d3b8a5a594a014d55d04fa241c0144cd5829a5af25f7d041054e40425f4c76f21552836061802a94174afc22c952e929b01fca28894d1a790c6e2d382b1063652440ec49a988724b2c2bc9268928f020401f8439013e37842d585f30c6a59b431840018002003408349419aee0f2249ec6f70e4924de03e9584926b521c99593d08eff1bb4292887910d24d3226dc0fd0612136c09094f9071517760218bf88bb71dfcac145618bba15842ed4855805e2fba23ac5c32cb9104e42a847487470e8c20946fb87461bea0a9c3a302a524ce1d1940092630e8c9ff492f874659fa36cc3a30db124b61d193d292570e8c4d44929874656e2493c3a319a924761d1948492330e8ca3949178746251a48ac3a32731244e1d1937884370e8c10d491187464cb2487c3a325e5242e1d192e4920f0e8c9414637874618da015c3a30055164e1d185928e3b4f8438e49038e1e158a480c6811b4923fe204885891fb250449e48f791ee1fba47dc527199123de421847291eb036433c8aa691e706c4b1c48f1ad2e0c82476d5b51fe123ae35c84eb1b3923a60cb96da91cf13c41fa46a5835a1a92472c1ad1c3d1c6e1ab871a893f127c90548e385424a9a470c59d1b5d0836116820c91bf00e4b6848dd8b8e5afa46cc687233d23262d488c8918716744334899824a366a426c437297920060728d3a8fb30e8c11d88ef27251e461be8a0a8d4b1d6ca0f42d5abea5ab2162c36b1419099e18794b6841b168c44c420b838e1f620f6c4a72c3904460d392c880531d0417c40278b42184a00dc1ed003600a446c401b83da23ec22f88d900360444013966d11f907b623688fb004e006c3b681110a925062014c0970221006e35282d50192082c16288ef03a2072c0e681cf003623b4104907b219a3ffc0f6826721da16743bd8ed28037082c477801b041223b200dc111004e1dbc4799705058a00a400d88f1022e0832162c11103a2073c0139365058a230c04b879106922134b3688dc8f2320041628111012e009c3c889332cda117c49a480187460b1408880971186009c0e881cf26ca163c2bf858b0b0e095c3b78631109a46841a7966f100215f442c816c91bb24ac22f892891b711ac47d48c3858a04444618097121d230e0888027058a11ac22f89132cda244242cc0bb25752136497846b1251200648e846b12311e4649b846b12650b16477890b11b2009c08896af05f60b543b681bd291a082c477837f039602a44768901069e051c4789705058a237c4798905035e047c3c884e928f11f9609094308fa70c1ca3c886c841b07440e581cf219a08347ff4241a8964bc41204111822223b216ad68911dd044608888ef0412082a088c8ed0222082e0e881cf004e4d9447a411191c20d54b8388ef0476044412d88f72896514c40889010fc638bc47e933b2ba1044647083552e0e009c12b81bf26ae0bec10581cf03963ffc0e890cd0052006c479831111e20444106c2a31ed9082e0e7835503a243340e6907b05aa240c3b288df275623fa013c8ef0476009c12c820d04161f4c48388ed004e23bc426885904121f9440048598a72238a426c53911c91f96483820d041623a442687d310b21f94476484d841a5742400c20d0fa6216448388ed004e15fc2c581cf0c5e43bc30688ea8fcb23bca2588110fc61fec717933b125651fc473420d841a025c48a420d91de23b4878820910b2073c70690ef100259e2105c7d3120e23b401388ef04761f94426820b0c2224a404b825884171f4c42687e510b207440e5820b1c1a40fc89c91ef02f63ecc15182cd122d082e47788ed11ba082c10680270fa6213449387e510b2241c0e588c3207647bc222843f012e46ec8e988db08ce20da46ec0270fa6213449387e510b2241c0e790eb21de3834461c545125a06e46df484d8fca216447688ef039e0824875884d21de111c706484d91de009c11d8259100323b44838611012e23ea3f2c8e10fa6216448388ed004e23bc0e78df7124e08240a1947f21d6200c40087fb0f5e1f94461884d0e36237449b8be9126137de47688ef120e37dc40887fb28fe43c63e988f497d3006cb22889e926338bc49a47d383a2073c19e814d2dda241c3e988e98a7223a23e9c1d1039e0cf40a68931120e1d740a088590fa62382474c52511d1) (ReplayFast.packedGroup 6 0x270e4dc89c2a90b17ec3a949c388da270aa3dc5890d8d51e62bc8c42a8e712bc256921ca8cb00940975463959e28caa30c4c5025d516636d86dd0ea5512e55894418af2449aa18c4c10d8d04ee77e813b23714ffe2be955ea7a734a4317857d27a51b5623a89148da74ffc36a91f50da6479a36ac6d10daa47aaa11c0631a01396e72d8108a8433b8487f911f220a507e019859b23fd506631a86f30b2550561fc9178a81724bc3705401a2da10848b853ffa2f645dc3679172a1b3436421090d6a7fb0fc426183f6a7f34de43a096dca7ef01fc11053e180fa026a6d2c4af0cf236929efc5ad19b54f562e496c8a7a7244431753a98956302a76eced91dba109c76a539983d6037456782eb1a52164a9c9d687272d4dfe03e954087f30fe48f94947928e382a9bcc76b0e492ef62c89279139e2ef29bac2031262241c0d2536d92625af29b5c5a1085e37b4451535f832a06340be52a18e821cdc3704dd39ba64a8455a4dd386c60d84564485582f205cc0d24103894a04dc6e98103105200343c78854a6a35bbc616533b88e620f441592b903221eea996c07f0bfe164449a841ca62b4c541914e4f9c9e0d841b18a8ca647341c420c84108e54c4e6f68de4a5cb12bc15d8c78a5a345ec15d8f9091ef23dc5354e1789ee3d32488c92f1221286636784a31432385a964c03f088a027a963d037089a40d2950c36d18c54a6e26183e29b2b166c6ca52858a72328a711c04d0b76388a8ebc2b320814566670809ea19b03940154fd981a2033c0d24fd38c6e135273fc1530a3131be00f84868a2b1bec28a4c3b855e0acc8354a7181d204ba50fcc3b143e29c261fcc6f060630fa731c7470a3539862d380351bf5391e15d91ea9c872b3c1474e39856e0a748ac4e358a2623a2114c5e7045138ae4bb846716b1389637d851a9c3b1bdc0ad4e018a7214945614dfd945e00aa0aac15502a200aa044c08908353766657958097df371c34543cb87962fbc7a14dd584fa4b926e1c3eb2dfd36de3ec824e9afb090c430469f80b201540d2464d832a0e9c93c864d08b515ce33b8df687f33ecc78591cd009e0fe43c4878f0ae620ac414888d0f8221cc461903f1b6e46fc6be869e9b6f3c2c6f2859b08c253ba6becf0b0b5e34e41f591f3239a013c1fc8789105621cc226926923ad35ee2cc92849aef0cd40d24d758b4a4ea26b8c2a71c8d1e1e2578787268e372a6b0c16f0349356621396ce9aab3f4c6aa8fd909523ee26aac49109263f0a636c6bb2a1d2f1e6368bc71782182c5e44c6d98da32143088ca29163106420b85fb0a31219e2d382a3294222c43e488669a9f2ddc2928b7c8047008c8664d4b804635da23ac02308e9350e01192c89a6b008ca3d4d2b8046502a694c02328411ca601187289a47008ca704d1b80464dd2688c0231c55343e01194228107008c04143a980460ea2680c0232d85194e011865299ff008c6db4cf98046574a678c0231a55338601195188d07008c3414cb980465a0a657c0231af91ba601186e896ff008c6884acf80464fda1d2c023074929b60119458922f008c48b4a2f8046518a4fbc02327f9273e01193f8849b008c12649cb80464a6a449c0231125253e011935e9223008c488494580464b4242fc023258d211601192a08ea7008c3a941a58046069226cc4d9145d1d3e4fb84e509be2dfa3a5cb5908be2d5a2b6c45913a1156e226804f108a11ca2abc0231aee0f9227ed461159d022e011859110c217fc04581cf007e10e48cd8de125a6186405a948702b206ec1d2945686f3159c20141918ade15a4201800b079104e62b786a6815f0c3c1bc40238aae273c4a7885f032213f42b68cf91c4a35842d480af0272008ca648e030ef61f042378d008aaf273c4a785570ab629b22b6c9cf129e217c057813903221d3c6708d5900661d2c210859b0762207c410882b25164ae494e94e30322338409c8d071b3215b46a58e7700fe388411d944f1ae11d3e27e874f100b1084701474f8b3a04e427e8cf10e9e53243e0929d08e2175a3a7c19109fa33c46ac80230ef51d2e2cd842100464d8a3a2c7c1253a53ba39ec68104f11566129832087db00c46c6419f8b4a067a0c8c7450ab21cf41f684f124f634d40c88e7f19fe00bc05785991bfa4d445318e4309362014730473d8e8a1cf43a586e08e8b25149b080af139e253c3a787450e7a217c71a8e010e4a38e4388866f0cc62e524a2d361128a1d1439e872507560fb427e89cf129e15642ab854f0a96057420f81e3224e0af42bd89cb08fe302c257936a995319dc5714c69826e2ae227ecc69195235d470e82b509fa37646578d42995332a427e8dc318d2355415d8d23195f039414a89cf294a253a654cc6909fa0a544e7894f056e0ae46a795671a1d31a614a81e28f7b009411344fd852a13f414f89cf129e346c3de44fd89fa0a9c70e44fd852a348c4e78d1b129d068e00a92d4833f0a9c9b64199a5c2207c3f480d90cf2391c2d292e114ce20941838d7a8323068c0cf8191033213f216bc32705ad2a1e2928a86980f00dc6034c0b806e04249a383ae97c71a9c2b7933295c30a9cb324a67a5c200dc53244fd89fa33fc09a8d3494af34a46f249cf8e7a1d1428f8727139e2b845338a5695c314842ab8ad38a6614c45704a67939e155c29c8dd4939715642ab80d30902))) (q (ReplayFast.packedGroup 6 0x3e948de802f23fd04ee893803d009e03240c9813b1d8a02341a195d922ee507c8b64ec58c6e449427a81188277449c2ca81e301920c1475f9679025a24a413e82c12a5213d4622813a9d7b0fc400d804f019221048d78ebd1fb23b14778cdd3029a3112762d0331d7f10bc9b14ebd81920fc475e95e1283e40b275ec305025a2b5cac884f5085e411a68dcc51045e3ad49a183f1282931466288c81a6863ae2628c0c91d723b4c77e91270bce10bc2bc88391e1a3c04b25932b1e0d2b5e4949616908308b42d1883d009e21cc86f8c81224120f6118822d1da509ee06880cf0192073c03f8ab11afe512c2c0827b107a21048298ebd0b2e2b5c5368e4f20692b5e9f9972d1fea00b4711484185f62ac42c48d7f00fe081c0e780d1019e08c41c883f107ea00fc26b972d1fb229b4b5184432392533cb7391cf0926471241ecd7f064a2ac42c485df2896218403f81cf01a2033c0648841107a314401f972d1fb229b4b518335083e110c56b85970b724c8c22692c7202a5bbc71e94cf20ad2b5e20f905b207a41b422687152e66149c56b4c51a89635fc43080c907e20c8c190955d1ba65cd241ec0c91d8a3afc68d85b9084a11346928473008e314441e48419562177c6bf886100fe073c06880cf0192168c11888411d9200fcb968a6d0146107c221887323aa47b422697330a4a5922439c03123fd21061188d7f10c201fc0e780c91d9200fc784972d1fb20544780802b084a1134023884110e53b2610383f1072109ee5588581289635fc03f82070192156c1c883f1007e286c45c827b211e40948c88ef31d67168c6f6c0311c4509eea258d7f156216042ad8861019209ec68d90270c3a40b21c8cb5916062d141c88b649a373afc2128eb28ab707fc68d956284f72ac42c08d7f00fe03242d1823104f600fc50d81ff0ab653bc441882b11723bc44308ef51d0e3b222adc8610ab63c2250dc1cf2ac6346c496455b8062013caf48a1b0ab6465a13dc3f11bda09ec778c0312e7509ee103827b2ac609f4b8d427b860a3bc4217827a9bdb08c44308ded02163c84ab18d1b21453c8618281ff212937b678b8ded1e415cee2cb91fe8c3b18742adc4250ab55056622941b1ba54bc64f98b7b251f0c3c5a44a4384fa0b04622941483470bec18282f705ea068c13e82c1188a3bfc8e78fa70da204d452141a383d24a3c2bb81a29b4b071c2f38da4872338bc97883909bdb00e42268dec9d67032475e8ebf2e563acab00c22b1e1557961588c78a03b5cdcb004ded885e37b499a4d6f9db2113476b427bae360a5470141918b52517a007c44d05a235bc239883d10561fa495c83c9032236642b3900d080635fc68d800f064a09ec80e5115abca4452b9cd5b30456401421690fea17742ec8595737ac163c6241cc44d08e620e46cc56019e3a3c64b008f22ae6b3ae481992c726d55cce239883908015cc6212972aae5f020421e850b082d5cb64838320ae573a1c226884091bb03447ec8d4b11b95ca61048b36ae4f24a4190410b845a042caf653f1883e4fc2a6bc5ed29ad5926b2484729fdf3fbc1178ff2ac971684254870f2c95535e03b844d29ae3a1ab00c44d1bda379a870d0e1045645e2840d08104564292640c2b12bd1313666c96009577320426f8a36844717f41114ab3989a2acc554835715755c96027804d21355c8e1c28593294a2b3cab157218d8a13c2b8fc5fd0ea55c764f6938b13ad5c6e58a810b968a2d64581835b02155c664f784df16b95c5e19b9458a537352c94d81a4ae2b1b1409682f7057a2ffab89c3e107c618ee2bb863aae23153449e85549beb393c6fa433b870a04b436281a506761d4ab87c9e713da0c2c4fe4c6b964a27fc1868b9698ab07dc0154ab386920d8c55949e19b822782623cc55188e0d5c635491d988a24741a04c4d86c20db41aa8c4cae1712ec2434c45ae16318c1ab8c44ae1b1db4392570b86c60d24629491d9812374c14181bb012624745365707959e0b32b77c35b06ce0da455d56ed8d120b1ab6dc61f0c4a242cb2e4c598d7204ba5facc8317ea3164a298c4e99ef33dc03556d1860e25c2b67c04307815b26a5282f894cf12bc5334f33810e089a213cf231e66109c78c56c5a97a3f9a49bc03b126d5b0e49786de9c1b025c0468e0d12655afe0468932a8e31c0ca3856ab9a521c12b51cce101455a26315862329495a0e2c5857f0c5d519600e9464acff103495d473183661cc2636c77318d959e689385772ac559be6a583e6accb1a7c0fe565da94a1d4ab29c3130dc158e60499374ab3b56741f8561d8b064d52acec3f709d65672afac6bb06265b72aedc76b1971575e325823b11de0e1c3b8892f0ea5564626b95909beb2a345aa89ff172e37d45b955d3929e080aadcc753129e529410155b5895612bc88e5585a8e64992ac1c4ab1aa9559e6aa84af26cd5506079802a97d72fac9ac8d5505463e12a95c6bd0d82164aa8cc4f72d0213ba26cc4d913ea137c638550f8af611faa7fc3d30b99136627284d895b706cc56d54f9807a4b4aa3dc64b047623bc1c38625122127264e485210a4a2732a35c58128f5270623289c0a03751ac80d54e3945e4d52539c61114e5538625784ad242552f625284a70942487aa5bc47507c9529636186bf0b253b7e76f822d1d89524637d948d82a6146aa43c4c1272d) (q (ReplayFast.packedGroup 6 0x207c410882b253a528c2e984b309be1b2427a9068834755648d781a30823290c839427baab246bc50d81a3819240347708873223d04ee007866f04aa556406886450ea21d0c3a48deb04ae1964064827b2686078c89383f10afa1654276813b0822179c1178eff2366473c21780331bca592c711881f2392426c95c932b2c6258148e19653003a007c34f94c302e6068c27c82bd067e056a208d1270b2a4d0caac87511dae43cc0198e2320fa581434f8ef121c904ee32c825504ae37ac007866f0c8a034413d84ed224e16540f1857d26860fc43a887430e9203241ce855b0e5a071c2f3822f108258c4b029653003a1a7c30e932b259636442088511027638fc62b9295147a13d470b8fad23b644cc48091b88c3b187402791270b2a4d0c75f91b4908308bc2f3861d1082020499592cb1b22107c208893b2e52513249dd0a72132592c8504841a13a3c848da472d84aa095c007866f04f64d0c0f183f11bd615f41c8455b8b72449c2ca81e326860fc40e995590ab608bcaac8c508ab703242ad8d1b1ade24ea2adc57d2596025c6e98ed289db4d0c1f8955909da440c11791ca89db078c2be93432ab21d4406484ed2c0a1a7c77890ed237a47d42f38ff5085e592c8ea932b23d913b60f1857d2686032427685e7045e156c99592cb083e46f48fa964b23d9156e7fa91d489db4d0c064907f21fa10bcb9591092596025c6e990ec84f7003c33782552ab23694007866f04aa55646f58659019221040648659001e19bc12a955909da095c6f5864504f6581400e875101a21a7c41e896307e2156c9658d91012e0564aec941f2065156e30e89630e5913b632c8255001e19bcaac80c91dbe13b4b2a427baab20324420827b2ab203242ad8963283e1f7e800822f2065156eaac883c84f755640648edf1ff209ec27d855b045a5cc4884455b9d8a416a27dc439259509eeaac8ff91dbe032413d822d2ca909ee51890fc846700e46a441b98afa0c8a007cdeb04ae095432c87550e721cdc39f876d0ee208cc00781b904f641549a181e328960fc415e84fb239909ee78e922d01a2033c06480310b3a388c85c8ef5080e35fc5368e4f239902c61c88b5916062d1411580b08373003c13d90552cc606e213dcf1d245a034406780c90062167471190b904f6101e882822b239909ee5588d7f0b02156a007c0c9001e09ec3ef9343189a258c80689a9207e41742f6844d107201dc683841f084620bc802883b2d96101a0dccb4516ca06e41b187e0989b4d0c71e47df81920fc41828eb503a6078c8939295052a0af42ca8239867e311411c91bf23e644e48fb8fb30fbe00cc25786790fea388c6264eb5819238f44b18eb49c7b41cc88f8a43845647ca182c3f1009e38f40f191270b2a15e47648305148659e2182c305283e4622764d22126c6107c21092cb247d38f68d78e3d20e63ad6a0f904c9c7b013c43991ad0ef62d8c1858b4484f7003c770827b2686286eb008ec684f73cdc2dc800f07e23c6413d83f91d8e078c15e8f0b09f70cfc62243f9ac023b8213dcf371df60c1413d8ec703c659e413e82c1188a0fe213dc03916b2117c6ca400f81a2033c06481cf00fe21845588d7f2896177c2c0858904f6013c50d8ec9007e5cb47ec8a6d02a2028c015841f088631040ff84fb12c6003c82e44fb883e48fc930844d2e6613eca67924e94372ac42c0944b1afe01fc10380c907220fc401f8a1b117240bc8d689638b3a21ca13dcd7f064a2ac42c485810bbe512c430807f039e034406780c91d8e407479b803f0b72167413d972d1fb229b419a8f0b2dde3bac71e94cf1e5509ee77d8a1b117108ce3b8876d0e7e1cdc39c8deb04ae095432c827b04663ad49a181e307e23b640d19295057a0cfc62291b3239e3e9c896819f026e0c848e396e509e9068e89385950aee4d0c1f881e3039603248018963188a46cc8e5916f085e2b5c0d15003860a07fc8c8917d211e3c860198e229db33b5c1178efe9d6b09ec6d2cda5045a08c48724da5a00608bc81a42338cb2095412b8deb0e721cdc39f876d0ee209ec06482332686210268dc39d1db235bc2f28425267521064d4883d09da3b1439644ed845a168c68d42338cb2095412b8deb0e721cdc39f876d0ee204ec13d80d10eaa03241f8801b10823ad40e981e3224e00f494a82bd0af20cfc6228f21046633847ec861d1b4a4b2c20e932b083e144426a8a3d09da46e487491eb23ca179cb254da5873a439c8978fa923b236948da4233809e0bec064972d2e4e0204a93838d10261f741198ff518ca46d27fac42510713c868de90ed1f6247d489b842f0066179c3c388392c9605748ea964523d93ad632c825504ae37ac39b876d0ee21ce439f827b027621041f880c9235e3ad4762872d01023c84b2a8ef1206610bc451881f10560c84ac894a329aa40e2790c01b01923f641a18ef52e5a31147f9802d1c4640f277ac2e306413ad61168d1b846221cc876484187e20e7441e81e3252a0af419f8c451dfa3b4c7518f091e1a3694772483d907a3ad41178eb8827709ec06488411a3604ec9a18ec51de726a43964ec5884a20e4226932320153af642f9544827709ec06488411a360fc400d8ebd02763f647628ef121aa45ec8b685e7085e20e4b2591712e5e45d2762d1270b2a078c02783051d7e59e413e82c1188a) (ReplayFast.packedGroup 6 0xd147d24639a14628c48de461d84aa020c3b8866f2ab2191c3a192cd0216034400792bf04ae196406487250c3a18e432c8257001e095495f80d10216020c3b892cd0cde191caac87430e4a187413d80c90d5e393ca0d8c4507d623e2357ce3d0e7e167481f4639935218e436484fb107a21040e285970b7615843a88e23289a220c4438003001200c41bf928b25724c0c77992af19de109420287bb0d5e184cb6681b30eb6135c3bf461d8e8603248d7889311a6025ca0d83a702de05cc476873f0c3a311a476c4fb107a2104acb8e2291a746bc4698e4f0e7d234e27d883d1082388c7278033006240ca449cd4b2b3a155a308cc470c222d541a48b4290e70a547848ecb1e1a3bf476985bb085e36542eb8d65000a00dc44182091d461fa41608d731dc92106b2a823110811d462cb87509083595411690ec8eab1db433787430e491d462dd8cf68e7f38f4208903f1bda3c2a396c4ab2b0919167009593159113b653f8b4527165b9a085c73f0ea219ba041c27b04aa003c95f825702160c8419180830396449c01e855b2e2a15dc02d972d07d20eee67e96868107095c0858323052a0c84168808304aa003c95f865907760fe471e84110b7633bc94587bf110653242764411a1023fea1fcc3f91d8d0eee12b810b06420b440418255001e4afc32c83bb0822165c27d85878b7650ec67744fb9fde08b4118907a88230eec12b810b06460a540418255001e4afc0648ff92bda59521ddc0831079042e041827b04aa003c95f86590192042c0e59343224e00f42bb8595080e40441dd8586880f51a417b892d00b6020444f83e88217020c12a800f257e095c32c80c90216101c45c946924f6104471e84f109f51876b9c93a289f741a427d90c2882313c479744079d6e40bc20388ec87231674711410b84aa003c95f827b04ae042c00d88b928d20bdc56b805b0c2233f4337876d16aa2e5c18789fe8217095400792bf0216020c32c80c91d6e58a42cb88ed009a388c63280312bc20fac8789028821709ec12a800f257e1964064810b002a0074010805b07224d0c0f191270b2a156c49684112022161e84b91ad1df63c848c4455bac665b8a208c391224e165408580152686008400e808304f6095400792bf0cb20324496901107770eec2088511045e41e479090d68a234234790916c8823437c117917687773b441178eee8723003c085805b010609ec12a92bf04ae0eec190813b07222cdc5a28b03069219a21c8c00f0216034412b83bb06420e146a5808307224b341ed876d09ea28f477890e9045a40e21c8c00f0216095c1dd832104aa4afc13d805b02761044337876d0721104612b83bb064609ec007810b00b6095495f8321027615f41c8cb37160608241c843bb8216008400e8015010609ec12a800f257e1964064892d20223adc1dd902f212e101e27d91ac8777020c085802104aa003c95f801504f6007449690111d6e095c32c80c92c52165c5b189ef168a2ca40d887630726047c35688150f4a1fd464c813d05b60d160178e22821703440678255001e4afc12b810b0396078c893803d0aee0f941f392cd113e5c5439f8081064218dc0158fd910be03b4164410b81a209ec12a800f257e095c085832106460e141a28ce11fb204ec17c9693003609fcb81802b012a00fc2d889130cde1d5464c8b3716ae4d2453f434584ae042c1908083001e064c16f812d024a33f41f183e70cde5a1c2c387370eda00ac1a284f5147a024c55990e9207208b48f4410b810609ec12a800f257e1964064810b08964b3444f873f080e3f6417b90111d6e0eec8d78411205e425c6f691ac877710e46f09377077510469b595e0880f095400792bf02164b3464c889f01021db4041827b04ae1964064841107ce13d42c3840720d2496c8618f2f09f716746f64407880e22e44968ad71252024c3088df48823020c12a800f257e51a426190112dc1101eb6f90288217095400792bf010603440678257019230646c583e30cde51a439f876d2022326475b810b25365c0c7278305a1aa4084116917882174694814810b2121020e06880cf04f6095400792bf04ae196406494b5156235fca258893060a016c0418a6d06424044727902122ee42348bc8eb31ddd0c16182825515621604067807f13a252d40e780d104f6003c95f825707d2101c20880830641104612a8d7f296a073c03f83051562160406789d1001e0fa42038fd9066a0344499891704f6224ca2592bf04ae0324a3490111c9e26ac810908d22f257b477744078c6e00fc9fe430584aa2ac413d94b51126033c03f89d1040e095c1c8427b8e72353211cc015003a4bec0f241a38b020fa2041c08302770bdca6082f8801f095c12a800f0cde1d0caac813b034608e482a934303c60fc42be9415239908e6aac8406834704ec007866f04aa556432287431bd6095c32c80c90346074c9a181e3224e0fc414a857d0b2a09ec2088305252a0af411c43058e9256fc182441181923c64208960b10723c8a208c57d2596025c6e98f0a84f74d0caac80c92841068e09d800f0cde0954aac86451bd6196406481a309f609ec50d841112c616e482e844d1a0e20ac44184eda0ee16642eb427b819240347708963223d068e09d800f0cde09543228deb0cb203241f891af04f6013c0d189630b7241349f88de511a6)))) (q (q (ReplayFast.packedGroup 6 0x51442768b65168a2c0c5ab875d071a204c3ee889b046e082459b8dc70a522d7a276cef118123114203c27d2df90676007801b0cda018c39a819d05ce095c1f88255257e51a432380cf01a20e1430184071c9e023404989071fb229b4b818173029e311c1e8826f135613b4360830f06c627fa276d0d90456408c216902a880f003c00d866d00c61cd40ce82e707e2095495f94690c8e19ac203850d011a024c27687411259143600782550e6a4afc03194690c8e0e14336866b0c06560461a83e9113e09bc6e38cf1201e2c8c5808b17162229e45928757041214fc93e44ed870a006c04680932836241c1788d2d1fb1101e007801b00c61cd40ce83f104aa4afc1c282cf058e24dc01d8fd905da101a173c6bb0dc1067617382570646067406780d104aa003c1f892bf0e6a018c1c2866d0cd6006c6a18d290c6a224c276803b057e2acc5ff968707d113b60318385019e034400783f11a8619b4694863511260a5417d8255257e0fdc26b85eb04ae006c06482cd05be09f450d8fd90e0a024c286851310e5067612b82e70646067403142e7819e034417d8255001e0fc495f83f709ae1cd403183850cda19ac12b801b01921b6ca2c89a909d634a431a889307d2227cb43826f1152143c55988850032024c01d8cf12dce2fac439419d870a0b9c17086011fb1018e276800f033a187c031825504ae006ca288a43215a2ca45a28b0313de2d8c0d88763072620543fa94fd04ca2f6c56b8b3689db003c031887704ae0c84007819d063219b412a84ed03d6359c0fe80dd129e007c02c8dd9272a180649b82cc89db003c12a819d0cd6187c00d862504ae0c8449786e927ce0c645f984d7052a0bec03180c9166e2ca45a28b0313de08241a488ed1ffe438cb80907a84d32cdc5a28b0328a62d7a0cec00f00c621dc00782550e6a07fc0ce806304ae19640648b65168a42b41b1916d1dde40848bb85a90a210676031800f04ae006c0648319052a13b40cb8747033a037443b860104d22474af78cec89db003c0318877001e1cd412b832105f609540ff80630cd61844a2c84d7019e03440078257003613bc27685f10c6a02340498e0d0c6e224c620461184ae0c8418c9697019e03440318b5b074e18446f5874a874f0b34109c483119d018e031800f074e19b4007874710c61c9cb23821280c7003c431800f074e032412b85eb00c6037433686591aae09a466f94b3202233ac7118df280c70c8418c829510c61b2406e83f707e2355c13482130c02018c66f94932bde342c67d8ee925b1187619c80ed05250e9e47988eb0c3a0e9c1fa800f04ae095400d8a4320221a14312861f0cda19ac35e87411a8a1732488c34906c22a6a35ec01b0ea654ac27846858036290c26b86250cda19ac488890b122a1d4c34286bd201e279c5918b13163a06c4b3b8b1a874f003c12a82570036196406483eb1486404456c83d324f60e9a30ec8eb11e6003c12a825700360fdc1f88a432022187456cc6250c3e19b4335801b1222242c48a87530d0a1af45ed900f0c8e2c445898b0115af0d24add4a438c4a187c336940a91d7003c43188ea935727f45cb8b53171e06cc1b1945a91d7003c479866b04ae0fdc1f884d711d6404406880cf09e22e9c1ea8e0d1c16393ca00810a9127016c6ec958114da224a475c00f07e223cc12a87350cda19ac12b88eb0c8e03440678611059e4a844d5834302a2390c19f49ab9a6a403c4f38b1116362c4c5928349197923ce007866d0cd6095412b801b06420c644d5861f0c4a244449796c32a72350c6918a43256e0fac00a88f294870fc406880cf0c220b349ca953f186926ae12b8321001e095439a89ab0bea18d42d595390c8e0fc24d5c25706320c8400787350bd619b433589ab0b5618d42f885f31a52516444f86b907ea0fa400a801f016e034494f86112b5d26ae12b83190642003c39a866d0cd60fdc1f884eb28b203440678611059a26ac44f83e9003e352cac0814d1a0126ae2f58e0b010222a4a088a43003226aa566c7032a652ace1c289070056069407682f89223189430f866d0cd6006c488890b122a0c843a98685058d290e7328d9b0599286e33682df05c209f40d28d291a86054c38249ab8bd6006c2f99539059a29c424189ab034a0e0c3a382930a3259aa4d5c153011126a635d9652927727bc5b28b29162a2d6c08f92a892671d6c98c45278a4e541c665491398e227d463b92e318e524062cd93710ba523e600d940a91e707f49c648ed823e23ca439d6e710e65854ac548d390be044a449c14f267921ceb73958b26b257acb2f477f8a6614c4546475195b22b3239fce31168e1b0622f8b488d5f1abc540852f15091abe29995888c8f4c2ca27801d07d118e69fe84f08c3b0f4c2784611926e352c68843a787ea3bdc8d391a3205249fc2cc80311c4642421a2c6c129fd042ea6d8b4681070e0c0d2400f8cb2032412a8257001e4afc13d80d10216020c3648771259a19bc3a186472ab218749a181e3224e224c14a857d0b2a1b8494a82bd067e0d143088ab3012e0e9c0b98c472e6e42ec993802f1c464a44210923e8c233c2c8df86391e4242921a2c193224e16540f1934301921abc04b83a702e64d0c3088ce506891abe01e8ab32d46107c1a24639a37a47d489b8e971f610d1643986390ac2222c4138de52132) (q (ReplayFast.packedGroup 6 0x5b12479d2170862484a476c2ff165523ae15b82a120310bd617a955b120d22ee45d8614913f1254ac192109127585c085487398ee0dac55b4839aab624b240ac30d18e90c2e185830914c51d8e26b95c88e7f03b40d2472f8ee21b82360c6c1166a0d941a58b428d832a34b048a7c8d4b0a0c19e41ab83560e3e3ae838e8d0b47448f484292371197e6c08fad20720a8c899463ba3ce40e47829627238d184649e815a8ab74d9cab393871aa91446517872889bb135c51c8c8b145a2afa1afc35f15fd136ea958752880f2e943088b9c8727136c50241d783ae55245df435d86b21a921a3ca05141e541c4ec404180825a8219dc1ff0c7607f2196c64b2c61095e34f92d484ab0234049802a832f053c0cb412182565afa08ed56d1789003e288800f04ae2bb408e89e3080e2bfc3b6812114ea0d2c1ae8aeb15ce58b437c95030afa06240ca95db06762bf426e86848243003c2038aff04ae2bb412a8ae5023a59b4579812115ce0d1c1848aeb14424fec32f88108243003c12b8aed080e2bfc3b481b1003604841c9967105f6149c57e4121801e101c57f857d0eda095c57681b10a220e1440c881110e21f8c196812115ee1b143a986f715f236f457a44078a22003c12b8aed04aa04741af8365069a2b9c53a8aeb029a101a288c00f15d2278c08f825715da0c0c0d887691442206440887e30a220cb453a93ab15e90cb6007825515ca0474b368af31c5e256c103832d2ad51446007825715da047457f836514ea2ba44f183030ab6144232fc2072bb918461b28a8e8bb71bdc3a9452794864fe2288c00f1c62025c29344db941e0d345014331821a043c0154197832e23a40a696aa84cf2f241b28a9483af0d7c1ae8a98824b04840d993ab01f61cbc98e411d801e278c007825715da049457e8763023a196406481b1061e30f4777917710221f8c360908d0a2201349a1955120410496007825715da278c08e873f2bee2bd42978cbd15e22bfcadf8952823b003c577825705f6003c4f1826706460a5419082d115fa13a408e8aed03620e2c40887e30d82205442b825515ca0324afb812506624d0c1f58deb2e4a2bcc0eb865f206a176c25988e68663147c1f883c509722bdc25d8bff15ea0afc6aa84ad26d1049600789e305f6099c57e84e904ae2bb40d8838b10221f8c36080c907ea049441c4267801e2bbc007825715da0bec4f181b1071620443f186c1102a1e94064826726860cc4afb883909d60fac57b861115ea5c9468b84db095a075c82048399e0a479c84f8e9120710cc6007855b13c5099e57681b1071620541f883f7078a135c27595f715ee546c57a411d801e095c57682fb13c606c41c588110fc61b043fd8afd064213a43b18267070a361408e818115ee1b145ff813b04ca2bac19886eb0dde350cb868afe8c23278c57b93bd277d156e2728af48a2345dc8b68eef0b36144220ac4af093646da092c255257e095c19083232e2a04942ad8129082a0fa22adc25706460af412a92bf06425c542ad948304f60fa400a9352824b095c1908255257e006c32483cf28221844092803d2d0e00aa308c89f04ae0c841c283230036156cb49874104f6184495385f30b5a18d23eec6bb0dbd1b0600782550d822b9239fc00f09ae367435c93bc8dab1884313940a8d8307ac95f865f1bd62bca342c30f0d091af657e8ae913c62bfc25b8af48d0b2bb457e89e315ee38cc57a464781ba253a308c76d1bd61b5496643e19b2e0f82294c4752cdd0f8695f948307c1137600784dc8a4f303ca754063a182495483282332425003e0319361001d144e25d971287af166471140b19dfa45b409a8fa480c7095c007865901920954031841f0c520f5c21f8445012e111ca28889f1ba6144c0f592bf01623ffc81a8839206d144e28983fb96ca14e453f43d7801e018c3148257012e393c0648063083e003c222844704aa0fc495f8513019e034404a808f012e10fc31386210c52006c211852707f652945598d4307ae1bea1fdc00f04ae095433580630c52189c21f8445012e023c04a844701a2033c1fd83f107ee188400d86110a5213c2308c3d307aa5242294c66d11f114360a9851687f7032420f83f1257e144c1fb84d705f614341fd8527832e398a1fdc3210036516437d85b307ae37f41fd4513a14246ec81d81911e0d1436286963b0a4e376a286c52115a5108e21184eda8ee2a12211c5210a622e421fdc6c909ae0bec18c96e7052a58ac1fd84a91c0641021fdcefd07da40ca134d6ef153a0d8c552423792623442031c00f10c6018a0cec01b2e0605f20c1c3551539018e0318385001e19ac12a82570036060c30f8625294a1ba46a186f704d2060c0318385001e187c00d8625294a350c37b826f113e033c068866b1a46095437493e70cda5b6c12b83f707e2135c95f83d7033a0fecb20823705f6290c54b86c106920d8418789da846f08dc39f43fb811a024c5594237885a108c821822b21e90676ad98b05168e2ce4a298b6c8307018c1c2800f04aa095c3018735033a08dca2880d109da1434a348b65168a2c0c5ab875d0a2637ac7058b592b6619041fd851f16be060c6e38b368a27003cb3783e707c2560444f814f04dd1436007825504ae4afc96a8deb00b23764ac08e0b02e6053c0a695b317e908de0ce8063001e095412b860305f6) (ReplayFast.packedGroup 6 0x26ac9cb44b18dca12c45e785dd1b3a3bdc437800f0cb2329c4b691a31bf216743e0929d29de175c8c685bb21224afc34dc3f708ce11b45798af1087211622eec6e509622822271c46717ad12c627185dd10de003c3728ca712ae279c4fe81b70ec20fdc52a83ab268627d434d8b8b187612c25c5cb9b0a6214cc6f18c6a94ab138c2ee886f001e255c6538ddd07ed257e12992be89c7177443786e5194e2e2c1fa84e312be119c93d83cd14a9257e007895e9717177437289fc8bbb1b942ee886f001e329c5c5830d12de37b4007830d12de334c1fa83f717361dd400d83b708ce094c58c8649079e4b3431097229717329c37285dd10de003c4c28b8b1bdb11b47424c75ad6e02825c5c00f130a2c8c63a83f507ee2e6c3ba801b076e119c5bd8649079e4b3421b862108b25c8a2eecca70dca21bc6f58d9d17163bdc8d1859d0062003c32c83f707ea37744b78e231bda424426685dd1f3603f44be4ddd88da37cc007866b088a4b24b438ddc9be74bd46ce4ded878a003c32c897f1c4612e4848885b257e206c129967112e92e2e591800f130a0fd4233846d16f62dc432483cd12a62e2c5c29511172d21be43789e310de2bec372886f179e329c6f68ef71b3a468c6fc8afd15ce1efc4158df315ee528c8c683cd2c4137ce0d9875f2a8e2bd26f6c6e510de28226cec11903d240a26b7c0cf108935b66b6900e913b4d0c1fb486f8dca37ac6b78fdf1b3a21bc5cd876f1fbe0e640df847112dd21be4f38fdf18d62c8c3998a7908e225bc23580971d091cce30681b30ec214e4088836d2a2e24cc43786d10e6622726cec6e51ade37ac6f689fd1bfa2e6cb5789d713fa367407f89f49b3b37d46ce8fe125d241aa6cec6d11b3a37ca6fac2b11be937f663583690d3247aa6f6c6e51ade2e6c6f5830d1bda5abc545836701f204547d64df5822a3f826f9c2b1022a3d226f6c30d18d60da43068adb170935be3728ca71bda09646b78b2313ce2c8458980af184e59cc58e4d6f9bd635ba6f6cdeb0dca35bc4f38df32d5e29e458d80fb1bd937ce5918b252a5a469a6f6c1151f3537ae37290f09bc75abc4eb49e99bc627f418089e89bc70c3463a42fda9320bf26edc07f1b4b091c2fc4d8ba00e08bc81c4927924e2162036d27f294e01b2653cb150dca329c6c54d9da5d23f726c5c6e5193235be08c81e91add22966c58b14871f18344528733071d133696b927f099a133c2e494a69b2f1e34238806684b70e0412d4d918cc62d82653cca716c5362e4f782ff1651361605c95349b0308c47604d79a5a240826b7d02922e60adc8d34d6781d20a426b2d65b2af602826aad467250134be238898498ef5be4a804873add221cc606425b870e096612d8258893b127448e4ad38b221162557c58915a518166978aaf0c0a31da6a6d3950e4d06ae1b281aa9a8b0d5c4994d2fa9a22aba696d5152bf5346e2dd8d2e997f18a413149c7997e119423889c69a2333f43374cfb84b2205c131425b801e096a1e5cf3f079533b6151903c90a3347422c413b84fa214409d4cc788b2068a661ccc70a4a330a675c4671775339622c939699bf054c28e4303a93e11941814cd396462c3c18389e6997f274c2338cbe97ab00dc9d3473f88be2f52074c0e90e7d332e1a2890a913f112422d949c8ab7156c6aa84ad113d27b674289f085fb27a417e89ec994f2c5418689ee8dc737242c486e281db38d4288408381da03a4041828c883731cc20d4c7585fe2cca5e7cafd2812278a54cd41d179e2a622edc76f0bb531ce2fb948498e325bc2388b2098a32e0c238897c989b38c460645fb8bee17eca2c49bd8a0612024dcc9b9137a119c6534c3d88da11ac4c14c1b98361194610499ba97211c4232899a984f2c642328b208ca7117c613424d8ca64fcc1264b9bae1e30f41878b9a987b4fbc5a94c19abb60c62608ccb92ba5303e1b68361182130263a488591cdd2fd622c8aca97d70e1435d8d28933330842388998852f15dc14b4bd397e618ca57ccaf910c12f3ea0e8d790956498a5e5c76b2815099e1338bb6977f1dac3934ba5870a59725b6d50524f52cd6b5a8d1c960b15f46914199895e0662580c3351bc60a4a57cd4570c312b8690a8fdd095e497256cc7410e6e1b7a56bd63d179d1a363a487430d1a249a55bc49124910c0e4f98b2d06062d22557caaf15be0d3455b4ad38af618ba568ca7515fe0d74575496b95aa119c4b54acba9624a4c23894b0954b249c22d4a9d8e86116a4bccb6f08e225e254dcad108ca2b2a54cd223095a486a316c5890c590a8e15182b5053a3e2a151d13705463ec254bc59b1d020eca4c7c98f08ce2f4a045d4dd01150666153819895230a8470f44e78eae139a488c9111521075eb7781d692230d6c4884a8f894e5382532c61f28f5298e00793fe8f0f00dc3c34a2d895e2b8250dc76f2805283e3b092f2940b006c9534a03887a5bda30ec6890c39276e28184350af2106c012857b0909191e0f58646836b06a40da49518b4a2542273c30709cd0c761be831c93b306c4669467d82a219f2057c4e1015d2466aad89189357116495f498b9316119c5e549a9a22248a486094d72465256e15a82b71f45253e06381a4925b05e42244915885e10848cc449d893a245248ec91d297a39e21d7c03714ca0eba48ed213243212b47dd49158946))) (q (ReplayFast.packedGroup 6 0x12ec48783050d79243e0488099048a4cb4496890e9be7003c32c80a1083e3704ab896a5017a093a6e0d2991c9e3606810917722da08cc84640b1805202c42784bd7843a2e94a52833705e502c6a348dc11172094c00789e9178602843379559259a593c20f825b01c60a541cc942903120d0c6c09193016234dc5eb4deb87625bd46ca4dc5aab219ba6e0d469001e33ec12d800f04a60e645e1818901c6593c33792cd2ab20d0c6c083051b1722644b64d81a24e078cb52857b1c9a0b226bdce31169525560db81ad12a934de1b6835714f5334e83084991e9d009e9828026816338040588e031d7204d47a14ca786da29e25bac46716e92a1e29c8a8697af261c5c5c46716f90c165c58bd7060928d62d08d372669288e6f98a3506ae288a57bc2c729be0b3a579c03b059d27a64f48cd2944b26bc2338c8a85fb0bf471d4915922a45fc8c449e19b82278451a834b14492b9657d8aff0c162bc24d4c2910795264eabc8b6284af191c12b494d82f60282355c0e9051d174622380a089631dd4966421f83ee09620ecc21f049d00a6372802915de227425880290d3637ac355962315fa3bdc57d8471234617442e78295205207644c987c1253a2534b10846b1c4211645788437234925362358e348d5700a457e8aef0052278c34d8afb0eca12c44d493eb1baa2bac1bd894d2c1a094457f8ae51b8a1bbc31f8af70d5621ec42b84b9078a0fd24d4c69b00522bec6f584b1052a3bdc8d185d1129a03241288993113a40a24c9d5ef299a424495f918c929b00a434d8afb08e225b234dc029001e253457782590d3625b24a6c02915de1dd45e1800f00520fdcb42800f12da4b3444cc46715e5138e271899285e3198c2b040298dca00a2102d4a505ed018e69e9553049d014620f8632805300a443184b100a237ac0148063040a378c9b0902921b608ac8b940518052018c028803f0b561114aa98633129a31acb57960d0141014625882951bd6018c014936100a20816719806307ee04664bb847116c1014677b902923464244026859d29921efc9458d5d0476097406495ee805301449a180631bd6449c08c8e331bd6014489381190aee018c2588ca700520814178901b16c50bc66f580631b220bc2014cca700c6097411d82631bd601448938119096200a44d48e1f113126a66f59127023200f40318d7b1786024439c8839135135eeb52807b049e4cc47204029a24e04642bc803d039601fcab88c43005226a2653c89d00a1226692d8f2f2186406c92f8e77256235ea3e6c05b0c6e29c2178d113045e479a028cdeb096238342588deb00c6362c6c08e33007e014414a8e3d2ae6096445c823b28d2226447787cd0c1e585c04780970872110c49488391fb2547c178874104fa329a720cb6113de2d8c5b2873314fd38f66c084b104a237ac0318d8b1c66033c51c807f13a205b401f80972c2138ce1fb8b6113de58bc5b1960d16ca11ac399952516ad36066f584b11b0238366f18a389b03018c12e823b04c612c46f58d8b052a1f3470f8d8108722fd26c0c0631bd6098c25882951b011f3692d8f2f218641a4a6487cd1ced360670f841f2c7e38346c04e1f81425abc6aa4e0dac7e08c4823906714ae3fda6c5c2951dee40a48d191a52dc253246f187c121224a742dd8e20936b195473140638dca018a4d4ce3d13dd25761838b2a80c7018c6f591270aee04644ae89a92c5e003c3ba82531786258496a49a9913a018a4aec063113a37ac893811926c209ec007962f0eea0e64966818b1c81018e25880631bc6003c6f58295135225746c589b519232d5c2368976936b21dc20f962f1c6925764d484b100c6003c3ba8253178638346ea92bf12c20284b02885d0c0618a421f845512ba26d459b8b6507f629fc0d98761278926d66488467136926a6031800f003626a412c864b1cde19b41fb85ab2592387c7194e6f80c612c46f18d8b9bd628e651c9115046208b48744a399b1641a24d4c253257e0fd2031ca391bd6018c4d482589cc7031412749a984761964b178ef7205242448d1859d289925d64ab8985061e25d2031ca39001e37ac028877517862584050841f00c621dc01f8de108864f8494b964f259a146ca5b8a7f2b2626a2031c4b11bd628e414a800f0eea2f0c050841f1c6a0e640c580630e921924720c2f71c0238f6594830716c5018e20f865912a619bc22383fb00c538d68148e03230528e61fb8deb09620a5451c800f007e38d412c88b90c9622643ec824f00fe4b2413d88389c6b00fc258877517865842361d46903364c3436182f69473196477b90292122468c2ce94c90b764b3a4aec95d08ce28e2719c01d07ea33f49c94e1f87ea0f4c93f939925d5385e12782589c1b003c5e1825312c207f2700c95708ce27ca6f1c2431bc609646ea8d7e9bfb00ec071810d012200aa6fad67b04b137ce1b18349144937b69ab8189269d378e1218e409bbb1d4c23a86c69b3b0054b4a43af801a0eba653d4fb02b531ae12c82630172093a61dd45704b90196019806497af08bc1188ffc94a700cc01b8ea08473293c3068a52840b4decb7c82431baa08e41024bcf84b6038eaa293e501c603847ec942c9717438481746a380764a5c12d86a294ab06f413149ab81d20a4a437c07f01451aa622286328d4703440678ebc8acb1aa42b286a28bbb) (q (ReplayFast.packedGroup 6 0x13da75ac2cd133e233a759d03322560a948e04a33a87a28cc74bc68928350ce60d283391acd30ae48382f88a572a8460e852b185539be37b88b48b4f23242d3859d2445332e3a18cca9bdf37bc7378e969c271a0c9ae4993acc2384a245cb2916ca29fc4c989ee891312242454e97a08a413a709d20d0926488a6f7d0711bde412268bd2632436125c9254cc39c2647c2618d6191e26124c78d4bd9985e14946154ab79856148c60e448989122adc2548bd8956f122455b9218983f14842988c30922714bc2908c1e8f4f244c6618a210f4e345a345d2d724f5127e6e3868b1d2d122e88d849f243e122c9264e97867e0cf434394ce865f0cbc7d74e91829e145a486c90d064118762358b6884e309c430e4e898df234d2742cb69202635ea740c99f0ab503b695f81ff2cca58c42e48193032a03b426a4e798d16371c95e48eb91d65c2230ec1ff2cca18743234e3981de58da248c29d1c720adc248914a9cdf12a424890629c9b2e1c1ac8b3c9c8322ccb8348eb91d641c414e91649c7b38f472082a1202d39068af829d20d538f68f59133054a40e2147c7410e921d3426d40898be60222041c083051d38eea2b927f13692fbe4da927f25812f662499208933f2fbca5f4999933e26625ddc68b05992ec6b668e430795267e235899e869b2f645dd834d176138d60ba9158921f243c30b4e1d83fe191c37c81eb01ba07fc0fe96650c8e007400f8e1c9c670d541b68c528f7b55a49c28fd5092e3efa19bc5fd066e1ef46804e1f8032009495181e49c2f1bec28e437786ee3a245914e018fb20962142c285162d374e3ba82589b2710bc21291b49acb08eca26440f881e364c2c94d4fa97e1c0c3454d31806e00cc7514cc792161c925a6d3cf169931165898b2514f2501c58f4bad8a6638c2595cb1908ce25ba579cd310f852bb600c93ca950f3384a16495d8982377236acb7112ba27c21adcc45176e2eb41a68bc884cf374c13342e789521c3c01340b181621dc4173835b150e02c4576801b05fa1dc436a8d6495db2a1c1ad80b105fa1dc45e1800f12c21dc433792cd2b3a22921afcb17165627c45b9811f25522da21adc0b100360d6c52180b11c020d6e1af8a87016219641ad841f1ac90d6e12c835b0476353a1afc0b100360d7c52180b11c020d7e5438af30cb2331c1adc35b15ce0d7c5764af38162006c2938af29c034a84b864af381621dc45e18659198e17445798af106d22dca579c0b10ee21b84adf86b50d6e2814b4c80b0950f2bcc05896d90ee21aec9c4818b04fa56fc0cd8399150e385a579c25b15e53606adf866e95e72bcc6c04dc186c632f2579c00f01621dc4adf968125421b8435a86b7140a2bca623d4e523621c4c8d44af38142203c579941b15ee340401e82c9013e05d46234af3a9f22bca38bc75b0e2e4d326c5d6b50a95109e09a8edd045e109a6c0c0b1194f56fcb4c4a95952a0d645d643f9907a0fe25dec12b177931d6b768af6988f51946704027804e22b25ebc17b27912ef606195aa950f52d4b8f8c4293db1924b4348f389ee00a234dc8f3085a10bc92b40b1816213dc34d490fa60a0ec2142c46d12dd02c64878285001e02c44f4c46d12e902c6487800f016219b45e1841f0141243e4878285016219b400d89ed173627a4310862707325294ad3490f81624d84058828507e219ac4878a8704b222e471a86c32cfa093a543c66d0cd6003c1cc8bc3031606340508961087e4aec1f485c71c020bdc623846716f60c1c59649cf95060db45be490f84b60fc4007801b07aa0f341678dfd12f5211604281a48ba32b9c6538b24850b17440588845001e107c40780a107e20fdc336866b003609644878625050a273c731897a939f59f45eb93c7029a273c14742858c4a187c00d8285049e4fec0ca818d0db22a1c0be42858c4a006cb3e8bd70dd20a142e39430921f196411d8d4f26c2107c0078bbd18ea243c97b4d4fa2ee45b42cd8e1e98eb11b44c34bbd801e028400d8bbd049e1b641674bbd801e2bce57992d2950f05ec38f82c9174a508a422c0b10ba221141f8866d0cd6196412c93611b022ef454392f706b7243c5aa835b16492ef6007861f0c4a18a44bd83cf1cc62ef422c4a878cb202c49b08d810ba22a1c5788b4706c62dca543c0b126c2174412d884507e2006c167817502de352c6fe4845801e1964050862926c237022e8c00f0ba2107c63a45d181624d841299451070219b4335800f0cb236041cc8bc3031a02842e88629087e4aec6c58d4f108a38cc115902b204640c47a08a870e26058c27c85409a9f003c3368bc326c219ac050825328a20e040718e3a950f353c5438467130d38ee32c8d811c665c1c1158a05204640b42d98a531b2938d645c96d31735311eb6889849773311c5dc4e33a1be435c83c8e0d94a63522663d1771dde45b484686bd80663522058c0b107e21dd412c873b0e721af445c8b9b28d21b0cb6982f7049e16440948cc718851af6058877504b21cec00786bd007a383440794f91b6d383605887750d7a078c1f88029001e38342784e1fa2ee3bbca26908c9c1b096412d801b2ce60f5425d8dfd20ea37ce5ba897c8d7b02c439d876d0eea09646f983f10052003c35e892dab3625ea35ec77504b21db439c801b0132024441c86bd09e1243e1b4836316251af612d967307aa) (ReplayFast.packedGroup 6 0xfdc36d825b0cd6350c37486f3059a203c1494749821e0c5c131810f06260c5c1fb83f109d61b740b893610db6135c14a86c905f6196412d82590cd61d2407a8e130ec227d46bd8e851be64ecc3d347618b4e37bc61880311a2e07723a4c66b04b2096c1668ed1156e156c71d8df282e30c5c0b8871f04c6187c31295d704b105c618986dd0db60c5c131851f24fe135c30182fb003619649b085a704b609643358d431af608ec37588d902ee05c428f95950a9e22147188f3715a105de3de8f5d289a562a0b8c6d902e205dc6a582368d8b156c1e59350821f043c6bb41298e922ffc17c812919f9043e087801b125a19ac30f8625051e1db412d8d4307e2344c3b044db84b6136a10cc5ed04310ce65c38b810a4a3d22087c3f1021e0c8c3ba890d04a64afc33581bd07020c7c49686c5079a4ff41ea8bff0ea62b3c19c8dfd80f6031a496c4f107ed24360878323063e0fdc1f884f107a602843ba8381140a257c5ff866b159d0a061b583691519043e1fb83f1003637f41908385125a0a0415f810f121a0b8c95f805d0db224c40ba81a4925b3f74140cdfd07ee0fc44968f3f064213c448683d30502281279fcdfd06424d84b07492d87ee24b41f84f3796aa3cfc53e4dfda6c23cdc6fe82bf0eea0e041fb83f109e20f4c502866b2e0d37f69b08f3707020fdc1f8801b059a13c41ea8dfc9fbb2bb4aa24f4993ea2cf457a8b87036635163778d449e7f0db44994f378eea0e041fb83f10bd60e543358253014213c41e693fd07aa13040cb8d2a9a3734b43de8d1b1eb9339e1b3834f14f528ae1cd839d23f1277667389dc943b28745154f2f892a46026ecc3eb08ad1c1628687049437045c5fc8a1a9a2f1f0494e85611326345a60fc3cf15492f6660f8bd881e724c40794d6d9ada0aaa61fcdd904c130e661c8c3e8e630c34398429d84560a7224ec4d709392c060438b009e57003c3184a91845e2a422edc0c3282d07661c085da817b02f40ec41d183a24332794c1bb2c7124ee00793d291273a3c44948a5914a24ea75fc1cd26e925061ce89408d2b0e6c34a419d8376067247ac1d1273123762a1928285af0a9c47a429d853a0b5a092c4df02491d363a688dc959b05645664e978866592a293c01b0a4d35de12684451aee0fda4e0cda5156d1e6e3cd84711381398e32a8d791de5324e649857b26b925aea9d896a9bdb0aac946900e9bbf46548c790dd29ae424a61cc30f187135e61e88ef492d75014aaf496992d611c44b4896a86d70dac1b38afe9aef13c4126844507e20f345654c1d86a22baa554c36712220d3c5544c01802e4aaa5cecaed24d52b5e1c081bd02fa4eec0ca814d1ace0f2a243c17d0292053c2434a1b81c213523e5c0e50f9523a693a918a8f974df474b828a849b0934794824d1d160fc43e584f0855b17d45ed93e6849b093444e824d055a34f4265c5ab07ed131626581a4849b23a412694e91cb218cc00d84c50b5a4d0caa9890b07e2098c1c0876f0622286c39344c5849a0b3447494e91cb218cc15694ad04c61dbc188825d072a091c1228ab71d821b1c2628d76855b093416688e904c60c444dc838129d2396412e839517de03140748d9b05592ade19b875290a321444da499195ae11b4235899094371c8438f895d1a45255631b84f091d3093416782c90b5a4d4c00c82631a7a554ca74863300360e043b78ded26ae34040c6895504b9022604494651cc90936474824d0229266653c8ae706aa2c42474c6331cb24eec4cc83cb055626e418f832305be0b843b788e892ab4e6403148e9870209741ca8655018a23a2422c1b312a9060e4888c0103062e72044c089108a3992489c913156d0936126895b8076203c08b424d901e4eec72c863304c6097412d96af0ede218c18f90ab090a256c1e5824d0ab6286a126d6af063e1dbc0de81730e3e286c46784f117fe1b141264a1b933a11b460e495b8ede5abc14882df1d7e1be450d944710a90ab66ef8e650caa398c00e82028557256c154c2a90556475c7a142ab855a0aac7a8495b9af2256c81882b91e810a3e39c828e9e533a2c1fb431d81520c72154c2af05520ac47da4c3198623ca2791c0e90515389671292732a7a3d22790d30d272e093a78ec019008656ba789cfaf20760aec8f84ef7879e194422a4ebf870a0b846944e47a8365592712cfad1c8e40e260bcebf182d384622c92bf1c4933767ed925909364912649ce11029e324a464ccdd0b0634122d3c5a71192413c2cc904a97fb166c5fe49d388d611b44e94ef5817e116a1c1c3830515385e0a98e169de700ac05f967e9de3151c13743e197fe0f8276fcfa5026e3bf23e5c3cd13710a363e5828c9dbb0e14567944325751dfe3bf84ec8a732e5c29c8a8a9d8b3b14235926c846f043c11b47619996136a36bc7610dad30567a683cb18293b66b7f91b299cb33941f8447788ee480274cc033006e3a6276bcb050e420a3a768c4831c260b32764d72d2d920c82763d45909e1389622b845501865812649d35d1c22160c712494f8d3e0b8c4a749c389764e5a4dcc9c3137130f61208117120e039417c4a0d85be0b84474c33911d206924ffcca308ca324a4bccc3d12f127e64ff852513f102fe05f8a0c9d8b49bc642428985124d92760c0e91a0125a623289688c7b18fc31e8b069d7f11c44cb4eb7862a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27c040915308522bc2187c41f1951076ea3492bf03b502be0578b22861727d4187830b10290c3e591830f181938ce1919503064128d62178a349c27203c1484383a64e0e0c7de842b1f6d32e67c184291efd304e6db825c8e532b440d24723a5421c8a090c01b0241146e3b886b489a73bac77287111dd9133e26984cf0e721d0428d8728855b021c1564945870200ec4a24a0d86461f7418c42ed85da3b02041ca0d0105265e609846d132d32a6331890e98b30e84654451199723162282c5050a2137feb3d82629a5319e406c8e5a8d6b1b8433786b50d6e281262fce3118bd044e06781131a5128a63788a28822706fc1c0803b0226088600d82c304a20afc18b803b037e0e04007810d04aa02340b780971a9632bc110863724f613c46ff8a392bfd37fe00788630c660fbc2be8ef51a3537be00796209b171d94a404d8793d60d544f141138226033c42f4d5582f635ba6a9cbf925ae0c7c26881169a9b05ec0714d29807606fc1c08d0e9a37003cae14d178ee6096267ecb4713e20c2458b42178bce085a676c6b91fa5339e2cf87eb0fda1fa49818575114e184c663c5cf0d4132d60188d86995b0a9c72e4c6f8486378ca094c418986244261ec311186335341664c2586425c5c1494b4d85ca07fa593cb4d164d307634f93d4983738c45a84ae59aaa2b92276c4ed244a48147e0914921fe0e7c2f6832705ad0f8695f83e0981f10f442c4bab812e038a2fec5fd04492cbe1e58652963f006c5f98ad924164de2588c1911eb12b0e3b594291d124de237ec9df158636f456045c38c6217cc49345a78b4e170c5888e031fe6013475c45899e46020c0a686fd0b120d0a58dd3f7029a35fa588c5c326c6380c75c4b01888a110c39545c38b8640ca56bc07f13a129cead1802a816f0f5405b45c3a13257bc77e40a58b860292486c90d24c1276601f937f1fb1244602d812e8de700941418e6886a31d9c4ec408785be021c0d24239801e29cc007823883470fc41fb84f115a60f54aa040b78c6e310205ac0b70176068c05a418392221bcc1a8818295a713c4acf84f695a312fca714abd98de0fa20fac5bb03e92ace9e38d8a9553117c65a47a78f4e2c5223ac47507cd2a5600d85b1198d2a4e8078c268cfb0a0c33e4a51886232b2519cad31c75270652892ea8b132ac49fb85890105264e0eb83cb132526767268a849333073402e802a932b26646738c1d14e9264e9b28182925b371c679854e921b41b41169118916b37846ec48b1a30a5bcc7ce461199e61842043c087066a354c6b3488baade2aca442cac508d62af23fccdf109db13b4911859f244113b62cb8599244909a627682cc83af075c13447cbabb24d6c13347a795de0d9c53f440780665224032426984d2101a3b0c7611c662b241ab8aaa8ec32a545e44749853636ba151c2a31bfe33b2140c2810ba10d465d5835115251d1e6dc824f136a563a39fc5a5250d1bce55481828ca7306c2358652853b44448f2915b24ae419492285e705391b1692b92590e224792359c3cb0682060a355c5ab1a79145e2128d988a1f590c235873e89db06940748b0089230d3c1b48b4286d70dac53a42e1910a0b84b5a4487a38244ac1538fa48827006c483894f05f10d261a4836316850eb611690e2870710cc2148fc886bf4edc4ca4339814205e48ac42d98b360eb2134cc0f04d105de696958b0062169c68d40f3803600ac079809a82e30e0c7214125814200ec71a410f9162145a011c10f004605c4a4d83f707e21b6c092817704c5049608780230ed605c4a4d83f70db634a41f88315024a0454120817704ba0b644e08a3285b34f1c56582271c7505de00d86290c4a350c48583cf12f50496087831507e20f141fb86db09d6135c011817129364eec17d8177024a0f2c241855b1a4619ac12e8655159504964f38b1d161e049459786b3279e2fa442d8b1f0ff2148420982d9162209949e3412593ce2c740928a7882ef0c5493f86db0ed6526c9dd817704ba4d443cd8655136a0f2c19b945882ef006c3128d430cd6242c37c83cf1a6a0f2c379402382e205dc011810f07ee1b6c27583f10632006c19c803b18790ce6a7985dc82ef05c4011810f07ee1b74a4d86db1a5213ac26b83f105f6098c12c86591a8608ec9dd85a702ee0ce42ad8483116a0f2c287845916550ce66f98e85051b10fc22c41778a3e23646bd81770bba142421d919a8047043c1fb86dd02e2526c27583f105f60c540118115037a0a3419c965904ba4c3442f8cb28673090408a93bb0d921964129866b289e384c3e596d7090e23ac19c89931bde1584248888b1d66209c2168de68673135c301897d067211b4748835f01325a42243c76116350a36120968a8047043c18a83f70dba1b6c27584d707e205c4a4d93bb051a0e540118aaf2cb2097498694e30d561b12011cd430cd61bac24380230ab5121e9dd86031636121c1e584ed159e2b5a146c31524fe526c364828d0c66097421d8bf4851b147c9dd86031a861bac46c84871a5a1ef47ae958b0b76111c0188d8d0bd6152c1e585090519121e58d89f5170e2bd40d983691265008e011848715da4d52379cc2508ce26720b8c10f062e098c08783f107ee13ac36e81710e924d8414a86c90036196431486250de62efca0287471216384c1e7876127491bce314810f0626) (q (ReplayFast.packedGroup 6 0x39364468fed1d6219647f58e4d1ea207ccb538fc708de1d12726cdff1f863ac47f5888d1fda168432c8c6f1ece513411d944a9bff37fc9a18f509bff003c6ff8f7b007e4b4c4468fed083e10e47e785e51d6219642378c9a9bff22347f685e71d62003c32c93431ea208b464d846d12d922367f58eb10cb24d847a881f30b3a297c7bd8dff0bae22343e48e351bf137fe7f58eb126c23d440f985b91f8e37fc95f4e4395de38d61158fb49bff196475882431ef6074c7da822b1fd61d147e3927f2c1e2b9c1e582dd05550de643b8fc3087e3f3c20f93611ea2379c0c8881f1ece297c5058f7b1f8e01dc1bc4dd7921e365e1178fb49b13198c46fc8631fd907ce7b385bb03e63fb4710888d0f9237e4237c2311f6907ce7b381f310c63f0a0f9c0310b7601346ba81f3047611bcae58d490cc63fb47da945104563dea237c04d0b7635d40f9823b0b3a10bc7f694511ef63ed411588df2aa21f042378e729aeb01342ce80310fa24a2c3c688271106019c451846f1ad12dfe3248b7e9267451c9118cad1f7d1d1e376852512650f2697588f528d10de695c882b009e11341bc83c880af36e44da80570e8d35566208ce085e74e5c17949559fba078c16189550051133e0158d4b0c6e3624267495583c60b0c4aa8d551abb5adc12e4d5592aa0962511c57725a925560b781e3058600ec6aa801b02ea096c086802b0d3e390c6ff895491d3288c47491aa9447288c8ce84972309288e93a84932301255600d81e304b605bc0ba803b1aaa1b644aa81a48727288c1c94d5580fe006c0f1817504b605bc36c81a505820b0c6aa824f224e15dca5392eb05de3574131967b09e1357639784f09aab01fc00d81e30db20434161803b0496304a65ac17b0e55312689c870f2269311e4318022982730745e196b70e76304a60ec26304b2192c1274c0d988e45ec8ba870f22f12d360b183b5895600dc084934707692c76082939b294126364c5846d08be263253cd20f244a126c7e044c5898a1d4a0f4c5ad181a07a239cc00f0e7102be00780ae9397033c0688917001e1aac1f889371a9526be2d286a68b87003c2e141b9837231aa057cb1d13ce2c840578b12929b15f4b8348d3803603a4148808302aa4fb211bc23711a5020e5678082823717cc08d49478bce4c6c28042ed834a0d0c176875292430aac59148a1801e2bea41ac8352a6229e241ac0f92ae918fe31f860d27d11f1e0078789aae611acb0b477993f611944f9434986924b9a39cd4a916a1199e3a087390c8e2d322f8c6771891176616782c7007605ecae34463935e31fc2318c8a88bb17c4a0c430f857a078a180c4af1ae901ae461813500d5085612a93e482470acc533406b8ef201aa029c30f203e45a410a908b0b763bb42ce913b00a619642eb944d111a08ec3e48df9046208ac22e916a80a745a4776830f203e0854845859d0246513411d8052824745a4776830f203e08548458031009a014c11d8d5d1b2e1f42029c05304b9046e2d584370c61014e8b487c7229e08548458053019216ec187901f0b3a3bb42ec803100ce57bc71188350f121e3c333928b111a511467481230602046a3e3c92122961f1c02188a09243032410a908b22d20c3c80f859d1bae3bb445095ef03220a542168d5522c92286187901f0192085484591690b3a3bb41e595ee8f8f0324187901f22d2167410a908b1dda1764018915f1c460fac33183c122d517660648215211645a42dd830f203e16747768031009a019caf787890f1e0a54945888d288a176449082d10d920c7c894445da8a2434a10ad169042a253412190d3061e407c89d82c7201e08ac5734215929a090c869830f203e0854115913a842b0c3c80f8eed006216746fc87bf0f8e1f04415878d253a1174187901f1dda253412190d3047637e43df92ad1142454c57780810f8e209c018859d0492375c2e593f3128e45ac2f38215001632d4aa880c913963e3c09b915f07d64cd48a549479bae251c137843f2296008c5788fd9085a142c8b247458b3a1d146fc494d9dda45a4187901f1bae30744a68b9d852a0f2c6b78b9c983b0c3c80f913b1bae38d414a900f07964afc01d817502de0964b328c1d27ee31b4869822b15de286c4734e3b8d765b7271aceed22d20c3c80f894da9921f0494e87c70f1a1efc41580310b3a4afc22ece55229d10ae18a8258861f078c215830f001e38d48b58c6f22d2434c3318afb045e44ea215c30f019238d48b5908b2686452c5188eec861f25342158e3522d61174893934304c615e48a58bc3227649dc62190d31dda08bc187494d885600f412e809b01022fd2215c45d059200f471a916b08ba44ec71d809f01422534a7c80812d6e1cac8b296d722a610ac5dc4e3b807a11740e58dd71c7605bc0ba810d012200ac34f8e43a68602c271dd13b1c6a45ac2c290d3045e4d0c776914b061f00cc1874407897617721d7c3af080d38d622e8c0d9cae0b2222ed36108ba078a40ac137094a301a22eceed05863e3c017913b22d6449c8b493430b2a452c22e80c90cc610bc99a8e231046422c9818c6f21a608bc280445da686452c8b4803d1dda0b0c7c7802f227645ac187822f21a6512c63792d30476422c20f845c861f45a49a1914b224e165401e8815083e0c3c6f285e7103e434c945944b18de08ec73b908a902b) (ReplayFast.packedGroup 6 0xe5c4048447012a111404b808f083e4d84067801b04a206fc00780c90702243c15f80e904e230c401585a7122e36ac51d836d13fd245e00d83f7016e13c2487d361059a20241c08baa9013003c0b646e38ea60fdc4ae83f08a1f02340b789071fb1005e4ed92b7002e006437144198a1e003c4c64085810a02fc20c434d884a0d322aac2b901b219e49444375891a57f21a6c41f1ca24f6420f8e51086248e448792410b3e15547e5891702ba475415c8711007e0f0c82d80350462077c3e287c310124c0c1ba837307120c94494923507d60d344e9865918fa4b4c2f3910888c305e45688854869b003cacc834d08c22f92494c90f094e2f722aac17b0aa9245e2189239121e107c2aa490f884a3944487841f122e216400791d50786416c118850e922f180ca14490f9ca2180ca14803f083e599c6eb48019002518a35fc25b1a99049612d8124866f1afcad2402180420cda163c737058d227e12d8916855b14c4156485780aa5b02352c1510d49214e2fa938e8c9f0e7c51540bd8c9e02f2057c00f015d1ce601d809b02ea096c6b04733852a2ec20cac195113d0e161c2894e8de7165c6f546ab89ae2db230cc6bf1db918060228f1c8a531684487445f89d21cca1c3c1bb2d7d0cde00a8d78866b096c54342e788660b9a163c743066d0ab60d984e5269909f62358aa8840b11ac22f8ad483d3124c75441cf9956073c7a8849520c5073e24984ad1e8d02be0f4841f015e03241028295039e16ac2d6862b07ee025c16382672df2169a0e7c2050bea07a405781cf19b6298c13e8b1f055a1c7c3908ba5058e0c82156c1e919b636a404780af19b607a458f827d040a513c734825118ee0c8213ec0af00510816a288251040a02bc18c8028840b09f4a5685f5271e0814b0681bf04a20ab2102c1e9039e09f4315968912520964a5685f5039e091c121820505f20c8c3b595db0df239a40128cf084fb07a405793df19b6132c2d58097058e099c13e42c784a2514213ed67d012e073c49494ad1fb235bc19a8c1484272164af941e99a7a16b431980af28a259f4128802904260c8c0f48e32842734f42d680af005218ccb3e86f928a2094406885ab099652b43b58bd3141a1ae40f4935b0a520afc10994572b6107a619a8600815f186427b9451015e186412384f1174e05b2071cb2108d62c5a057c0af0c3213da057c0e30c561864a28824304a2091c2fa81cf0d5609f4057828f09e102be1c38d230de607a4163900f152659cc05746f38c56550c27896b328d222e448d8b0111d11aae31585f5039e0c84494969304fa164a30cc0e30bea073c37986190c562f2a30cc6f301c61daca288251048e214c26b86ab29d23964b4092a11c761ce430c96ad078a56544e58bbf0a3e306c3b2855f1c6221b442b8b269397589446fc46b293d186671d876b0c325a0426b95f307e2237c1f4801f1599237e3a888de8e73038c37985f525421dacb408e5928a2090c79985911cd20094a99885102d91bce0719451048e0e1ca2c86f92cf909f61a284f081c7214ca2882512b2a2abc31993df048e0e1c26b860301c61bcc39c81d704fa1b0239ccc4b0e722d543a393b3169d1bce429877e81c751441c3885301c509f616782cd0de609f4612497789762af2429d45110a652b44bb89cb0e3e091c69195db2e4125de4bb89cb8172214ca5681bb039e025cb3e807f01261be466a8a6d0c6e2efc4e584f492ef214c2a48d3d0b5a396412880b9295a59f4049885526fe4d6c95a86f30bb215f461248df8e720c0c7184853812e18ca36fd57713cd1aceb0682588caf33f4b0b95f52c4919462d5811b124d18fe3ac863e8bdf17bc32b44b9888a008a237cb5f07f62d946df8b4487bb198c64d425f8ca2115442c83dd0b8e116412f86de87bb194422a83d91dee28f432892bb08aa0f641ee88591dee116412e83c513de25dc5ae8b63036612e4236885316ae21a44a9964d0d6611bc1fd479b8ee23442359cdd31a2111be223935e86f31e6c29889c6861307b466e42ed885e32a20f9c2ed11be07cc7f6888d1fd60fdc6c842ed9fd60c240f98fed11be3f0c21784d71d6208047b383791ea231bc176437983e63fb4237830983e63fb41848fcf0bca237c7e1842f06f216846548fea86f3237c7e180331d610c267f581f31fda237c7e1842f0b423ac445188232606135c33182011ece35f47bd8d970a010bb66cb8f7a8403013401985a11bca16ec40f8d4926c64c445f8928b0cc206bcaea8cee83e74d8446f8fc31ea236240f9820111be3f0c446841f084210b43198fcf1fce3bc405042018556380a0f9ceb103e603241bc41f39fd63ac47a88d8911be3f0c6a081f307e24afc93f82010b965a9c02e824904a20344176808f012a29a4074899885db3e8c46f8fc31ea20bb44f88e0306122d1a176c88d0c66073446f8fc31a8210842168fcf1fce020413782cf11521c84794850b1f6a0bb43594d899d62237c7e1888d1a823fac0f98a5f1ef63624064837907e24afc93f9309040209441728a690c6637fc69195cb085a3f9a534c3f7083e10fc7018ce5052a13ac5344379911a0de4adb4d8991be008c72148df91be36247f54dd7813e5a1c4dc48df9bae4d0c7a8846f11bd37feb538e351ef5375e57d888d911a3fb47268f7b0bce37fc7e185a11d6200cc32c842f1bad))) (q (ReplayFast.packedGroup 6 0x122c7b785e717d9122e2ff8c432d6a2922201c2c3087a0bb420f81f304d21c440b584a90cc6158c44b88271bca3aaa176c603087a1cac16181f304d21c440b58bdc84d305ac16181f3057a0a541348fa91f620bb47d285af24d10f862cf88bb0d4d0e362ff8b3518850bb67be86791a6236bc7d7843d05da177c2f3919b1eda0ceeb5a8c4285db167c1764269858607cc0b585e50b3e4d0c7d28fb11a6210a465441c5a6863e920b5c2c3038a3ec416181c503e605ac7518c6f1eb2167ca25823b038f198ca2641c582d60b0c0f982bd052a4d0c63781c51eb63dfca2591270cf208ec7df85790af6310c19296b51d4a39dc3e787ed04f23a3406984851f7107160b58c6f058607cc2cf82bd038a19e47aa944b04763e2c74f8e770fa25134413860f1bc907160b58c6f058607cc388859f057a0a540e38f552896071411d8f8b1d3e0f84a2641c782d60b0c0f987110b3e0af414a81c9038e00cc6d7826907c20b64637825b268607cc0e5944b007a449c03f823b048a15e42bd944d18863d84b5a8f5d1ebe533c23f84610c6e3f6494b42d98d4e4e7c45f4269858607cc14a81c7006636bc0b58c6f26861c442cf82bd05f6449c7b18fe30af215ec62183252d6a09a42e08fc505b21a9c45388af0fd2209c74694d31faa2ea47e542d98f7a5a346d9426998860c9403f81f30b3e0b643de8ba904d217947e541c7838e0b0c75642d983920e6c2cf86a7114e22bc3dd86e7104e182400288ac838f0e6c0b58c6f26860b0c0f987110b3e0af414a912700fe15e42bd8227064a5ad474d85bb038e09a42f286091d4e2ea475584a909164e7c16c4269873616f455341c783e6562c75486a701be1b9c453416b858607cc2cf82bd052a0bec9a1912704d215dc2bc857b0676071c11785e71a3e3e947be8d21073619e47518d311b5e3ebc20188bf103e20943dd85bb0b723d647d393f310ae49fc42a8311110216d433c859f0d4e528438587090d9621e43d4881102d60e3453e44039f4a0e6c2f381c703e6167c7a684971f562ea47d4807708524fd440f92b90f76530c20185b909f2112c4bb8fa68917167c254870f0d4d0cee161833b1d390e06519825c86770b0c0f982bd1ed219e40e48f6d0e224d0c7b791270aee09a401e859f052a00cc19d8daf04763dd41c083e18736167c30786071bca207c41287bb1102331a1c0c0331a2a51347a993f310ae2154b228f710bca28d219dc2c326863dbc0198269073607cc15e8f690cf207242cf833b0b760dfc064825d0cb235246b4860928550dfe02680331c46183c9b1433b85863d4c12c8311067509a67d8822f1eed088e77e822f1da907567578eeb1e761e1c78c41a39ae609e43409250832700f40514153801e068c5ac8b612be2068c0a981d5224e15dc1f2801f037e0e042ab81e3062e094418783e10446169c1cb80970c22122a0a9c2230346075400d839704a206fc0078381019e0c3c0f19127007a0c5c18885770af654ec5778b0316b22d845b18b2913de0cec3af811f0326017c0d281411262054c0aa8a7f16be2cdc0d383551451064e5b18b290d5a2c0c320837f15de006c0c986372dfa1b1c59b875304121bac3f38e2e8447068c007808f2be5068e0ea9343037e0e040f1831107e20fdc0d180251aa9068e111839704a207540f183110676003c893953b0af64d0c1fb8317007a0c3c089801b07021b8c0d184f084470e5c12881d503c60c4419d91270af615dc9a183f707e2169c3fc8317019e06fc089800f01920e04296893d0c7a25dc278891b27fa562c7ae87bd034a16ec331814119ee2a245c980fb11ad068e05b93fd0346054c0aa933c83ab0754089839704a206fc00783810446309c067955901060f2a111c397101209440ea8113037e003c1c0831706223904067801b2ab22ac4b7d807f012a16043a986c70c6e09a20eac2fb001e37bc0ea8809012e088c23289fb15122e0c5ca86ed86da555a1d6c7df04620eb2111c5a700360e5c12881bf07021c94a14872b19e6088c0678505122e5c44046809310aa1bb431b890e922f09442d383970e4a33cc1118d1b18f6006c047809516021bb4487863709aa4afc2d88cca921f044c2d3800f070213c418b83151586243a376cdef0b4e28e43a785a71bde28e468d90f12cea4de231ec00f0c7a023c0b6463da6860e5c2d3872b28521c940898251037e003c0648381019e078c01e80a306221fe420f891b1c3a141453c958b28be3d72296c00f04cb025c0b641d58b4e003c29681d516fa4bbc0b641d58a5a0944583837f001e2de431e89f305f61d640ea836906ae2c6459d83170622506cb6b8b7b165a1bac1328d5e83ab003c5bc860d0a5a094431e8b070226169c00d8397037e03241c090ef04122cec6e3814d2dae033c046809316ee3f640be80e9061e0b7c1388f0b0056016c28f903f29e25c94af581d48a5b0944583837f001e2de431e89f30226169c5418917139e2df4306875921de3ecc10480f916762c646e3831706222ddc5bd8b2d0a5a1bb43569324922f094458385a71252253c8778209122d253e0078b790c1a2df43078b6704a22c1c2d38097150624a46798b3b0412198c876492986aa245e6798b3a8917122c5ad45a79012025c06781bf0b4e25141cb844726c20944007838112d6020c487c3cb184d169e1888317052a) (q (ReplayFast.packedGroup 6 0xd541a58327224655c46bf8251176d16de6f288232606207c3f486630ad715ac51a85630ade0d5413c456b86da0d6472f8ca888f3198c3888139827228d2239c4af09fd103638886790d4e229c20688aa867f072433b80db0b32229c45587e9108e1eec9818d71195a11e423d85bb0b6a184c378870b28690b6e06c8d82841f057420f936100060af43fc820f02c60b6c90f9223244a3c6c21e8663005e481c23990b51c22282c33d8c8f2c9e31bcb86833f0ec111ce331815d1c4616ec0648e212ae2220c4439101255a4c0c46042db80060574107816326c21fe420f82bd05b645148a38ee7229210f43318711227e1794309888f112e224441592b910864a74416913d08e6112ca9785179ad2421a239c51708e6433c064957085b7000c0ae820f02c64d8415e82c3044e0b6c90e9221216610f450591fd0b7231bc27642db82ba083c113800302c64d843fc841f0e220b6c90d90b1087a480c2c08c6f21f90b6e0ae820f0e22000c0b181c90cf2089c2e0802f26c21fe420f829505f6193c2b3856b0b6e16d46738d71195a0df41aa832b2666225c44a878d11022fec35080fb0d9a21ec03487f500960b6a327c15d041e1c4433c822702ba083c9b087f9083e193c040843d0e56198c651800f2d49193e00180d9052a1b8c363839f0c9e282c85446e38bca4a9463790a88d8f072437145c1a6c21fe420f8f151e323c5c766843d0cc61c445058f111e1e193c2f285b90b81089e33c81c90006058c9b087f9083e089c78a8f191e2e10f433187110b763c441cf85e50b831eec4478612844f19e400180d902c64d843fc815d057a0b0c14a802f009a089c90e9221087a16ec90284ed073e01fcab886e70192509a113c00302c64d843fc841f057a0b0c38886c7243610f4901839f0bca160487e807f224e512c2bb85790af6116411383252d6a24cc16b88d50fd2170490a88a723f61a444bb920c8d8f107c2dd86c68dc72a9c1aa878a8d8f1c443318e211106221c206c7e9260632b41aa8562841f4d843fc8003057a3bf489591bf238246f40178663041e4264a2683d71ad2032444195710fd2438c57782091959083e8de9361237e198c8e082bd225619e400180d91dfa00bc3fc841f052a004c8d9952f0d8e282c20680c92d49004e33181c9073a013c2dc8c6f21c6179c4a387b9154e083c00946c7a4fe54bc168844b11ed19066568325000918f62da89b28c2342d4738944a8c1307245168d290cf2002401786a71e323c4478b88811522179476a85750b7631bc7664605ab0a302c90e45ff93c203ec3024415882a4da224aca59117a53b2184c59f0b4a46fa0f6c30903da12b424a9248893b2474547849d095649622dec7110b3e2f8a2abca910aaa481227fc5a501b219e46194405a2864864900855521f1100e3678b1c84d30bb42538269242d0bb6880822f244909a611790f884173b5477187871d9d07fe18b84f282d71cfc6e5400380060b0c0f982bd052a4d847c68fb31fd23abc33c93431f82449c2bb85790af6001c7f2816b1f9a10f4105416b8066166421083b1103e20a4956928b02d61e3c16881ff1eca01346a48e772602019a003c599000d08669bf8fd90671082e7578fc100663fa42cc8fb31f1a08641058269064a5ad48cd8fcd08420ec45ab881f07e20fdc3f48e8d1ae63f5c069970a84d3310c7bc832708d62ce210cc03d1f663e34007964f29f2027c19f8f7901020c9c7e684211671082e01e8fb31f1a2dbc21684211fca3f349bf838d067a3a0c7bc41ff98de07fc7bc823b064e01dc10c416b8fd24a2c67788e31eca31bc7bc40078e2612a416c4005a8f2449a001d34305da00f416181f304d21c440b582bd000a000c1a68cb9000e01fc89380a30af2310c9e38afe800f19e4388859f052a10bc7db8f6f254a0c9c296820b111e229c6638c7c80070014201851f05da0b0c0f982690e2205ac2cf82bd052a001c2de80030bee17fa001cf691ee2000c7b74007807a0af4893937f17a215e49ad8c42800b0bb416181f304d21c440b5859f083e00147e58fbf1766225c41388a31d5900160b586030aae50a44a9866315f5000e1cd867903921c442cf85e51766339c3c5888f112a16d42db92b911021a9c35084970d9a173c3798003000a001c2028d7306fa0cacaaa84fe8bff0b0c0f9816b0b3e0af47c18f8b1efe179465480331d3d17de388859f0bce3304447852da55a1fa429645bd9f163f2c7bb8581864e08a22abc16b058607cc134871115fd14b633c8bec8807100c176860326861122201c2ed058609a40b593430c061cac0f9871107062f42176c2ed0806128e040803d0586449c04f80a30af249e4b5e4403880651045d4448b807a5912201c2bd05da0e3404088a9067e100c01e82c303e609a4388816b09160c9c89380a3176a15e42a3919a89170f0c0f98f6f1ee610bc24b8bcc88070b0c15e82ed02d607cc1348711071a3da41e18f7f010200f40f9859f039610bc660888f1056100c7c284a909463e247c38ba90a065aa42c085f725fe3e0477a844b28ae007c52d92d51ea9100e1e18f7f085e2f32176c2c303e609a4388816b0c060af421e84390e560bb47c48f7f09522f72176c43d08720b0c1768a9905da0b0c0f986790c0610f43958439083e09a4388816b057a0a542018fbd0cc6158c44792ad0fd2) (ReplayFast.packedGroup 6 0xbec14a800302a202cc107800900c200bc2cc8711149a45049b084a722860d2c25d81ff0692318a030c6630e2200bc2cc80d91a5212b42538079020238c403040798e221e543cc87e9260632b4192832706510186331802f083e01841eb85990e2234a42568679026601e43f48cad1ae20c941938329112a22043509475118d0ca620f86130bbe179462190f5087a43ea03cc6790cc61c442cc8807111e229c1b886130d420dec19585e10d961b3498788c680c303643318711005e166406580cd0b7a0404098806100f2220c447856680f319e406c81c90e2216643f48cad1ae20dec1938329030e1ecc3fb80790c2622544488881253a1a846b4946c80f315c42f280790eed16f633187110b321e643cb9303253a159e30985671c41002606e80b30b32083c69c8efd0e22198c14a82bd00064d840a880090b7a223c28f8ee70cf2072421e85c11e2216ec1cf8be68b7b107c30985e5087a3c422b5c8a711564c0c2b186130446159c2b8851380fe1b9a004cee70cf20364388841f08923c5404084ad118a34a454888a7115600241059303107e1b9a107cd3900060af406e93612292036478c802f237e083c0a882950a2604243ca87e9195a0d5c5e2451381ba4d8410791bf0e0e054400184a70d2e144c563831704cd144e9b080dd012e0f1c13192171aae593c5bf8e2a89ff38c463043c7862e2d8a107c0b30b3203740a8936100060af414a82fb1a723c648a4802f149a34a490784ad094e083c1a58ac9012e26dc2388e311946512c1298c6286974bbc53f420fa37e43fc24f832715564bbc62940b381ba4d840598d39244102ce06e80b31a723c5a059c59f01ba054420f8003057a0b0c14a802f041e12b469c921b237a38b48a387110392036433c843d24060e7c2f2858121fa0d2c35088a7115e22ac3f487bb0f3a4c0c4998d710d620404309832506560ca409881330cba19946bf887d0476032c056804900e602ca1a5c20f1a72037400184a70936483490a86c915a5083e001802f0b3e03740a882bd052a083c69487111a7246f2107cd39228d037600180dd095e2d6a06ed3611be2000c01b83ab02a2107c15e82c3052a014c06c8dcd17aa0ed440f882b01ba47d478691f7065e3d349b486631a92429cb7f91cf105a10f48ec40dd80060af402980d9006e0a540a8841f26c237c41d58dcd103e1fa441592ad17aa126425283b503920e6c161820f01ba075474a86051cea494cb4e9231009e20b4a518d070eee490c259844b00de140c27985fb083903761d58003057a014c06c829526c237c40a88bd5094a107c6e6881f255a20ac3f4820f006e208c9818821253a0bec18e841f02a24d846f883ab00060af402980d9052a2f542528dcd103e4ab441587e9041e08bc20f93611be2000c1d58dcd103e20ac15e805301b20a540a88bd5093212941da82c30cc60d2cac58f351e62082c21e80dd1e4a512c74384590a263c7a1a5c41f26c237c40018dcd103e20ac15e805301b20a540a88bd5093212941da80371a920374ada9083087a282c885882d220d037606e912718de512c2bc857b218e42fc86282451886533c2308e4b268a2b1218ec6631952158c2b3856f0bc2178c38685d304f209dc356954d06f63312107c2c315322b843de936124ce000c15e805301b20a5421e924102d2057c8904169845e0c9c03b821682bf4904029944b224e11642bb85790af6310c19296b504f211fc4bb856909660f1c9174151883e4d8400182bd052a057469c87f9041e057c0b4805323ea499c06c8dcd02c6207c4119263255a1fa4981843d248223048909571224e512c2bc857b04a2310c3e583252d6a054424281a282d3057c17d8295057a000c9b08d39041e00dc3fc815d083e12bc9708825104622049818169226e459c0b187110b7a45841b0822f027210f486886592ae2512c22c825118b505a69708825110220a43cf881f0fd212bc06c86791ae232b423994a114ce26bc8f98f090eae069c09b870f275a1eb40b4415f85f60a5415e800326c234e410787f9083e057c0d5cdcd103e20a441287e90f3e22040d58f0b1e7611cc77541ab9b9a208c98188251102207c3f480370cc606ac0298f0d01b215aa0d5c663006e12bc09c870f09a6067c6b88cad1096069c08f813f0f4605a20afc29500064d8469c820f006e1fe420f8de5103e20a4412882b0fd21e7c44081ab095e0d2c0b1815f02c213fc033847926c20af48b1843d22a220b48a68a0b2111019e6f288290f1e207c94585bb009a39dc6778bfd29160c74033434b883e34e49b0820f052a0af400181ab095e37944128881103e1fa41a59139195a212c33c814311ca26ba1a5cd39041e000c0d58663095e0d2c0078c968697057469c8003041e06ac25786632d4a020403d8c972d6228920d5cd3900064d840ae81ab0a3e058c395844923ee020433196a5001e4a120d5cd39041e107c6f2881f1056000c9b08037035647c48fb843d0cc6476441691cf1416352485341ab80060af402980d91a72083c20f8de5103e1fa441592ad05f60a549b080370ff205742db9265087a490c4169231069609e433f864f03560db497e91232ae22edc128944a8c9f4d8415e80530006036414a8d39041e107c6f2881f0fd20d2c13982d12516449c93f8579219639dc5b28b3704762f6a1a5c15d064a)))) (q (q (ReplayFast.packedGroup 6 0x42241fb83f10bba12cc25d857322ad02ce20f8dcd104a2204414879f103e1fa4239882b095e00dc605881525b6034c8ae9157000e458c05980dd134a1b24278815f896612eca51914c81bb19c43478d8f26aa13ac56e40b385b219c46c784850a862b7a003c4af1816034c389800701ba1502030c00b26c2000c15e829500c212b405993430ff246fc78c91490e26058c0178d2881674d0c00580610e1e167c00184ad083e4d8415e82950166058c0af80d90cf234a4462802f1e2e198c2b5415f852a0af40018009001601849b0851f0166068c22480810e1e167c20f91470cc6240c309822f0bbe433c1128c6f0476057a0d1c3f70e1e12b444a88810d2223142b286790d922b4c8a040dd89f219c424240b3a37a44ac33c88c5114e22ac3f49303195a0c94387859f0a3e107c22486630c26179c2c890e280c3002c004936100060af414a80b30b32018406e9343225646ec0e48679087a0fdc1f891b50cc60e7c2f280eb236e126c0d18949213103768df844323dd01869a180dd26c2487415e91451e2a1cac00580b30b3200f4004841f00060b0c14a82fb07ee0fc422480810cc601840ae8227081a42bc2ad85cb27e649fc4cc84bb062219f42ff40dd801602cc2cc800926c2000c15e82c3052a10f41fb83f101ba481478c9149073e00bc06c867901d629e490781a32166089c2dd810909da144c3ca41a38bba49fc25982d110610376005871100120fc41fb843d0166107c00182bd052a0bec07580dd254a068c0d59141219e198c24d8677045e0f820d5c39f0e2216642c090f70cc6126c19f8690834743d489f822f0bed037689385790b3231bca258c4304760c940af80dd1e22071c854415f9dce071c84340dd8bca0e7c0e4867919ce32b2059c00b0012107c9b08003057a0b0c14a80b326861fe490d9221228e10f438883f707e2480c2c090fd18de03ac85887bd044e1822059d1bd088647b2039c8d11959002e01e936126861fe400182bd00a60364004841f052a0fdc1f880730016147c224808101664afc4cc927f05a2057c6e68b4d103e1fa413b8e6b0ce203748f1415f8a3e1cac8e0871518de440417686a5295502ce005807326c24d0c3fc800301660af402980d9083e0a540af802f169a47d4080c101214d057e28f84490e561fe48e09223216a1c54331944d047621841768afe801701cc9b093430ff202cc20f800b103e223c45191c12446487c331843d240e34341768c6f2896359485a400b80e600249a183f107ee4d843fc80b3057a014c956928b00164704911921f087a481c1cf85e502d244040af921109761774308415f8fd20af402981c9052a1a0473587bb05a216ec93f90b480171fa4004934307e20fdc01e8003016600bc15e805301b2072414a839b00161ddc037815f03564afc93f899905a209dc1398e6b0ce20c9470f80dd23c60c9c887415f8fd220ac956807300124d0c1fb93610ff2000c15e805301b2107c161829523ea498c21e92410bca05a4890815f1b9a208c98180d90f7a068c5ea835906aa186a0d5c07300124d0c1f883f726c21fe400180b3005e0af4029841f05860a540a880eb005e03643318d49214e3d742db8bd481d712ec0754151a18e04063318d4881d7449c12d857b08fe4d542a2850701d63f64576400ba5721fa4039800926860fc41fb93610ff2000c059802f057a014c06c841f05860a54005804d0202429c86390c9087a16dc85e8c0b28923d7489384f90976543a080c00926860fc41fb8003057a014c06c829524fe0b4413b8e6b0202498c928843d080d04069a1841f26c21fe40018dcd10424a740ff807281bb12ec4e193b308fd01ce004934307e20fdc9b087f90166000c15e805301b2107c14a922523ee37345a6881f24ca211c21e8073009a432c70889c3272e494c25986811bed01ce20f80d923ee2d34932843d24863734414879f103e1fa41cd802f0392074c3bb807500ee01cc89180dd02ba55c4064936281bb3a4c1e284d7005e036420f8c0b02021264098813324a61e143c984bb0fb6216c11a84b514ea4bbc5f08dbb0e2d02ce79c93611e76165c7868003057a014c06c8009083e0b0c14a82fb26860fdc78d83f109ae00dc6e6881f1042208c3f4929d260606ac60583b52b160c7479a822f087a082ca25912708b215dc2bc857b067625da004c0b301ba002469c9222816734e49b0815101ba00240598b652382489438a921f14fe025c10789ad087a4dba107d3612c9e002406e91c1057a014c0b991271c9615e4621910105da09aa059d42925de599c69c8ac50cc64892004cd39001101e609b8a4480130a54161800302a203740598009057a44ac194820f0cc601e4387936104510ca62cc84a71dbe100a114d1b9298e0bec1e38c5f09fe096436e881680f305449b0834b16c90026107871101ba0024059859902a2107c00182bd052a0bec331806100f2158c309822f0bbe433c5588c6f04765134843407985f60a54001815101ba02cc107800900c2198c3888599083e0af4448929d0652451403c843d064a44fc11490cf18de145a194c891253a225444088c503ff15a47104079912a220444b879d111e20ac06e82bd0006002401781510166166414a820f0e22293417d80612282451421e913f105a44f403c81050aca04dc3649143097613ca03cc2bd01ba) (q (ReplayFast.packedGroup 6 0x4a746b4909882730f0c1f84107873e01dc98340eb80021e1c00140dd8002000c3c3800300c200bc00080d9052a02b408487950fd232b4192800b000a438a056c00900060b0c25684a709360f0c19791b91aae438c8db912729f201e42bc857b1b0a1182038ccad0fde209c1804061800200249b0800300c23cec78580711dc20c9c65687ef104e0c041e18f1880e34d840308009057a0b0c03383c303a9019e0ae807880c300241e180611e1a167c0008003052a0bec77e80ad0601018614a800300ce000433c871101b60024030815d02c60f0c0388f1481b700dc257816a80e301e476a82230aaa122c788406180ce1c44030800100060a543c393431aae01c40698ed5044601ce193807281a700f400482bd224e53e400280790af24dfc1a0817924ee36143a1850480e31c442cf800100124d8400182bd052a3c542568a911daa0e34304406780c2000c0008009057a036c9a18f1b0b4201c40ae81631e6a01e4771842f1b9a207c41192ad260623040334079807a21ba038cf1b0b4200f468580d9052a2f5425584a51e6a3cc42178dcd103e1fa413c867100e208bc9bf8ee327ee0864122818b15a101c66e68829101a0a545d783732d6a2982030c009057a0b0c774806109ae034c03c8f2d1a12000c00080d900120af414a82fb01b609e43f88829109e523c0388ee3224e0e342d78f251b423c6a038c0d904f21fac3eb87ef0f3a08bc2f38d5b042e041c0848d3300e2069c3f240db80020c9419380051dc501e6161800900f2034e1e1958a80f31c442cf82bd1dd20004001829515221a9c45388af0fd2209c6568301064a00149a18ed480c3000400180611e623c9c24d86911522229c76d87e90c81018600483c300c1019e2458f2480c30af47748003000203649b082c3052a1fe4ac580610e223c6c01b83b317aa207c1ac8e6c80c30b0cac582bd1dd2000c00080d900120a540308f1b1e5a00dc1d98bd5103e208c3f48847260609e4136832706aa13e47718bb31a3a3c92030c2c32b160af4774800100060a5454886a711aa22bc19288270602001476a40458a063472003cbd502ba5c4436e84f080030af4029800926c2000c14a82fb00021cac00380450786014c8a2912b095a1c4c52840458b3e01848b08045226d018625780370b3e0ecc412888100c231240334061895e00dc2cf83b3104a220423c4045886604fa003d16722723bac8b18599005e058c1f9915707864524216800680030af40049361000201141e19148808b000415e80530012000c2cf80450786355c8a3912b0cc61c4403083f100f244fc21285e50c26225401e9127110208642bd86910316066c26194e3228101e61e1912b071a433c11785e718fa225444086912282019604096a880c30af4029800100120f0c8958711228e198c9b08061084a44fc1c68081007a449c8678579045e466c0518547179101866448755190901160008045057a00241e19142808b0af40008009008a0f0c8954045857a0024000804507863b9a022c2bd00a61c44001800126c20184005c04500150186029914707ee198c3678079285231ecb338bf31941002e00492b280030af4029800926c2000c14a800b01a6000402984af00c100061808825110220a43c7879f095e00dc8b38eeb22ba1b3c09b8d6b000215a40328471152d034e00182bd00a6002c25793611be200dc004829501a6036c33b8bd502d603740ae913906da122c8a8842117810376029867701b612bc6f8803717aa05ac0ae8711226e10bc3318c85001e0282069c00b057a014c00184af00124d8403091671dd6455c45f8c7f103e1084415915102be449c2bd8a1080c310bc63f400b857a014c00184af26c237c401b8009052a0c0440f8829104a211c3cf888100c2002a033c6630271018606d95fd08f6154c96d400b80060af40298301103e20ac1d583f107ee12bc00493610016459c775915702be009c8a8842116d1009e4de80252d51002e00182bd00a60024257842f16d1002617d8295057a000c20f8009001601849b08df100ce034c06e813f006e1c442578dcd104a22044d7856f004e1a441d5866307ee0fc48b080eb22a904fe38893a1006e12bc6e68825110226bc2b780270ebe19cc33a8163180e13a4331865d1ba24c8206ec2fb052a000c004800b00c24d846f8806701a600dc15e913701ba15bc33b813f0cc60b9a09fd131075644d41fb80eb07e1037615e82fb052a000c004800b00c24d846f8806701a6107c89b8dcd104a220440f8847006e0eac6d78d6b226a44cc1f886631a92421421e80eb0bba44c4259857281a7107c6e680ad904a2204414879f103e20842578679135e1c24a5087570fd235c4356819f023e1e1c0d38cad028611cc1cd80b31e12212c056813f06661e8431e8ae281671e1c0cf81a70fd232b40a18d710cf203640e484af006e0e6c46680ad0666179c3dd8049092a16d43c84049809201c43bb40ad8d5a0df408f80d9039200dc1cd87ff10061ff43fa88b7030e21fc66c94ed015a16d432d85e1047a190a033c295057a000c9b080610016019c89c8787083e37c46e6881f0fd232b42578825110219e44d791f310960d72033c41f00124d840308df100063734412888110521e7c40f88470fd2002c257803707560af414a84731a66459c77580b302c605848b18067087a) (ReplayFast.packedGroup 6 0x8bc0394005804e002415e807929f2001400793c715c9012600582950006018400380010cf2004c0138711008a036c16d802f00d200249b082bd24260124032815d00ce2acc0024067a1f209a4039406580f2122c134840480931c442cf8a911a52019c87c404580ca0a54001800100c200bc0098007004e01a400587110b3e011402488d5242901a6388859f095a058c69440658026001c0138711000219e4001829501b501260058013000e009c01e80010012000c6ab921b008a32b43f488a70d22483489382190af6062c0cd8ad0808b002c0098001064a0c9c00290fc804f4d0c00380010006009c0388001000e19e40098003052a036c1ac8786804f4d843fc8001000e19e403081c90012000c161829524420b6c90b8049195a1fbc3f6802728e629e40228069010201946e491fd0bbe16e41ce857480d3000c030802f000203640e49361240a0e7c3c0804d009e42cc20391fc808b0b0c9b08a79000e000ca398001009232b43f78833052a018416d921700120044037819302e601148fe85b91a0e0b5c2ef83ff17524812022c00926c20af403284bb240a236403b83410089009e00180070002012465687e926c21fe4009806100120a540134049802600049b08325064e011600290fe804f00f433c802f01b21e5445381090d4e05740b1836d00f2487487f96450aad001e01e93610092004c0008009057a001c921804507864894210802702ba01e4891832716724dfc19e4027a6c2012400483c3244a001c92184210026000c00080d9052a302c0348005004e0c9c891406980924d84004804507864894001849924a63a54069849e804f01249b08009004e01141e192250006000406c80072486108414a8c0b0932494c01e8e95155a449c2bd821903361182022d3610092004c001800101b2002414a926502c6011421693a8800f020401e936100923a54013800300020364004829503964d0c89384a3244a1fe42bc82191b9218dc9298499000d01260058049004e004c001800101b200249b082bd052a00f4a7c91270ff215ec12d809f014201ec0ae96d700ea44040348bd5223a1264230910e80eb08bc2ea404980120f0c9b087f90192000c030802f001201d401e80491aae488c89380d10aee198c71190b527e60174b5193771fb1012601e807526c21fe400980610006000406c82c3052a072c034804902ba02340dd91270aee02ac0b980c9019e096c7ec83a527e62f545188f5c815706ec046803d0006018401792632a7e2664217815080930a54001800101b2004c9b087f900d2018400480790156128c88e8049247902ae03a8027007a002489380d10aee096c61a95812d465914261891107d20c445ef885880eb449c0f0857726c2003c00482bd04b60fc45e394290e565ab410c937f02a64fcc9ad800518d501a62198b4c80934fd43ea8168804f0024013804907864862024c00b07ee009c0018061026e0124009800926c20af450382ed00f253e400293c704710126013800926c201161e19224804f000c030800101b24d8416182950756009c92f8e75026e1fe455c402785f60b0c00180090002018400985a107560e6c01780d903920a5401384a51b66127473d8045246e10a42f293f5103e20a4956928b0f1e05a488b8c6f218a16ec0268d491cee16fc3dd87770cc2196c055867f00ea01a4099813110f901161d588cf008a445c24f832707560fdc2178c4e804f168401780d917aa2ae41d9815d02c604dc40f9259255a00f403c911702d2591491b401380c2000c00080d926c20b0c14a801323ee002c8e085a1004e47ac7a68c68804f002c009936123ee4704217801323ea002c8e080610012379440f882b224e15e401391cf1a0e112c965882d23b1009e009936123ee018400591c123ea000c01781010026018400591c123ea449c2bb803d1bca207c3f48e1b0002002414a927f27e60b4410c8e6b0946101c8f14013a6864d840098e15000219e40018061005e03640e48009052a46fc184839b095e47cc16c88bf0f0e067c4d28757103e057409981310d961fa403c8cad1b7643bc0a193c5009214fc43e85e90b6a1a52009c0090786004c0ae859f000219e400182c301ba12b4257849b1e9a0cbc05691b70bce46f40018061005e000406c81c90012009c09c80ea81bb004c0ae859f000219e4030800900060a5405991bd007a037499480eb801203ac2f3803d1aae000c030802f000203640e491b5020e42642e593f301420344b5140eb80f2438a06ec59f0cf200bc06c81c9016646f401380790bce438a059c59f0cf200bc0b58301134a1c2c384881f105220843cf80b2804f46cc01e839d009e16e43db878100de028a009c59f000219e40018061005e03640e4800905860a5406e85e701d6009c1df91bd0652198c8dc8013021204fc3ca94cb2365004e1df85e70b3e19e401780d9039212b424d832f236e04e48da8d93020e42640098ed88273020428196a9082e46cc225804f0b722502013c0dd0bce03ac2cf80010cf2000c030802f01b2072400482950272057c5268d29095a129c1e191b9237a009c8dd415f800600240008061005e03742f3813901d6167c33c80d903921c3c00591bd07ee46ec331813f0936009e8db84bb004e46d42ee8107213104fe0018061005e000406c8295265e0424168879724fe))) (q (ReplayFast.packedGroup 6 0x96c074422784b60e1a112c25b29c5088e12d8c72842f096c582420f84b63042105c25b2e0d080612d966e83ff096ca2c41fd84b659920f5c25b0d3d079612d8c3e83c3096c75f41d584b624ea0e5c25b1fb1072612d88dc838f096c6a541c584b6350a0d5c25b1a69069612d8d2a8347096c691419f84b6343a0c8c25b0751061e12d8d0082d7096c67c416984b633820b1c25b195d058612d8ace82bf096c1d2415184b628ba09fc25b10bd04e612d87528267096c0d2413187962b9a084c14511f5041e12d95b88203096c39440ff84b605bc19881751a9503e61f5844881d7096c4598682818f096ca4b80c71a1d037614f82a103e5036e0d394f681b30454069c36701f2012a056c0af0141022e16680010591012e0258fb080e310e4b47404b81a63ebc0568f431d46012c7d985a300f23e94331843100e237e41168f6d01163ea42f280d9110e4c0c309870f03e503660568f431d4601c46fc804b1f6608b47b686630b46381c6b480d880e302b40258fb31e86034c7d784310cc6168c3e187c126064a7402c8e071ad201c206ccfa72d4e3d62069c0d301b23ea403c8fa5002e00fcb4740d980963ecc33180ad1d463d0c03c8fa5002e17942128c9b045a3db401f92d281a701e42218fa4815b071403cc0791d4502ae21780d880f300cc0258fb3266a01e47a18821253a3ec40258fb300ce07cc7c886d105e101e6019804b1f6616847d880ab045a3db40568de5103e20a4410882b0f1e4a740698fad00f23e9cb538f5901b3198c11940d39f6202b46f28821253a380c0258fb3015608b47b68033002e135c0698f590486097432c86f30ac21a640f940d39bca208494e881f038616841cd82330b760804b7886070d2502b60258fb3015608b47b68fb10b4210a43078fa91afa21846b28f588157012c7d9842f2b9501661168500802f012c7d98051083e109421784311f523e947d780171d463eac0f9859f00b23d647d886630b7651342eb823b1106218462c8f6c80b3096c028804b1f6610bc7d284251f52107c2188faf002e3eac0f986770b3e006c040803f13b2241c31b8ea3001e07ac6be934300b23db47a18a71045a00c416683cb1732077c5d18a010f8a182c331866511021a841ba87f280a302ac7518f43006203240258fb31f62198c1c889631eb23e9c450822d00a102ae05593431f4a34c40258fb30b423a8c00780c91f620fdc1f886632626388c2258f5913864e5c03381f31f5613ac7c886d1092e3332055c00f00963ecc6c88fb080e70a549dd82aa80e33d647d38051ad4e3db2025cea310c63e947d893611e8601cc7ac8d751cee08ec0258f91016201d40288a5680974d847a18fa51f6201cc7ac8d751cee08eca288f6d009601c4577842104123ea459b8dc704dd01ce9b08fb11f4a166c52f80ab009602b45ab8073087e4d8c505804f1f4d02b65778f6d26c23d0c21684211f5e3ea42f98e0b04de2ea46e381f31f562cdc24b820918f22c0c1e5930928ad02ae9b08f431f2202ac21684211f5e3ea42f981f31752579424b8faa81573e449b08f430552380a03cd4a31c92138467440758d660972039cf4307563a8c0398f5914ae3e44025807080e73a8c7a18de710521f24a6480c910424a7440f92b90b5234c41d58a5f1eda01d42b08d9529de16cc7d3805d00e6111c21f8faf1f5235646cc8fab0896270c1fb83e480e7096c52f8f6d052a02844078079089636647d4826f00e6113c6e3866d19e20f2a03cc05d0d920a541f280231f220c3450b96b7149d01d67b680c90cb201cc7d484691b3101ce14a9691087e09bc00c8e591b8e26a2038cea31bca34c440f92b92516352473b819104762d5c234843f28a23ea46cc8f6c80970fc403880231f4a01cc0258fb080e701cc0378f4280e73e940118ea3015e3db406481911bce3d6440f92b9088e10fc7d78fa91ab236647d5844b13860fda025cea3001e032403985f30c62012c2d682511e864afc58840738b363a8c451881f257202bc7b68fa91b32112c2d3804b801e18cc383859b1d46228c41487c9019207cc0378f432992286498b9363168e2dbc025835080e3008c7d2807108423ea2038c25b001e107c31985f30c62132c2168faf1c161c7c1e6844f1d8d01be00093ba80d309f465240678002078a032c1bd063101864fa89d701fe279a022cc39143a2972017c1ad12ce2772013c435002d004e009823104563de2009cf4f045e3cf2008c42b03f9002e3b8881680130eb4af3400798fe28dc27295de800b00040f34003817e115a000c001000e19e4009800300c200bc0048295004e167c388800b00d2011406d8011000a34a4353815d114e01e43f4884721f632b41aa866307c2177c952919b0102372427c96b921ed0046388859f0cf208bc19385e7195a14b43f5888f114e1f5c30a86a1042e173c00882d68093003c4fd4005800a002c001800709360a5400086790026009c38880db21ee127c02480fb1b0d01260028003000e126c024800b052a018400086790026009c38880db1aae00bc034803d0012019487b90fb00ce4dfc05080a300f6449c2bd8fd901a22b42033c0050016000c003849b052a000433c8013004e1c4406d90f71aae00f4004806703360862033c04900160a540018007000219e400980270e22036c6ab803d08c215ec0f240658e22) (q (ReplayFast.packedGroup 6 0x198c6b48f56845f01647c9803f077a01641f08f92845701647c994bb00b23e4c7cf843908860e744ea40ad80b24d0c7c94059815a3e849b0805908d602b47d08f9f1e820f746f3881f251608bc1158f6a845f3a84a288a5f047639dc7ab40ad80b2198c7cf4059845e3dac1d580ad00b23e7a056c22f1ed60eac52f80b107e6107c210842d015a18cc7cb8cd71f390fce1178f6b14be3d5c7068f9e845f08bc7a0822b045e3d0401c85a907ba3e8421785e719523e7a1eecf412b963d041d58421085a3e5c7ce85f3175241d41558c36845f3a841ee93611f4208bc7c843dd807a0f7421784211f423e5c2d6829887bb3e7c2cd8de510464c0c28093611f4101667d080591f2610bc3318c6f1c1a3d5a02ccf93085e198c2cb8f410156379c7ab8823260601647b58d7d1f2e0f74686439d9f3a3e8420f8f9708920e743318597089a0fcc417882d1d410fce2f2883b260610042928612845708ac7c843e19f420f0c7508f9f0cc63d0401f83e1073b0e747ca43e18e8a258c11680c925a63daa1efc1bd28650f1e30183c31f3e3e4415582cf0e2230bc3aa866318590c3620f81f3061a0f1c1e18f4107bb08c47c8430d883e0f1c1868f9908623e7401384251f2d0c361e18f4127b212347cd83eb1f3e3a841868f94878f10bc7c943c5905a1134492882e877f17b4116842507b90ed634e81f283c3172c02e81e0872700ec09f8998870710dc2d5811b08ba071205ac439007e020402e85cb039a378404f810301a202d40f042c1887e53cc49b81ca80870f0c1678e8b2c9e4e742bd8043001e4b4ca0d84f115ee04b409241e7876a0becb5b82c103ce02c4175872f17350b061da827f05820becb5b839f007a4d0c893825926a615e432587d91886093c17582e903ee2464397826901220204b1196172b660e0c2138392876b0bec164c00f12aa0b240f142f3a5d60fa42e382f28767119c02243ad89e200a21cfc2fb073e149c1d142fd9c760bf21d1c39f05f638ec1d196af11be195a1d1c3a30c56188c1cf82fb0753006c5e543a38a920e7c3b582fb0e450e7e17d96af073e0e8c5cd85492d5e02646d4821f012224621d1c2fb2d5e0e8c4f49616874b05cc049808d120e072a1d1c2fb001e5abc3c4421f802a007410f8838873f0becb5788b8847f050c104823e873b0fac014439ba79a1ed21c8c92f03450e1e7188b1281e303c41bfc7732a310dee07d80fd153d08e670885090a1608e21bac6cf006a0aec7308d8d0f8a15a44408d6a80ab01546fe4079a35e01e21b9c5a31cc21c3c579437180363bca154c0312bc5069649881a4852312ec28a42278df6146423e83a2841f1dac8554205840a2a6a00bc0c900120fe40fd80171b4e01342084017802e334a0fdc4fb06fe210200bc1fb002e12648f041fb802608ac24c910c83af13ec208419789ae1a2a081c0cf044d01e651c83f90012040c009807882e3268c31489ac81e335dc27b4065819e2552008c8630ee2003c3358011087e18a435a802300ca31b418b88a480cb003c12c84591c5500be0078e2a8023003c00d826100ca008c0788011049200bc2bb85830b962a944d1402f80ca003c13080f1004600bc9b0820327e60c4c09283cb132d03c6032800f101e00bc33580f1062e0964045803b25a636da078c065001e008c017936112b60f2c007899680cb003c130866b0ee203c2017c66b0ee2003c017826100ca03c6950820f01610196007802f101e0984335877102c24d840118065119205c4148831505c2096442889a280cb19ac3b88161001e0c5c18982590526019437486b714c90196189831704b20afc01187351a0a01943a086b90db60aa41d3945708c5019612c8273136a268a017c66b0ee205849b0800f0036111c21f86290c421ad43138a05004624bc0e2802f062e0c4c12c827303f6019404c809100560a0c078870480cb0afc189816115da366c5dd855b16b500be007866b0ee21ad401186210036189c49781c50c52180c0328aed02e24b7418a802f03ae11ba032c00f00361884313892f038a1dc4b61866b0d6a008c0b08a050c5210fc22380990122065c03282dd0b9a13bc25d83df0a1a00ac143933e80cb2004032817c81870054061969125750d7604183ca853317ccb48843f1e5509d6169829904e90d4604582cf06260bc21a5c0bb044d0d262ad8326867f29b4119433b94de11fa19cce0102650cce3a188a925750cae11d8327864e003c57a8b0917060cac1b08a85012e1872195c00f170618740078b8313ea06c49c0881910e22d6c3b3891b012e2a14b3993b30e9e33d45c0432983760cc4049808b01d200aa193cb4b04a22c2218ecceb13110c36331874483db0c340f6961b03e507a69a081f303d23aaa186c1ed19ba07cc2498fd084b7096c287421984b60862184c25b08c10c0612d88d285e3096c4d542ed84b6133a173c25b1a4d0b6e12d84c485b3096c5bf423784b608da16bc25b12990b3612d8504858f096c5ce42c384b62eaa090c25b02410af612d8ac28553096c23a408784b6021a041c25b01050a8612d8ebc853f096c2c4427d84b63c8a13cc25b067109de12d84128113096c044427384b62ada136c25b1dad03b612d80ec84d7096c399426984b6215212bc25b22b108f612d82c68473096c12b423584b63772119c25b1acd08a612d841a81d3) (ReplayFast.packedGroup 6 0x25ca0d86331cb20bc42be83cb16290efe4f78a7f01f62d6a1aec04b07f2248c026835d06760ee69ec844320de2fdc1fd433b87f2032419d435d87f21d0c12880c9012e506c9ec8009235e07ec5818669166d0cfe128815301760a3c17e811300965a1c22d885906120fe4491804d067e057404b93d900f30fe40648009235e005c03c81fb1b4e5aa4396433f87f203246f0833b801246bc6d389ef01f629fa184c00f087e56da17ed2bf2c62116a147c15301760c4414782fd056a0c0600d800f012e02341d296bd029e18cc732940510b10bf6188801b037e00ec12d8944856b2c543d3949500950a3e0a98251019e0c5400781bf06220a3c64c8a3909ea04b473e8bbd02d2222c04a95b6851f0c5417182e5257e1d8c1474299ac9e4ce2147ceb7147109b600d858500fe05bc0ba81d100564fdc122813e83eb4b4c51c41cd859e1b4c3728920801b1fa494582d314d600340fa418785621b44a7a415b9aee0974031876f02b617d42f98beb17dd056e3b7801b281618ac4bc406384ae018c31589b880c7056c044935704ae063412e80630c461dbc00d818682b7095c4d640ad8b1615fc318408984ae0224056862313710226044825c815b26e412e824b048607343b7862b0b26242c0b08107003a007c05683950e4e4d940ad81ea815b1dbc056872684af169cb0640898ede17142e486470df207e404494e904a209242e589ad07e235dc1dc92a12a260e544cd819f02f1022604493ba82b7150c2a4815a842f26d44d6421183fe13c20f4cc47001e0b0c31940ad8c52027405681e901e200a20f4c6290c56188c04e801b0e42061ea058d76815b18a4131809d8e4201cca8c802880e701cc01440899cae4d4c0458019030d01ceb068089003601cc311862b179613c4136809c80e7218c1f8800f1cb202241d1801b2afe01cc05684c10432085c32940ad801e02241d18c352b021c7c39084f12b7e5b7460485110be632dc0e540898422006c39080890c4618aca0580ad1aee02b439080890c46006c315940b0a921104108871f07ee0fc427883d3079a09b426d85ef022a08ec12b8326815b1c840448623003618aca0588f2811300a4390951903d2006c147808909e2024c04680ac811307a414781bb0a8e1c84adf96dd1c765a04044885910c605cc3a683f0851f07a4b57821104c507a61088e590e42218c61a81e926aa5a0456941e9814230d4aa2960d10c6135c10894e920ea30d4aa280732b02006c28f854d189a17642d6803d03d2385a12bcad320e908662e183cd2b410846014861f0c4a006c38f81c5051e290c2784205931a27b44c841e9807a0a620efc8b12de63cba0e7c0391d31040601b80351d7503be55181150095027617e8b9a80870adc07781cf0202043c021819b2c0e4e742bc919b08ae25ea021c043007e073c96980ef04ae06340de8c1c8087073c02183c301de52ec04e857710ae077c0ba808b04c234120efc13314da05bc71f808a80870f0c0778863013a077c653804283bf006c01f94bb0af204048cd82b70786027407782cf021a000c4dc81cf8202003c15b897905aa05b2077c3c30142040415b82d525fe0344067800f007e21bc0878205148e218c0778751054201a40e781e901f63dd47f28fe3077e3f2204ec101007e0adca5d8579233602740ef8175033e033c1f941df820252ec2bc919b27b2043c04e935f1bb2218c39596070afe15ec01f82b703be08640be893100be207410842198e560344969821197b241bc20c41dfa6be581c1e5833f01a24b4c4dc964f2836384a04ec115021e218c08080ef007e21bca5d857b056e02740e781e90422073c01888630e5652ec2bc919b0b2a13f483781df0f7e1f0c415930304320c0415a804b09364772180d23b245620b493042b58062077c3e193030e22308c4a5834d08da589c9134219a4ca48f4686926284231cac27e82b4813b1cac437821105560f2c04e887309fa3c4a04ec86f072a0e5c04e800f05aa01a204ecda3013a01ec18042118a5641bc5d040efa97615ec19d8485097e084407781ca821f0404087854c82f30a541ae82aa821f040496f8579233615fc2c69425007e0f0c15b817b02f2152c3aa9429043211540cd89b9011a18dc27893790df20f841198b2e82030adc08783c325be16342bf810102f605e40b983dd019e0e940e5830907fe0234007817902f622a457c941b05e20f84071c3cb01c50ffe007959927a20bc41f08b2e87bb043c01f83dd033608621f9c97b2b5a25e21f0c2cf011603a416f829287bb01c4087858d02020c24a1293d91bb23464b2789b88203028401f810f26fe043c068858d019e040401f96452dd5043e1ee814f007e0adca5d88630af615fc0878071013e098428693b900f6593c52a8100821f053c06780d1011a04046cf8a9d021d0f7601f95d10142028cac08de1019e034403e948d0a1a1a1c08042b787d64f6215acf1303e70ad415b81f2878f306419143bd8dbe012a1cece4f1c8908b67ba8f4b045a3f92186c99f01150a7692b92590b3e0a72038c03f00e108be5b5810a8457054cb0940ad8c6e086202cc0591f26218c02c8f931f4202b420f830d078e07ca056c0ad1e823e7c7d085970cc601647c9822b0af207cc117843908863e5c7ce85e50e1e184c448929d073a20747b583bf1d410e767cf8fa10b2e))))) (q (q (q (ReplayFast.packedGroup 6 0x4d8401e809f00f64b4c1308955224e3074395808b0aee080c174827883cf4d84007803d043e027c03d808125a609840f180010526026cb5b829512aa1964b27941b0592449c12c8c1d0aee080c0148365025a09e40f38915177245b48bc917522f6294c14d436599ca13d2164c21f07850a4e3b880111b01087e893857b0aee003c4aa81e301164d849a1809b01220004b5b803d04f6593c0588de32836087c6a38292843f087c48c4195829e065204dc1e30002003c4b0809b04a6449c9a18a230161026e01e800f013601ec4b093e1252e078c00082c9224e096460e85770c96080c0e089f686c71224b6781ec85eb02643ec429b9d2e15bc6d7400d85360032087c443021d08e6324837083171cdc11c412183160482113c577044d0b3600783a2855300e41544021803e0082147c00f051d0a66a0d814d0d120cf211bc237033d09de13b82f484d71f741354297801e194211fc59b195102de00a80b684731d0c166412183360482113c583183d08066e78e6283f70ecc4ac41b7849209720dad5bf0a3506062048e1082c34b3c461414585e2022a09ec743277103860a2813d0e96157428f8181029e06ec0da81612d5a06dc0708943127e14ec49c40e18376071c28f93d905ce02ec007834b09de0f9c11282970d360954070823918fd06de2c1857b0b1e089c10041618a3e157409e8145030206d40a793d9001e1d0c6cf81b70c5a11f4277869b02c106de0dd874b01760b9c0908224836b053c3a582e7037602ec6f48151036a5014b5641b5898e58744324181828a003c0c0853711090606540853318fd051609e851f1d8a051437b876d0e4d05160a2846d02c332242988c7e828b051429a89b6828b26fc29889ba827b04f4641852118fd04f6236846b0a4626c40078c9e815304f40c080a916a60f940a2800f16e211b44c240a983022e5c09e8a8b036a2e4c007898515fa0db429c8253161a02a40b08b41266e08fc3d4416182c206d45c9800f130a119c5bd877504a606dc0da8b9303022e5c09e8a8b001e261457e846716f61dd43ad9471171e0a6469d4161836a2e4c0c08b97027a2a2c007898515fa119c5bd877508da2dc45b186490eb605849668603140a34ec77b8409171d06de98592cc836b06045cb813d15162bf41b6875b0a7206b4306846b1a5e11945b881bf16c62dec047825101762b5c58680950c7e05fc5a08b8f11fe1024a3885db1255051609e81810a722e5c545814507de2e3a0c0cafd027a2a2c1b28181172634bc0da81811b162e4c09e8a8b035a06dc43a855f08ca135c64c927b07c22dea0dbc9fd0f62206c7028b530ede584c0a9825101762b5c9a78141281a2e120dac1811b1604f454581ad1682050c5c2853315fa0d544fe90f101f64e0a0c0c00f130a06d40c0413d836e2e4c007898508da119c5b88b7b0c9204f44a98b96827b06dc5c9800f130a11b45b8813d03f62d4a0dbc13d0cb206dc131413d836e34bc09e42998c064b3209ecb93027a5ada104c149087a05f20fdc1fb06c506de0078b9308d6025c5b8418facd2098a09ec00f130a04f40c0c46d16e104f617d813d16a6288440c8871001e06044c2413d831e2d8c12981b7027a147c1049451053104f6007813d13090826129877507be07a46e241b78eea003ca0d8743097219ba0c7c253161a2bf40078985170a2d04104818110d21f8c3fd95cf07e62dec0da818f172e0d5c9e090eb0a8a2e3a09ec1b515fa1dd45cb8b8505f627f4878818116c621b43d2813d1646417c1b480fd111a1afc8f8413d836e2414b828b33023e04f407a83df01160264048843d0506119c01585db16f50fce298852f0a422e5c5b88b8f276a119c5bd4181a1e22e144fe82fb055a11c45cb8b930eda0604297852116e22e3c31491a0830311c45c98e3116a611b45b886290a920a620b2c86d10d61e943d5813d030205921b2c53317090d8e5c28cbd13f907ee0da8b9706c62bf20dac6290eda003c4c28467259a2dea0a2c1450ed2003c4c281b706ca07ec62581b5094e2e121f7c00f130a0fbc5cb83651896119c5b18b7b0c92102422a83cd24f50fbe3148543263d0f965c98b9716a62a2c1b2853908e226142358c4b1126135c64c927b08ca5aec5bd43e181760f349d78de107dd0b560468093017606fc6e38a6d2dae0b5448387cc82374eec39540bd91da2c5a044c5ab04ba098c319811b08b2022431880bd25910f7603f958c877f3f6c92c90651962484a1dcc01b00050d763b5920b02710d3e08a81bb033d08fe3f187fb047d0cfe00884f686570cac12c433bac0a19ba184c4eb06450bf61f284eb07d10ad635d883881d703ac24242a79d8a56b44d1428f8c961924a8e4045808a119450f40b3854e02ca11ccbc709de123a0fdc75d11961c6200bc067002d01e63338e11047210f4114401795de005c128815301762b5a00bc33f04a2054c05d828f05fa044c15a968708b621641848013002e37840fd4017837e025c9ec809702ba006c8d7801700f205440238254856b003c15a80972b6d0ad619f8113056a004c128815301760a3c17e83b903f70fe40648009235e0cec0fd89ef14fe525402680fb18f23fea15ac34f14fe0ad41b6857d16c90d3e3a1800f012e506c3198b370afa0d3c58a433f84a2054c05d828f05fa06fc007811300960cfc3a1835d077e) (q (ReplayFast.packedGroup 6 0x2bc007940510c60fdc1f8818f06ba0f1c1908ad309e20cdc1e98592831f344c635418382c2064405780e3032e060cafa806f031e038cabf418385f60c8c3b587dd177e135c08a851f1c8e060c0258e311425065e0078e5929d2006c071816105f61c7c37c86f7121616ac26584d7032e060c184847f0ea2330c6bd419782c20644afa80e300de02bcabf818e8323003ca74801b02c202bc18c83210afa064448585ab001e0fc493f8c6a832305842be800f1cb202bc5df81ff1c8e132c1fb8601256d038e0b080e304b202e400780971cb202bc9fd81bb00de0bec001818f0ed60d441078a0d0466135c1e58913070d063e00793150371038e0078161012e396405793fb037601bc5f482570036000c046830104de033c2ed82f10652038a0b0c00f0c66025c007863310c60fdc1f8808f087e01bc0c881e9012a05843bf9683015e06940cb823b04b2033c0688153031e21642ed8a72834b003cb418aaf2cb2180cb28955f124e07fc4bb80a90ab6067e5c18a85170e27d45c08af50ebe069cb634197801e07a455785ab09960fc4b4683488323153c0b0c00f0c66111c007863310c60fdc26b877f00de02bc0f4843f276205840c7c18f132a267404583111d01063e8e9903b23763c4c402416185f61b0419796e6828f2f3c2ad413d81ca5152090c0972b0e0f3432682e681b70c1c06d411782ca283a07ac7bd1a5a580c7ae40e78b3a0582030c83500c1033612c823b001e15f4635960f061a0d22042c08520260334b5780030a3e404c3958085202603340de851f02fa05249af96af018e1dbc9b0940502f230f4a5740cd810a404c297852317020cac0c740c7837a053c001817c810b107c357406588da11ac450896c8047006c0d2400382ea00ec00180852cf6067c067802317f2045c268806519a201543a78e3d18e10216011800300aa05bc0ba803b010a1ae4131801b02420642042c16f00763344001802315b20d040ba801b010a025c12c80b9027e04cc12d891114660fd43a5408580aa098a001c0550076006c0bd8175010a039c063808d012202040b48c93098e000c4dc40c7807602145fc80550046006c07f83f5018e088408c40c782ea05bc01d808517f2006c19881eb19a20c84b96969317fe4d72042c0850646021400d816f007604340638097011a0954b9681e4818f01541318085810a088402a8119010a08840ba816f0622015401d802300360fd407f81c700f602440408237275e26e2042c1750076067c06380cf00460c7c0cb81750076067c032824100aa334400d817b02de02146d481b71855031e011831f032e05d40b7803b033e0194120805519a2006c0bd943f185638f412492bf04b60fd460b40859c7a2f6460b80f5188e03149fb829c80ab008c01d80551aa6008c02a80c7010a23c2063c01b02ea36c4096816901fd02160428055001e255401d8cd10046006c0b782532cf64fdc05383f501fe0f34048897a814f326451c8aee810b043402a800f0076008c00d817b02de05d4623969105da02446484055801e01544ad8175007601540cf8117051e066c120816f19a20214b4c817502de00ec66880550482067c0cd8085022e0a3c42e8322810b003c00d80110c42189c21f8323063e5b24708825307090156007816f02ea008c00d810d00aa029c623808501fe071c1dd83e2810b003c00d803b054e17cc705808525f1029e0538d5124f5029e0078955003600ec0fa80c7040a03fa02ac10d001e05bc0ba895500763344011801b01220cc407f81eb00aa094cb3d93f724f6029c51c80c787ea2bba053c00f188e10fc0018e2a80ab006c02a80110c42189c764405580363544b968338804705d401d802300aa033400784f10dba5a6c40b80a70122031c18b8258819b033401184f0819b033406780cd0036023404b8043004600ec1a780ff07f9049e02183f081eb0de4475899a819b00ec0ba826304ba59ec0cf80c51595029e01d895b013e0494189946480ab008c02a84f1014e311c27740a7803605ec0b7803b012e02bc31994e904b6033c0e59405294e0d3c18b8c6a80ab003c0088c4709e5008e0118121024e32cc02a80a709ee1b74b3d82630022205a053c01b0076008c31b8081098601549608091024204b427585591371015601d80230242006c31b80810122066c12e96b112f5008e0b78175007604cc01180e717f21f6402a8df509ed01560b781cb024a00ec01181750266039c3ec8c47196a13ac00d80bf00aa05a425e8cd104ee5bf49fb80a7252a05ec07a8ad3019a01c42c18345027a4d2a066cc4709d6135c00d82fb15a60edc2078279042e0fe483780a9139227e4066814708ce2cb20a3c37d023e139ca178b43028e2e4210bc0a913c62ba457f81b32871008e01d816f039605d40b481330036008c67684d509ee311c10b86d904f6097213cc98f20de2dd44e44217804639f426a402382de072c092817502d24a5400d817b09820b241cb821709ee0fac01180f9079a0f4c111841d0b62103a10bc2c9007605bc0e58175038e09b40b4813309d609e41748253042d0ba600d80ff02ea00ec063825d08a60a6a164c03b02de33440ba8169003603fc099827917fe0c6214dc0112d3109e612492be843f16e42dd90b683cf403c5ec8377161e46ac02982d3218d026e00781e30002026cb5b821f03ce) (ReplayFast.packedGroup 6 0x33616e801b015e003c19e962d02aa0254319406d83060a540a5800f015e011400b817318d601bc064831324fe03345df81ff2cb201b413397190c7503360078173015e011400b8c6b03060c4c0a5806f001e096411d8045064e063c2c196590df2033430083c0819b02bc5e780cc831f1cdc3a0801b040607546ce85ab0116353c2ad41838306011400b806f001e02bc0b98c6b06320b740a5899300960f2c12c823b142a0dec1934183822a052e04b81bb008a005c12c80b9001e02bc0b98c6b29d24fcc099814b029e39941094173808a005c5ef800f008a570a0b0c25928ae02bc4da805d047623bc02b834b08b205849b282c1039638e41a4416188b210fc31941479922003cadb40f184c603c4372413195b24de2093c76b02625abc18a812700221d52098c26329ce04c4008940e82631d2c324801b2cce189430f8390824f26b4762854928060e02090c12707e9047e04680930c6e048208bd67304b1044622c825881df369433740db88721152052c5d105020daa039c9e315ce2bd457f80db15d5015602482532d6e552c0de80a5002205cc0fe805500fe17e4b4c40558092026c008805501de593ca0d405580920154008877107f2075c14d87430222506c03941118092003c324897b1656107c22182a30d7a0022077c9e315ce2bd457580db15fe01942a48af0814b06f4aa596b7010a1dc4039800f0022026c02a92cd07962caa042c00307bd01ce03981aa809302144fd8b83014a2cc408f804916420bfc95440a5814a2bea06dc69d0dde0d4c70c40a593f602140248b2117060ab443a881b28ba2d4443587ab0a620da439880a50152552c5444049810a27ec5c18afb0092036c05486971b82542c5a88dd5167d036e0248afb010a27ec5c182ad1b8221ac5a887ab2cf637545448d370149012657d808513f62e0c06d80a90092527cb3d8a89055a0db497680a48093036c054804901de098a07bc0030b0903be57d808513f62e0cb3d86ed1511036e598808513f612dc5c140a58a7a548a042c08513f62e0c5ca80a5151203ec0248983035e51f429980f7031203bc08880a9118e21b443587a50f56036c5989503167e050ca06411180920c5c9fc831702b60dfc92340ef972a029454480ef13f503de5ca80a515121dbc4fd839901ee02a437f80ef964203bc1b38afa81ef0bec5ca80a515122e0c299947d13f603ec0248983035e045a052c049014a1dbc00d897902322b2c2a48da904ba515c32a83cf0272242c315872a814b51f41cf8b830092260c60d846d0a422dbc56593b5171902161318049810a2a240528b9502622d4402480c915f61d6c0a3965b015209449ee84e902222c2c590886d10d21e943fa88b70ff651fc59f8dd516621ab406d8c9d28da53b418386d701ee0f5a0a3c0a5172a02145448afb06da012417d9557170502160988b51028e094458580492cb602a427481b315f6584c39b80a5172a025c0468093019e2dbc57280852afa35144348b3f0fc64a7c10389d11c5e2de20a3c13116a2005c02280a5172a006c128839704562c2c57d809701762b9456b82d5123e2cfa052c04902622d440528b2115f62e0c07e81470ede5abc1288113002e019c11580cf15ae012c0228012828f2a241b380ee82632e0c02484e5028e04c454441478092051c1668b951b822bea0a3c147010a14cc5b780971511051e484804882634e2c57d40ad834e044427487d2814b15f400d960d233e09443b78153014a005c000831115f6033cb568045174e0b5c1138ad7171208d451c890b07d616c2052c1132c1901ce145828f04f901160568447001e011409896510b5602940148073015a180c5698147015a003c02281312ca216ac1f880a5005201cc27883d515a65a0c21f80950a1904c600780452d062abc05681310b560fc40c18161087e0254a7d83d5291905860c180ad026216ac1f880a5005201140078073155e180cb46814682630294014800f008a5a0c55796590c5e17cc098816107e2060c14894fa8307111c0564161815a04c41f8800f008a557c31785f310b202940148073155e59643018977088e051e0078097028e067c0544131888a02b2039c0ad088a0fc405295bf005213acb2d813126c201ca098c0ad015e003c21d85dd18d501ce05680a52cb6025c950802909d6003c0228aaf087e0254a7d96111bda3112022c045003602b4311862b014a2f2a022c073014a02b40228257005213c421f958680e7025c0564045814a00a4052807309e202b4311862b003650145d38161030604c41f583d30b26242c0228337022a156c1854045801e01120b0c1610036029403984f1015a188c31580af28d2060c09883eb07a6344c4748593064e0a2419b823b03b5060e4318ad282c302b40b0844515a505860528073280a02bc09883eb11d20c9c11d8ce3001e31aa098c0ad088a0fc2071c4eb0dc902b60528029014a003c3198073015a038c3b58da90dc1038e0078e5909e208640b640a5801e01bc0b080e3030606fc0c794e91cb2006c12b821901760a5c128958107ee0fc496a957f03221c7c05288590afa1534112801b27c6337c2788233005a1b24163813101ea0ef460283551541029600780a5042106460b0818304ae50146d4885903b209ba0c7c183087e058412b933110b1060e0c1844702c2060c311862b0036))) (q (ReplayFast.packedGroup 6 0xbec0e68035055e00c43c187c511021efc2ce80b91e1a1b442f88f030976120c7728867001a12bc7658dc31df902e60188eff030e3c32059c02f2c9d027604881c102d1022626b800f2c424ef41f08aee809f46240648efb28be425a026c00f013a5432023cdad09e100de39583fa8063011c018804d23e602248de8037002245dc81e804f29e647540f48804809f012c97291f4809b0134018804704ba01c45fa404d806e0132018c037005e47cc018804da37a10bc06f4031806e40f401791f30b4619647848031008e0134027884103ce01fc03881dd031e47543e184430bca4c0c8f680c30c25013e023802f23e60134027807123a9013e01b903d005e47cc32c8f090bca326a026c071069900de9a1803726c247ca01bd1bd085e011c4aa91f500964b84414879f095e0eac0238e0f1e1200dc02780b322ee013409a80d701aa04141d7815d0352032c050818307364d84a6c404f8566013c8bb40b3806e0eac78484af009d00de97088290f92169401b8dfb207901de0178088809f00448f991bd01660c3c89b404d826a048a023c05b2686016c023804510ed011e81e91f301a2033c027804b027e011c420804d113e000c6ce40478b46016c784803f0192006c3be8047042a00aa027d03d0b4601dc42081e71e1203243bd95ef009e428cb5391ca80ef168c02d8f090192389c3be8137009e479c8e583eb15dd016e78480b9002201dc0078633013a016c8f640b9a37a47cc21780b901bf40f40f38e02817301dc8de842f13e2019c06f917723da04d435f804a80ef3c2403b91bd2146107c064945f0b4a47d203bc0b923aa05d40e391bd02a247cc05790ed0bda01dc41b93612079071e225844d2a5e472a0bac04502a247ca05cc0b9087e05d48f940b9803602e20a8c60302a2112470881d11416071a0e8d1bd07ee0fc44e186bf257e477c025823b09320c9a0a8c01b02ea02e61f8805d257e08ec05c808f012a10f401580d1072605441a44175838e05d421e91ec838f46f478480c92396013c6324175aa5e180c28f809708921024395864481bf00cc21889f100ce45dc09a804b008247d489b86790e91016e28f802f0c6603840178011008a36a4b6e824c809b013402d91f2809b40f478480310076168c02682431afe0c940f381dd02ea1efc89b8b1b0fd2037c42491de81871c3c8fa404da07a3c2401890a3009a40f42d1917703ce07740ba87bf226e4a2c3f482d303e209d411d83251afd016e01780af10a6022403f8ddb03ca1ce4061805b07e226b20bad03d0b4601fc01d81d11e12011c01881dd0f7e4a2c0ba80c90ef505d603f803b03a216140ba816f038e07ac8e590a31ac608ec6ae825883cf40f414a81e7019a45dc0f4c2b123e9079e81e804b057647d20f2c03b04d9077e12186670349076e3b881b883b330a423389a083ab00bc3aa41cb805e09ea0e2c02f259906e6007802f19f505c600d948d27722582088c003179d002e005802f822205c4017812082230cfc0a5402f805e05c4088800f12f500be088802e824b015c08a4111822219240a5800f002219b40dc85cb1b7249fca1b83c90c4e04946dc85cb002219b493f83c90b5a189c50582ab039506e6336814b002202c4021843703710446336801102960fac05881c502e217ac4af811124fe5a9c2f986350b5a075414a82ab1ada403c02b8dc705d6300411441d582e2052c00883eb0162072e0e285f30c6a16b493f800f29e6583c14241c58296006c00886250c521db430f82b7038a1924058805d1a26041a0e2c14b0c520adc00880b102961894a438d13038906e6b58818d073204420b8c66d0cd61114313801107e205c42e5805d24fe215c47a82f3087e5ac20b8c445002202c2044c0890d523b140b8843726dd022635481ab011106de3bf8dde81bb34b40f981b480a706d406e8f8500a506d620a804a835f51a424196d881ff13d4014405781fe06bc12c80b900ad06be07f80cf035d03fe00d800302f605d40b7803b12aa06dc0e3807b01fe07445fc81b504c60974b57957b1786092439b86c31cfe079a0dad6b704b2092405882b707d606d427b41b7835e096402bc23b11de05d40b7803b027e071c099802b04aa227c26180910102307402b804319c906be0de800302de55ec09984c309e106ae31480450022056c65f40df81be1cf20d2c07f1bb609642fe83970271068e16e8395072e09c2077c77501dd067e0228d7681fb03f41da4053890e03740294197a58a065a029c05305723dfa0cbd4a109a615920c8c24704e5063e01f809e817b02f44f840138026012a0c1c0812d4905ce0ef8058820304047a24161ac1a585a0a2c3110289055604c80c50caa080410492ba82970044014406f81f6012a02ac9ad051a3b1200ec31700a90046008801d188d01b61ca81328023051c21f806f00da19b408881471c2219ac0a580110c5202a44f78b65165212dc5ad414bab5a0c4430c8315140a0f6427a825f019b000c08a406f803a38aa036c01d135a4dbc21f8146803b01b40078173003a068ca86401d801e02bc022801702e631ac036814b27aa005400e96d480db011400b8173001e02bc635806d06420b9412c81f900de54bc17182dd003621641c1816080df003c0578045002e05cc635806d06420964064806f0296060c14a81f7019a5644aec84f70c75) (q (ReplayFast.packedGroup 6 0x2ec5ef8184802f1c1c3bf8016804f054c01a4017806a005c03f802704a221842fc885902a5009e383800f0092001c01c846b004e01da01cc00f009200d417d8465000e198c30680951c6d009e0078049002e081caca8707073a119403f8759004e29f45a4817f019e15b42048b4e804f00d417d8a211c62204cae28088802f001c00b8707001e012401a80110192019c2358153004e00e41fc906f0aa210f42218e1100a346bc004945f03ad00e601a806705f602244f18a75058a2b9c188831715d202b40544027806a044c1288707001e01246e380270072014469b835915d50146007804908d600340518050807300e453a4027804e278a051c03505f6555c09b88e502862cf200bc01704b101de007803505f605b4449822f09d60f8200bc00f00921194aca87590e0e00d417d839d0146135c04480950c1a0fd41fb80771bc20e2c00b87e108b220641ba95a91111028e007804908d611943ac8707006a0bec0858e3114fa2d24a3789b503022d3a04ac707073a56540078049006a0bec26b8089071e13641f08b4880ef13641e68b4880eb0fc40034065806a0944558946b0349001e00780070091016601a80110062198c9eb4037864600d200bc71d1495001e01a801705f6003c0038a4118b606c43b395cd103221c4232874b001e025c55f80371fe24dccad840378e96003c47e803713fe025c01a801718b6290402c8c8d1b7a322a02ccabf006a0bec2a181c91916045426e8bac806f003c52082ad2b61001e00d8035002e0bec2358007012e024c04680e12bbe135c64380651575001e3b28007006e016401a8017144e2ad4aca82fb0abe059407d8c5c80b300d400b95f8800f11ac01a801705f6001c01a82fb00b229d408e8bad1789016601a808f012a02ec17d807500b2102447f8743006e38c403b8cc902821474068815e80ef277c2728ac0806f00d4008851f006d01d601a82fb1442206443886fd006a0bec51088190f5e0d840848a3f2b26548c64a406582061ae41ed8c6680b7023405b810280b302ecade404f80ca2bc2023c88906c22d2201ac03513de003c024805b006a29fc01484d7009e011c5ad404f95de016c53f836d2c3e58345b2404d89de00a2023c7650a6602ba01ac03500b6011c05d8029116a0fc41e6965b09e1011e007891b006a0944022800f0092016c44496210052135c23287650a664dcc43587ab2a4601d44e74045801e1de201ac035011e025402d800f009200a426b80452c42033c06880471112246cb8e80fb05420162023c259047623bc0078303008e33fc62a82b4808f003c02480a908ca4a3c4f9404580b602ec01488b507e20f3401a80d10542096411d845927660c9c21e816b0ab500d6068800f02da00d40279686806b003c0a38121008a016c61a8029008601240c980a3235e00b401d8047009a01dc235803480ef016c03b8a812cb602aa057d3912a4502ae57889f1001e0124054816108be2dca03bc00f08d60122026c147008a46bc007816d01760124014825917be31ac11d845910a216440ac8133188201343e386c9035e0c9c15580f4809b01140648ccf006a198c2179186808f016c051803b0326051c090800f02da0f341e795810052010c96a820304a2013402382eb00ed011e014804705de01deb6e84f0808f011c014404d828e011402d800f00920e745729271009a003202dc1bb00ee025c02d8147012602340f0812080ef003c05d826480d749dc5e1405b801e01240148097028e010c0b6804507e20f4402b88db0082016c8d7846b006a589405e967b0da9016e046832903c5013e39d839917bd001e0708006809b032402d804b00d640fa020c093074a4db201cca8d14ee18fc53d4035808a032402786631df24254a2f9186804f279431f89ea801b003475c9343001a3ae403380351e163bf421780391dca003475c8eef004e4ba402581991e19009e77780351e163bf4217803100723b9414a80271e1a19e44a884a90d7e3c1a01cc00d1d7201040068eb903c6009e0068eb9006a3c2c14a8f0d00023bbc01886d1004e00c4331804b1dfa34c421789a50ad2240201ac00d26c23ae2013cc81001b013401c8031004e003401a8f0b0cc600fc969807101ee107c2218f0100963c1c2f283731e1901360188027001a00d478586630092009c006803504f63bbc01c803f00fe376c03880ef2d3209641218459107207ea01cc027001a00c401a8f0b0cc6035201ac0af00ed003677e8035001a3c2a01acefd007200c40e980ab266a3b2c41487c9006a02e477788e11e1900d677e8039006202ac765842f0cc6009c29485df1039009e01881d31da6009c77e8039001a3c2c1fc86630bce10bc294400d80223bbc0068e0305623c32006c0111dde10b42108f071e0200340268a02804f009c4318f0a804f00c476985e70cc6074c41e80271e1a00d471440279da6179c30180310b3a070c20f8431084a3c1c780802700863c0c7868f05074219dc24686cf06363bbc06181ef1d95030e78680310b3a030c16882dd1dca0a940cb8e6a81873c3401880111e16074c1fc8ed30bce030c77e86630196107c218842500863c1c7808f0501020dd40258bd701ab003c02440cb8bce198c2ce861727b60834b4f8efe818700e4217823e8173077c41e4035852a0aec152804b027a3b92006c1d30096) (ReplayFast.packedGroup 6 0x1fc08c405381c60044029876b062e040a029c0150e5631ec5f9810f01e200549bc96751cde075405b805300ae0454ac5405781be562a029c05303aa03c405b801526f259d4737876b03c62a542d9805701be045202bc6c90f7a0fb4696405381e2005407e8c6d057a075405b93792cea39bc63d8bf300a6045402b83f081e303c407f8c6d057a044c58a81e3058d03fe03280f10ea903f63b5811681e7198c8f740e3802a4fe206fc0151969035e00a92ee80c700540d04055805e19ba026c1a702c9009644c80588047008416c4019805e1e6a00ac055002a00440718140802b005400c80fc802b0054017801927be16b4aaf96590c5e17cc011805b08b23c82011c0152cc613bc0a5401f837a581c0114015803200bc557811f002a13c4b3d8bcf01ad005600a80110dca050200ac01508fe13bc00f801101fd007e08f8019002a00bcb3d80b70a9e0d8a00cc01909e2052a00cc1090c56188c00883a8802b0424017801100b6019400a93b300c50056008804d0032042421f93b1004a00bc02d93b32cb200bc02d801107e259f467283e9261a005400f80f3017900960178aaf109a16acb2894fa8033037c00c93530212150c0178aaf01be00949ae848300220b2c07e40df829604242a18545005e2abc08293552cb2110421d801109e213bcadf92a10a3a11440c481571cd20fc479080651a2e0e6206bc011059d0096084843b27a2150c017965900220064012801f01ae037c2d6874101fa246463a41058e0605649aa81230a3103f60a5805501fa00bc319810507d604941e68aaf00b64ecc22c847f0876156c05b4125829603f4017812502090156017805500b503f601795c3027a00bc09f965910c6052c0a080b912361de407e949705fa0fc20a0c02f033d04fe0178c26827b00bc08481ab2b8503c6017801101e1048e084843b2989042601795b7005e18cc01780110212019208fc02f00c9045e0dc8064820f14c401b40e1823e048c0708107068e059c53a40b5805e008405883f707e24ff44e185cb2d4e215c02b809b04d20c140b980e08043008408b80288043045c01784b107ea0fdcb4d864900420c8c190802f04f61924b43803f005601d413f82f9016a384209ad6e701f658d208bc02f09625a6c08b84f0826309141344101839e0aa4080409da43243e482384771f75001e003809c824f001c0ec4123800e138a090c00702e1047e003835e823b001c0c14119800e063a02ac00700a903c600380f08227001c0934023800e008a085c00707b901c600380708213001c0ad4107800e0c72082c0071875040e0038cfa8037006c08340f7800e1ce207ac00712a903ce0038c1281df001cac640ed800e2caa075c00701e503a60038df281c3001c4c740df8036337a06bc01b1c2d02fe00d80be81ab001c08c40d3800e2bb2068c0070669033e00388448197001c13040c9800e38aa061c00712f502f600389608177001c4ba40b9800e271a05bc00718a102be0038968815b001c4c540ab800e25e2051c01b09b5028600d9490813f001cb524097800e55c204ac0072da1024e0038aca811f001c9f0408d800e203a044c01b0db101e600389c480ef001c94b40758036241a039c01b0c6d01be003809e80d3001c0504065800e098a02dc00704b900ae00d802a80b3001c4b64051800e25fa027c00712dd011e0038970808b001c4b24041800e25ca01cc007134d00de003897c806b001c4e64027800e255a00bc007130d003e4c08007800e009c20f800f02da005c01b8027083e006c02380450e9e00e200bc037004e107c00b81bb019e00d4033808d0006024c00d8011008616c403a8041008e0f44128967b062a24c40ce829f02be0ccc34681fe8083009c20f8808806f00dc128801b006a0e5c02084f1009d01060228040809f009c20f8017019e00d40338003006e0944008800f24f63894027865315ce2b5c51c404f806a009c20f801703760e5c06780670006006c008970501160fd403280e9147209541e88418806f006c013841f002e00d4007800300ce00dc19093150116011c1d2805b090601a427881ec804f001c00b80971012006c0228b6b0176089c01a80170376019c00180270022003c02382512cf60c543b9803915ae0a7c02196d707962a546018c2100b22e7c1ab8c22808f005c0dd808d012602ec12c8bdf08b2515c01081e104aa26d4074838c807300d400b81bb00ce02ec00882512cf60c5456b829f026228e4b6b8072804f00d40088e8f0072094401380bb15ae019c00d804509e228e40274045823e005a013c0270071010600b808d012606ec00781030c6e016c00f816307aa03b40a780eb18ad00e64048035002e000c1908bdf00360084020401780721abc007803902da02ec0a38017009200d40088067009e0114128811315ae0e5c837846b16e627c454080d3162e15f45d380350afa0c4418b82d710b25a1cb5688a904690116007804908d600e40a3800f02da00d417d8b471c62135c1f08b6a8073005c01a8039037e09440138397008a011c57f80bb15ae00d4033808f083e004406483f920de110c03c8050808f00e4013877f008b00d40089429181e1caa01cc00f009200e4b1080451112011c161806f1235011e2328046807300e412c8459087a096422c8de101a22f3c003823b017659cc0b583488073)))) (q (q (ReplayFast.packedGroup 6 0x59ec5e18737003a511c10d8269025613c2006c02d0126004400683df037a0004005804300da0c5c017804f003a00fc1e5841f0a8a05547048057004901b601684f1000100b6049800d07be0534005800109d601b4027831f079600b4143801d05ea00fa036c093001a0f7c0de801d007e0264048807314da04c435287d8807f00740448001011a032c01f854a80af34b40da823103e6380c53c400d803a02f40698001001a024c01fc395072e01e201ac47100b100360058001008600740448069002a0084b398459087a102c00684f10ee60c5c2d888f8801b02940188005084603ca000c001029a01f407783f7001500060148035007e01ec000818d0336034403380ef00d2107c04d80891b8e0054496842320de003201ac067000200d43518cbb067900d604d802d009e553c1888001017a034c00e8395026604bc01a8dc706861d043a1824f24fe541201ac00101a602f404d802d009e0c441ca8133025e0e5c00e808b01120054085823d1bb6064410e82db0992116c46789350a9e108c87886c500690036504800c805b0a541e5831f05be01b2000c00103c6013c0168003010a06f404d831f007e09a4043812d24f6197a01fc24500390006016801d048a02141348001005a01fc0018ddb007e026421e844300e64aec1d380e8807f00b400e821d010a09a4001808b011a0c44065812f00ae376c1cb8001002a08f42d880a2805b000c04281bd002a0c941c496d728361c043a1801d00ce020c18886a5014e00b412781eb031602aa016ca39052a08ec0ae80c50fb24cac0168099007e02b48d78eb5013a1a141b78d031015029e0418311003a371c04d80a6815709a412784cd14e1029e352941b0e861d0414c80a7049e49fc35540a7818a1f6404c80c28107506c39b81bd0e865b5c041801d018a008204dc77300520c5c04d81bd014e2b64a0d40a7803a03340f1804f0143376c1228178813700a418b80cd03c6034c18b804f0ee609aa049c2ab059e013a044c6f90ede005439240799b8e1c0c0ac8ddb048a04e41709461026501deb39801c809f0014238804e80eb004c00484ab20dd012600a80190ede2fa406b8c7b010208a2021c0750086032421c804880eb010c1f580210872110c01f80db1b6a0ee4a2b84570e7603bc12c818d26be2f0ca9f80cc806b0014238803480cb11c4002405f800a11c4022404988b20072002c005009101760028d8a80b700145724055800a1de2019c005017100be00280b6805700140574023800a02aa010c0050125007e0028078803b001402d4019800a0192006c0110846153c92c83bf23ca3f6c92b871100020ae4592400b800a0352003c20b028900160028771001606e2002c089001a077c003800507ee019c01780a6801b0224005832300320b44017800500ce46bc00380b303960fdc0ea813b0cb20d6c0188c990019002e002800707ee002a00cc089000a001c1fb832100171dd40e280c8800f001c059800b00461d2a005c055000f02cc00e80890016077c03384d7000a0bec0ea802f00420fc4012927f12be01744e1930905c603a4088800701d60264009877f026a5c72005c01f0042107c01780050112019c8d781cb03aa19640058253034a009400483f903ae00cc1d88d4928be20a4018884117161f241b493c320e5002e002801f07e2008404480670396026c015832301da0c24005829b0032069409480e91cf2525c06e402b800a007c0448067062613c414a83f1004219645ff84bb01d20afc0bb401f8166007601180c8800b022401f80770162001400e80430872024404d80a10056096403a80c103ee017c1f580c8803b007c00e80558042030a00fc01d004201dc04480b1000600fc2218439012202cc1fa93b900560f5424081ed01d1007603b8089016200fc9ec843901420322002c775038a030c0e5808904a606943ba8055038a02cc03b80710006001401f81d5005e110ca90935f2c0e007c00e80b503460cb4b82802520de0f2c5ec40b5805e017c01290f1019203e451c401d8cb20072058c003029202c40de808d088605f2058c1db00060c84191827f0115028605f96b080ef00fc03480770166110c6f08089000a02f409080d304720754211802f20de009204dc1db0641022614980df0112038412c809b005202c401f8071021e010c22c8091017601d405a82430492028205ac1cb05ed02863258029049e03c40fb81f907d60edc05089c111cd02c607082590162090c06f809b075a02d4b1780f0816b008405d80b4811300a427b80e301c2096406f809b005203f41f8803f0086024447382cf00e6022407b40e381c222e404d802903aa00bc479802101fa0fc401f810f181a239c0e5812714360aaa070d6b701bf040c06f80e30052075407380ff00420382081c0bd0216349405840e189ae038207fc09b01c600bc18240fd87d649fc05840e781be096407380b10486038c04d80f1805e0c1457740e781a602f4034803f0472032206fc0e300d2107c06980bd03aa00bc3ba8253067602c401f810b00e2037c11c80c900520fac0db40e380d2107c06980bd00522f3c04d81d5005e1964071877504a60cec058803f021601c406f823901920fac012877f045a243410f80e71d86414480483c520b1038e05d80212c5d02ee05d846725e100360068587213d037e221806880af) (q (ReplayFast.packedGroup 4 0x13c0018101000208ec01f841f235e0ec4248881f1ca600c2003c2950006010c00e8025020208ec00a8011235e001c00481d707f2012420f83b11c06207c9458e772cad001e00e80250002000c1228247000d012600e8001007a030a006c397001900fe00e804908b2030c00a80490a92010c224403d8022570201dc60d06d22b6a016d67301d1009601284590041009607a811d004a006c00c81bd02aa008200dc019002203244da845900021642003c093072e0e54003401180220074125824925760082008c01b005a4d0c00c801d0496092400a8081087a03d401e9127023a00442bc81bd03c20652016c0150059001e0bc8007009d00b600d843d087200b46be8075005d00b600180188037006c012c081007a01ba00dc015010201a406580710b62009400c839727aa007411182290496006c45480c6804b0204037803b0125004608e95370031003600181e30125000e00180cd009e03d400680e5201d00366598003979e000cabd810d003a05bc00181bd00761f640998029008618e427b4001800200345e7803b037a000cabd806b02f613c400e80e51cce34fc3ec807f00e629b2006c00d224e00f40f185771baa004405e8097013e023c101834300f61d0c127801c802300340f1808b0506019c6ea91270af615e401e800107be) (ReplayFast.packedGroup 3 0x26032802680070574004801f00220fdc00c800300d2004400a810b0886006c0098a3920de12844fa401f8012004444e401b94720fe409b8012800f001c51c401180320036000800d09e2014c00384d7019e00bc00e803d00665424298886b1136001438d846508e200e2006c007001a01dc015400d801a0074b398054801b06b4275800709ae0074008800d005a03ec29988c7000a11c404a804c801b003400e401180224b0c06c804e801b59cc00f400980360072003c007001a013c00e8025000606f40508007003a000401280030012013c01f801500b61244a784009803a005401283f90022075c0218009000e))) (q (ReplayFast.packedGroup 2 0x2e004800b004601940d9800500b218341b6801d004259cc9d98051001e137c3a340078046035c00c800d000e002402f831700ba0c4417d800508e200bcab08046801b002c00c80050052003401a40078032000400a8009000a00442a480630236014c37a80a909d2310c00380348023018408a89950095) (q (ReplayFast.packedGroup 1 0x1c0018009036600640028065008a0164306800b009e59ec05484e91a8a0004020400b800a00ec01b4007800e001423880168007001c005800315fd) (ReplayFast.packedGroup 0 0x142388007020e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39432 : (runProg 6 (evenMask 217) (s39432,get4 s39432 0) p39432).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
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
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6437 := (m.poolC false [24, 51] [30] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [53, 57] [30] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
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
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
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
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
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
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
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
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h36 h40 h48 h68 h70 h76 h84 h86 h88 h94 h104 h106 h112 h116 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s39432 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3594,Z7192,(R u1 Z3 1)⟩,⟨(R Z966 u84 84),(R (R Z4938 u76 76) u86 86),Z7743,(R Z966 u84 84)⟩,⟨Z1892,Z5521,Z1892,Z1892⟩,⟨Z2750,(R Z6496 u94 94),Z2750,Z2750⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3774,Z7305,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1265,(R (R Z5064 u20 20) u84 84),Z1265,Z1265⟩,⟨(R Z2131 u106 106),(R Z5755 u36 36),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2932 49),(R Z6692 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z480,(R (R Z4234 u20 20) u84 84),(R Z7452 u122 122),Z480⟩,⟨Z1398,(R (R Z5208 u20 20) u84 84),Z1398,Z1398⟩,⟨(R Z2319 u47 47),(R Z6014 u68 68),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3165 127),(R (R Z6831 u68 68) u94 94),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4779 u20 20) u84 84),Z7646,(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5293 u20 20) u84 84) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2530 113),Z6248,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3325,Z7098,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3633,(R Z7227 u94 94),(R u65 Z26 65)⟩,⟨(R Z1070 u86 86),(R Z4989 u76 76),(R Z7766 u116 116),(R Z1070 u86 86)⟩,⟨(R u40 Z1925 40),Z5556,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2782,Z6536,Z2782,Z2782⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),Z3829,(R Z7349 u94 94),(R (R u70 Z297 70) u86 86)⟩,⟨Z1295,(R Z5108 u106 106),Z1295,Z1295⟩,⟨Z2149,(R Z5786 u36 36),Z2149,Z2149⟩,⟨Z2987,(R Z6736 u68 68),Z2987,Z2987⟩⟩,⟨⟨(R u15 Z519 15),Z4419,(R (R Z7487 u116 116) u122 122),(R u15 Z519 15)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5232 u20 20) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u48 Z2349 48),(R Z6126 u94 94),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3217,(R (R Z6860 u68 68) u116 116),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z754 79),Z4825,Z7678,(R u79 Z754 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5333 u86 86) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2547 49),Z6288,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3432,Z7116,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3691,(R (R Z7247 u94 94) u122 122),(R u65 Z69 65)⟩,⟨(R Z1154 u24 24),(R (R Z5018 u36 36) u76 76),(R (R Z7816 u116 116) u122 122),(R Z1154 u24 24)⟩,⟨Z1967,Z5650,Z1967,Z1967⟩,⟨(R u63 Z2826 63),Z6580,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3868,Z7388,(R u79 Z343 79)⟩,⟨Z1322,(R (R Z5150 u36 36) u106 106),Z1322,Z1322⟩,⟨Z2223,Z5837,Z2223,Z2223⟩,⟨(R u127 Z3061 127),(R Z6759 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z618,(R Z4578 u36 36),Z7591,Z618⟩,⟨(R Z1496 u94 94),(R (R Z5256 u20 20) u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2373,(R Z6166 u122 122),Z2373,Z2373⟩,⟨(R u127 Z3253 127),Z7041,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4876 u106 106),(R (R Z7696 u94 94) u122 122),(R (R Z810 u76 76) u112 112)⟩,⟨(R Z1762 u106 106),(R (R Z5373 u36 36) u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2610 49),(R Z6406 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3489,Z7135,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z146,Z3739,Z7281,Z146⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5039 u76 76) u106 106),(R Z7849 u116 116),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u40 Z2033 40),(R Z5715 u36 36),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2870,Z6656,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4122 u20 20) u84 84),Z7432,(R u65 Z434 65)⟩,⟨Z1371,Z5186,Z1371,Z1371⟩,⟨Z2252,(R Z5964 u68 68),Z2252,Z2252⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6791 u68 68),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z683,(R Z4745 u76 76),(R Z7627 u116 116),Z683⟩,⟨Z1514,(R (R (R Z5274 u20 20) u36 36) u84 84),Z1514,Z1514⟩,⟨(R u49 Z2509 49),Z6204,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7064,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z910,(R Z4920 u76 76),(R Z7721 u94 94),Z910⟩,⟨Z1812,(R Z5407 u86 86),Z1812,Z1812⟩,⟨(R u49 Z2701 49),Z6456,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3531,(R Z7166 u122 122),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3602,Z7198,(R u1 Z7 1)⟩,⟨Z1025,(R (R (R Z4945 u76 76) u86 86) u106 106),Z7754,Z1025⟩,⟨Z1899,(R Z5532 u36 36),Z1899,Z1899⟩,⟨Z2763,(R Z6510 u94 94),Z2763,Z2763⟩⟩,⟨⟨(R u65 Z238 65),Z3797,Z7330,(R u65 Z238 65)⟩,⟨Z1274,(R (R Z5070 u20 20) u84 84),Z1274,Z1274⟩,⟨Z2137,(R Z5760 u36 36),Z2137,Z2137⟩,⟨(R u113 Z2956 113),(R Z6700 u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z484,(R Z4258 u86 86),(R Z7465 u116 116),Z484⟩,⟨Z1406,(R (R (R Z5215 u20 20) u84 84) u106 106),Z1406,Z1406⟩,⟨Z2329,(R (R Z6025 u68 68) u122 122),Z2329,Z2329⟩,⟨Z3182,(R (R (R Z6836 u68 68) u94 94) u116 116),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z742 79),(R Z4788 u86 86),Z7650,(R u79 Z742 79)⟩,⟨Z1606,(R (R Z5300 u20 20) u84 84),Z1606,Z1606⟩,⟨(R u113 Z2534 113),Z6256,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3351,Z7103,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,Z7233,(R u65 Z31 65)⟩,⟨Z1075,(R Z5003 u76 76),Z7787,Z1075⟩,⟨Z1930,Z5565,Z1930,Z1930⟩,⟨Z2793,Z6548,Z2793,Z2793⟩⟩,⟨⟨(R u15 Z308 15),Z3843,Z7354,(R u15 Z308 15)⟩,⟨Z1299,Z5127,Z1299,Z1299⟩,⟨Z2153,(R Z5797 u106 106),Z2153,Z2153⟩,⟨Z2991,(R Z6742 u68 68),Z2991,Z2991⟩⟩,⟨⟨(R u79 Z555 79),Z4478,(R Z7577 u122 122),(R u79 Z555 79)⟩,⟨Z1453,(R (R (R Z5237 u20 20) u36 36) u84 84),Z1453,Z1453⟩,⟨Z2356,Z6134,Z2356,Z2356⟩,⟨(R Z3227 u94 94),(R Z6870 u68 68),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z760 15),Z4857,Z7683,(R u15 Z760 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5351 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2551 49),Z6304,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3451,(R Z7120 u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3701,Z7253,(R u1 Z89 1)⟩,⟨(R u88 Z1161 88),(R (R Z5022 u76 76) u106 106),(R Z7836 u122 122),(R u88 Z1161 88)⟩,⟨(R Z1971 u104 104),(R Z5656 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 Z2840 127),Z6594,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z353,Z3878,(R (R Z7396 u116 116) u122 122),Z353⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5156 u36 36),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2231,(R Z5845 u106 106),Z2231,Z2231⟩,⟨Z3071,(R Z6767 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z645 79),Z4617,Z7595,(R u79 Z645 79)⟩,⟨Z1502,(R (R Z5260 u20 20) u84 84),Z1502,Z1502⟩,⟨Z2394,Z6174,Z2394,Z2394⟩,⟨(R u127 Z3257 127),Z7048,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4884 u106 106),(R Z7701 u94 94),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1788 u36 36),(R (R Z5381 u36 36) u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2635 113),Z6416,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3496,Z7148,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3758,Z7285,(R (R Z165 u20 20) u36 36)⟩,⟨Z1239,(R Z5044 u76 76),Z1239,Z1239⟩,⟨(R u40 Z2040 40),Z5723,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z2881 u24 24),(R Z6664 u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z446 65),Z4170,(R Z7439 u94 94),(R u65 Z446 65)⟩,⟨Z1381,(R (R (R Z5195 u20 20) u84 84) u86 86),Z1381,Z1381⟩,⟨(R u48 Z2261 48),(R Z5978 u68 68),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z6812 u68 68),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R Z695 u6 6),Z4760,(R (R Z7631 u116 116) u122 122),(R Z695 u6 6)⟩,⟨Z1518,(R (R (R Z5278 u20 20) u84 84) u106 106),Z1518,Z1518⟩,⟨(R u49 Z2515 49),Z6220,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7069,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R Z915 u86 86),(R (R (R Z4924 u20 20) u76 76) u84 84),(R Z7725 u94 94),(R Z915 u86 86)⟩,⟨Z1817,(R Z5424 u106 106),Z1817,Z1817⟩,⟨(R u49 Z2713 49),Z6470,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3553,(R Z7170 u116 116),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3614,(R Z7216 u94 94),(R u1 Z14 1)⟩,⟨Z1032,(R Z4966 u76 76),(R Z7758 u122 122),Z1032⟩,⟨Z1906,Z5541,Z1906,Z1906⟩,⟨Z2773,(R (R Z6522 u94 94) u116 116),Z2773,Z2773⟩⟩,⟨⟨(R u70 Z282 70),Z3811,Z7338,(R u70 Z282 70)⟩,⟨Z1286,(R Z5076 u86 86),Z1286,Z1286⟩,⟨Z2141,(R Z5766 u36 36),Z2141,Z2141⟩,⟨Z2968,(R (R Z6708 u116 116) u122 122),Z2968,Z2968⟩⟩,⟨⟨(R Z506 u76 76),(R Z4282 u86 86),Z7479,(R Z506 u76 76)⟩,⟨Z1421,(R (R Z5223 u20 20) u84 84),Z1421,Z1421⟩,⟨Z2339,Z6106,Z2339,Z2339⟩,⟨Z3195,(R Z6840 u68 68),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z746 79),(R Z4796 u86 86),(R Z7657 u116 116),(R u79 Z746 79)⟩,⟨(R Z1630 u24 24),(R (R Z5306 u20 20) u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2539 113),Z6270,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3366,(R Z7107 u94 94),Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3647,(R Z7237 u122 122),(R u1 Z38 1)⟩,⟨Z1094,(R Z5009 u76 76),(R Z7796 u122 122),Z1094⟩,⟨(R u40 Z1938 40),Z5580,(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R Z2802 u86 86),(R Z6560 u116 116),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u15 Z320 15),Z3849,(R Z7359 u116 116),(R u15 Z320 15)⟩,⟨Z1303,Z5136,Z1303,Z1303⟩,⟨Z2162,Z5815,Z2162,Z2162⟩,⟨(R u63 Z3036 63),(R (R Z6747 u68 68) u122 122),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z567,Z4510,(R Z7582 u94 94),Z567⟩,⟨Z1470,(R (R Z5244 u20 20) u84 84),Z1470,Z1470⟩,⟨(R u48 Z2360 48),Z6148,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u63 Z3237 63),(R (R Z6877 u68 68) u122 122),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4863 u36 36),(R Z7687 u122 122),(R u15 Z764 15)⟩,⟨(R Z1735 u36 36),(R Z5355 u86 86),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2593 u116 116) u122 122),Z6316,(R (R Z2593 u116 116) u122 122),(R (R Z2593 u116 116) u122 122)⟩,⟨Z3458,(R (R Z7125 u94 94) u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3708,Z7261,(R u1 Z100 1)⟩,⟨(R u88 Z1216 88),(R Z5027 u76 76),(R (R Z7841 u116 116) u122 122),(R u88 Z1216 88)⟩,⟨Z2016,(R Z5664 u36 36),Z2016,Z2016⟩,⟨(R u127 Z2849 127),Z6610,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z3882,(R Z7420 u116 116),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1341,Z5162,Z1341,Z1341⟩,⟨Z2238,(R Z5852 u106 106),Z2238,Z2238⟩,⟨Z3086,(R Z6781 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z656 79),Z4721,Z7610,(R u79 Z656 79)⟩,⟨Z1506,(R (R Z5265 u20 20) u84 84),Z1506,Z1506⟩,⟨(R Z2398 u112 112),Z6186,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u127 Z3261 127),(R Z7052 u122 122),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4901,(R Z7707 u94 94),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1798,(R Z5389 u86 86),Z1798,Z1798⟩,⟨Z2658,(R Z6437 u116 116),Z2658,Z2658⟩,⟨Z3505,Z7158,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3762,(R Z7289 u122 122),(R u1 Z206 1)⟩,⟨Z1254,(R Z5054 u76 76),Z1254,Z1254⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z5732 u106 106),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨Z2912,(R Z6672 u122 122),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4198 u20 20) u84 84),(R (R Z7443 u94 94) u122 122),(R u65 Z452 65)⟩,⟨Z1388,(R (R (R Z5199 u20 20) u84 84) u86 86),Z1388,Z1388⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R Z5992 u68 68),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3140 63),(R Z6819 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z704,(R (R Z4771 u20 20) u84 84),(R Z7635 u94 94),Z704⟩,⟨Z1523,(R (R Z5283 u20 20) u84 84),Z1523,Z1523⟩,⟨(R u49 Z2519 49),Z6228,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3295 127),Z7074,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R Z938 u20 20),(R (R (R Z4928 u20 20) u76 76) u84 84),(R (R Z7729 u94 94) u122 122),(R Z938 u20 20)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5453,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2731 113),Z6480,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3561,Z7176,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,Z7223,(R u65 Z21 65)⟩,⟨Z1049,(R Z4977 u76 76),(R Z7762 u122 122),Z1049⟩,⟨Z1920,(R Z5550 u36 36),Z1920,Z1920⟩,⟨Z2777,(R Z6528 u94 94),Z2777,Z2777⟩⟩,⟨⟨(R u70 Z291 70),Z3817,(R Z7343 u94 94),(R u70 Z291 70)⟩,⟨Z1290,(R Z5087 u86 86),Z1290,Z1290⟩,⟨Z2145,(R (R Z5772 u36 36) u106 106),Z2145,Z2145⟩,⟨Z2978,(R Z6731 u68 68),Z2978,Z2978⟩⟩,⟨⟨(R Z510 u106 106),Z4386,(R Z7483 u116 116),(R Z510 u106 106)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5227 u20 20) u84 84),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨Z2344,Z6118,Z2344,Z2344⟩,⟨Z3200,(R Z6846 u68 68),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z750 79),Z4817,Z7665,(R u79 Z750 79)⟩,⟨(R Z1655 u94 94),(R Z5327 u86 86),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2543 49),Z6278,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3415,Z7112,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3663,(R Z7243 u94 94),(R u1 Z45 1)⟩,⟨(R (R Z1102 u6 6) u24 24),(R (R Z5013 u36 36) u76 76),(R Z7812 u116 116),(R (R Z1102 u6 6) u24 24)⟩,⟨(R u70 Z1957 70),Z5600,(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨Z2806,(R Z6568 u122 122),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z334 79),Z3861,Z7368,(R u79 Z334 79)⟩,⟨Z1307,Z5146,Z1307,Z1307⟩,⟨(R Z2214 u47 47),(R Z5822 u106 106),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3050 127),(R (R Z6753 u68 68) u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z581,(R Z4554 u36 36),(R Z7586 u94 94),Z581⟩,⟨Z1492,(R (R Z5249 u20 20) u84 84),Z1492,Z1492⟩,⟨(R u48 Z2364 48),(R Z6158 u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3249 127),(R (R (R Z6882 u68 68) u116 116) u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),Z4868,(R Z7692 u94 94),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1751,(R Z5364 u86 86),Z1751,Z1751⟩,⟨(R u49 Z2597 49),(R Z6338 u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3464,Z7131,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3722,Z7268,(R u65 Z128 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5031 u76 76),(R Z7845 u122 122),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R Z2027 u104 104),(R Z5708 u36 36),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2859,Z6624,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z3982 u20 20) u84 84),Z7426,(R u1 Z414 1)⟩,⟨Z1364,(R Z5173 u106 106),Z1364,Z1364⟩,⟨(R u48 Z2243 48),Z5918,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3096,(R Z6785 u68 68),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z660 79),(R Z4738 u76 76),(R Z7622 u122 122),(R u79 Z660 79)⟩,⟨Z1510,(R (R (R Z5269 u20 20) u36 36) u84 84),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6196,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3266 63),(R Z7057 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z886 u20 20),(R (R Z4905 u76 76) u86 86),(R (R Z7711 u94 94) u122 122),(R Z886 u20 20)⟩,⟨Z1808,(R Z5396 u86 86),Z1808,Z1808⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6448 u122 122),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3525,(R Z7162 u122 122),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z218 u6 6),Z3767,Z7295,(R Z218 u6 6)⟩,⟨Z1260,(R (R Z5059 u20 20) u84 84),Z1260,Z1260⟩,⟨Z2107,Z5746,Z2107,Z2107⟩,⟨(R u49 Z2921 49),Z6682,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z471,(R (R (R Z4216 u20 20) u36 36) u84 84),Z7448,Z471⟩,⟨Z1393,(R (R (R Z5203 u20 20) u84 84) u86 86),Z1393,Z1393⟩,⟨Z2295,(R Z6000 u68 68),Z2295,Z2295⟩,⟨(R u127 Z3154 127),(R (R Z6826 u68 68) u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u70 Z712 70),(R (R Z4775 u20 20) u84 84),(R Z7641 u94 94),(R u70 Z712 70)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5289 u20 20) u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2526 113),Z6236,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3318,Z7080,Z3318,Z3318⟩⟩,⟨⟨Z961,(R (R (R Z4932 u20 20) u76 76) u84 84),Z7733,Z961⟩,⟨Z1871,Z5510,Z1871,Z1871⟩,⟨(R u113 Z2739 113),Z6488,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3579,(R Z7185 u116 116),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3595,Z7193,(R u1 Z4 1)⟩,⟨(R Z967 u84 84),(R (R Z4940 u76 76) u86 86),(R Z7745 u116 116),(R Z967 u84 84)⟩,⟨Z1894,Z5523,Z1894,Z1894⟩,⟨Z2753,(R Z6498 u94 94),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z232 65),Z3793,(R Z7306 u122 122),(R u65 Z232 65)⟩,⟨Z1267,(R (R Z5065 u20 20) u84 84),Z1267,Z1267⟩,⟨(R Z2133 u106 106),(R Z5756 u36 36),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2952 113),Z6694,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z481,(R (R Z4242 u20 20) u84 84),(R Z7458 u116 116),Z481⟩,⟨Z1400,(R (R (R Z5212 u20 20) u36 36) u84 84),Z1400,Z1400⟩,⟨Z2326,(R Z6016 u68 68),Z2326,Z2326⟩,⟨(R u127 Z3166 127),(R (R Z6833 u68 68) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4781 u20 20) u84 84),Z7647,(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5295 u20 20) u84 84) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2531 113),(R Z6250 u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3326,Z7099,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3635,Z7228,(R u65 Z27 65)⟩,⟨(R Z1071 u86 86),(R Z4991 u76 76),(R (R Z7767 u116 116) u122 122),(R Z1071 u86 86)⟩,⟨(R u40 Z1926 40),Z5558,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z2787,Z6538,Z2787,Z2787⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),Z3830,(R (R Z7350 u94 94) u116 116),(R (R u70 Z298 70) u86 86)⟩,⟨Z1296,Z5112,Z1296,Z1296⟩,⟨Z2150,(R Z5787 u36 36),Z2150,Z2150⟩,⟨Z2988,(R (R Z6737 u68 68) u94 94),Z2988,Z2988⟩⟩,⟨⟨(R u15 Z531 15),Z4422,(R Z7488 u122 122),(R u15 Z531 15)⟩,⟨(R (R Z1446 u76 76) u84 84),(R (R Z5233 u20 20) u84 84),(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R u48 Z2350 48),(R Z6128 u94 94),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R Z3224 u122 122),(R Z6861 u68 68),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z755 79),Z4827,(R Z7679 u116 116),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5337 u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2548 49),(R Z6290 u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3433,(R Z7117 u122 122),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3694,Z7249,(R u65 Z70 65)⟩,⟨(R u88 Z1156 88),(R (R Z5019 u36 36) u76 76),(R Z7817 u122 122),(R u88 Z1156 88)⟩,⟨(R u70 Z1968 70),Z5652,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨Z2829,Z6584,Z2829,Z2829⟩⟩,⟨⟨(R u79 Z344 79),Z3873,Z7390,(R u79 Z344 79)⟩,⟨Z1328,(R Z5152 u36 36),Z1328,Z1328⟩,⟨Z2224,(R Z5838 u106 106),Z2224,Z2224⟩,⟨(R u127 Z3062 127),(R Z6760 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4586 u36 36),Z7592,(R u15 Z621 15)⟩,⟨(R Z1497 u94 94),(R (R Z5257 u20 20) u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2382,(R Z6168 u122 122),Z2382,Z2382⟩,⟨(R u127 Z3254 127),(R Z7042 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4880,(R Z7697 u94 94),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1763 u106 106),(R (R Z5374 u36 36) u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2632 113),(R Z6408 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3491,(R Z7136 u122 122),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3741,(R Z7282 u122 122),(R Z162 u20 20)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5040 u76 76) u106 106),(R (R Z7850 u116 116) u122 122),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u40 Z2034 40),(R Z5716 u36 36),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u40 Z2871 40),Z6658,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u65 Z437 65),Z4142,(R Z7434 u94 94),(R u65 Z437 65)⟩,⟨Z1375,Z5191,Z1375,Z1375⟩,⟨(R u48 Z2254 48),(R Z5966 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3120 u122 122),(R (R Z6792 u68 68) u122 122),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z690,(R Z4749 u76 76),Z7628,Z690⟩,⟨Z1515,(R (R (R Z5275 u20 20) u36 36) u84 84),Z1515,Z1515⟩,⟨(R u49 Z2510 49),Z6210,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3271 63),(R Z7065 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R (R (R (R Z4921 u20 20) u76 76) u84 84) u86 86),(R (R Z7722 u94 94) u122 122),(R (R Z911 u84 84) u86 86)⟩,⟨Z1813,(R Z5411 u86 86),Z1813,Z1813⟩,⟨(R u49 Z2705 49),Z6458,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3536,(R Z7167 u116 116),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3603,(R Z7199 u116 116),(R u1 Z8 1)⟩,⟨Z1026,(R (R Z4946 u76 76) u86 86),Z7755,Z1026⟩,⟨Z1900,Z5533,Z1900,Z1900⟩,⟨Z2767,(R Z6514 u94 94),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z239 65),Z3799,(R Z7331 u122 122),(R u65 Z239 65)⟩,⟨Z1282,(R (R Z5071 u20 20) u84 84),Z1282,Z1282⟩,⟨Z2138,(R (R Z5761 u36 36) u106 106),Z2138,Z2138⟩,⟨(R u113 Z2958 113),(R Z6702 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z485,(R Z4262 u86 86),(R Z7467 u122 122),Z485⟩,⟨Z1407,(R (R Z5219 u20 20) u84 84),Z1407,Z1407⟩,⟨Z2330,(R (R Z6026 u68 68) u122 122),Z2330,Z2330⟩,⟨Z3188,(R (R Z6837 u68 68) u94 94),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z743 79),(R Z4790 u86 86),(R Z7651 u122 122),(R u79 Z743 79)⟩,⟨(R Z1627 u24 24),(R (R Z5301 u20 20) u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2536 113),Z6260,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3352,(R Z7104 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,Z7234,(R u65 Z34 65)⟩,⟨Z1081,(R Z5004 u76 76),Z7792,Z1081⟩,⟨Z1932,(R Z5567 u106 106),Z1932,Z1932⟩,⟨Z2796,Z6556,Z2796,Z2796⟩⟩,⟨⟨(R u15 Z314 15),Z3845,Z7356,(R u15 Z314 15)⟩,⟨Z1300,(R Z5128 u36 36),Z1300,Z1300⟩,⟨Z2154,(R Z5799 u106 106),Z2154,Z2154⟩,⟨(R u63 Z3024 63),(R Z6744 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4482,(R Z7578 u94 94),(R u79 Z556 79)⟩,⟨Z1454,(R (R Z5238 u20 20) u84 84),Z1454,Z1454⟩,⟨Z2357,Z6136,Z2357,Z2357⟩,⟨(R (R Z3228 u94 94) u122 122),(R Z6872 u68 68),(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4859 u36 36),(R Z7684 u122 122),(R u15 Z761 15)⟩,⟨Z1712,(R Z5352 u86 86),Z1712,Z1712⟩,⟨(R u113 Z2573 113),(R Z6306 u94 94),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3452,(R Z7122 u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3703,(R Z7254 u116 116),(R u1 Z90 1)⟩,⟨(R u88 Z1162 88),(R Z5023 u76 76),(R Z7837 u116 116),(R u88 Z1162 88)⟩,⟨Z1977,Z5661,Z1977,Z1977⟩,⟨(R u127 Z2841 127),Z6596,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u40 Z360 40),Z3879,(R Z7397 u122 122),(R u40 Z360 40)⟩,⟨(R Z1338 u122 122),Z5157,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2235,(R Z5846 u106 106),Z2235,Z2235⟩,⟨Z3073,(R (R Z6768 u68 68) u94 94),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z646 79),Z4619,(R Z7596 u122 122),(R u79 Z646 79)⟩,⟨Z1503,(R (R (R Z5261 u20 20) u84 84) u106 106),Z1503,Z1503⟩,⟨(R (R Z2395 u106 106) u112 112),Z6176,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 Z3258 127),Z7049,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4886 u106 106),(R (R Z7702 u94 94) u116 116),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1789 u36 36),(R Z5382 u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2636 113),Z6428,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3498,(R Z7149 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3759,(R Z7286 u122 122),(R (R Z166 u20 20) u36 36)⟩,⟨Z1242,(R Z5045 u76 76),Z1242,Z1242⟩,⟨(R u48 (R u40 Z2044 40) 48),Z5724,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u88 Z2889 88),Z6666,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z447 65),Z4178,(R Z7440 u94 94),(R u65 Z447 65)⟩,⟨Z1382,(R (R (R Z5196 u20 20) u84 84) u86 86),Z1382,Z1382⟩,⟨Z2276,(R Z5982 u68 68),Z2276,Z2276⟩,⟨Z3124,(R Z6816 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R Z696 u6 6),Z4765,(R Z7632 u122 122),(R Z696 u6 6)⟩,⟨Z1519,(R (R Z5279 u20 20) u84 84),Z1519,Z1519⟩,⟨(R u49 Z2516 49),(R Z6222 u116 116),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3291 127),Z7070,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z917,(R (R (R Z4925 u20 20) u76 76) u84 84),(R (R Z7726 u94 94) u122 122),Z917⟩,⟨Z1846,Z5430,Z1846,Z1846⟩,⟨(R u49 Z2718 49),Z6472,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3557,(R (R Z7171 u116 116) u122 122),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,Z7217,(R u1 Z18 1)⟩,⟨Z1038,(R Z4968 u76 76),Z7759,Z1038⟩,⟨Z1911,(R Z5542 u36 36),Z1911,Z1911⟩,⟨Z2774,(R (R Z6524 u94 94) u116 116),Z2774,Z2774⟩⟩,⟨⟨(R u70 Z284 70),Z3813,Z7339,(R u70 Z284 70)⟩,⟨Z1287,(R Z5077 u86 86),Z1287,Z1287⟩,⟨Z2142,(R Z5767 u36 36),Z2142,Z2142⟩,⟨Z2969,(R Z6709 u122 122),Z2969,Z2969⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4302 u86 86),(R Z7480 u116 116),(R (R Z507 u76 76) u106 106)⟩,⟨Z1424,(R (R Z5224 u20 20) u84 84),Z1424,Z1424⟩,⟨Z2340,Z6108,Z2340,Z2340⟩,⟨Z3196,(R Z6842 u68 68),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z747 79),(R Z4797 u86 86),Z7662,(R u79 Z747 79)⟩,⟨(R Z1631 u24 24),(R (R Z5310 u20 20) u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2540 113),Z6272,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3385,Z7108,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,(R Z7238 u94 94),(R u1 Z39 1)⟩,⟨(R (R Z1097 u6 6) u24 24),(R Z5010 u76 76),Z7808,(R (R Z1097 u6 6) u24 24)⟩,⟨Z1941,Z5587,Z1941,Z1941⟩,⟨(R Z2803 u86 86),Z6562,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z323,Z3854,Z7360,Z323⟩,⟨Z1304,Z5137,Z1304,Z1304⟩,⟨Z2189,(R Z5818 u106 106),Z2189,Z2189⟩,⟨(R u63 Z3037 63),(R Z6748 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z576,Z4518,(R Z7583 u94 94),Z576⟩,⟨Z1471,(R (R Z5245 u20 20) u84 84),Z1471,Z1471⟩,⟨(R u48 Z2361 48),Z6150,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 Z3238 63),(R Z6879 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z4865 u36 36),(R Z7688 u94 94),(R u48 (R u15 Z765 15) 48)⟩,⟨(R Z1736 u36 36),(R Z5361 u86 86),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2594,Z6330,Z2594,Z2594⟩,⟨Z3460,(R Z7126 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,(R Z7262 u116 116),(R u1 Z104 1)⟩,⟨(R u88 Z1217 88),(R Z5028 u76 76),(R Z7842 u122 122),(R u88 Z1217 88)⟩,⟨Z2022,(R Z5671 u36 36),Z2022,Z2022⟩,⟨(R u127 Z2850 127),Z6616,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z406,Z3883,(R Z7422 u122 122),Z406⟩,⟨Z1343,Z5164,Z1343,Z1343⟩,⟨Z2240,Z5867,Z2240,Z2240⟩,⟨Z3087,(R (R Z6782 u68 68) u94 94),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z657 79),Z4726,(R Z7611 u122 122),(R u79 Z657 79)⟩,⟨Z1507,(R (R Z5266 u20 20) u84 84),Z1507,Z1507⟩,⟨(R Z2399 u106 106),(R Z6190 u94 94),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3263 127),Z7053,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z864,Z4902,(R Z7708 u94 94),Z864⟩,⟨Z1799,(R (R Z5390 u86 86) u106 106),Z1799,Z1799⟩,⟨(R Z2668 u36 36),(R Z6440 u116 116),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3506,Z7159,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3763,(R Z7290 u116 116),(R u1 Z207 1)⟩,⟨Z1256,(R Z5055 u76 76),Z1256,Z1256⟩,⟨(R u40 (R Z2053 u36 36) 40),(R Z5733 u106 106),(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨(R u49 Z2914 49),Z6674,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z455,(R (R Z4202 u20 20) u84 84),Z7444,Z455⟩,⟨Z1389,(R (R (R Z5200 u20 20) u84 84) u86 86),Z1389,Z1389⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5994 u68 68),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3151 127),(R Z6820 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u70 Z706 70),(R (R Z4772 u20 20) u84 84),(R Z7638 u94 94),(R u70 Z706 70)⟩,⟨Z1525,(R (R Z5284 u20 20) u84 84),Z1525,Z1525⟩,⟨(R u49 Z2522 49),(R Z6230 u122 122),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3297 127),Z7076,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z940 u20 20),(R (R (R Z4929 u20 20) u76 76) u84 84),(R (R Z7730 u94 94) u116 116),(R Z940 u20 20)⟩,⟨(R (R Z1868 u68 68) u116 116),Z5463,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u113 Z2732 113),(R Z6482 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3572,(R Z7177 u94 94),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R Z7224 u116 116),(R u65 Z22 65)⟩,⟨Z1063,(R Z4980 u76 76),(R Z7763 u116 116),Z1063⟩,⟨Z1922,Z5551,Z1922,Z1922⟩,⟨Z2778,(R (R Z6530 u94 94) u122 122),Z2778,Z2778⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z3820,(R Z7344 u94 94),(R (R u70 Z294 70) u86 86)⟩,⟨Z1292,Z5103,Z1292,Z1292⟩,⟨Z2146,(R (R Z5773 u36 36) u106 106),Z2146,Z2146⟩,⟨Z2981,(R Z6732 u68 68),Z2981,Z2981⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4396 u106 106),Z7484,(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1442 u84 84),(R (R (R Z5228 u20 20) u84 84) u106 106),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2345,Z6120,Z2345,Z2345⟩,⟨Z3201,(R (R Z6847 u68 68) u122 122),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z751 79),Z4818,Z7673,(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5328 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2544 49),Z6280,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3417,Z7113,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3665,(R Z7244 u94 94),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1129,(R (R (R Z5014 u36 36) u76 76) u106 106),Z7813,Z1129⟩,⟨Z1958,Z5605,Z1958,Z1958⟩,⟨(R u63 Z2808 63),Z6570,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3863,Z7375,(R u79 Z335 79)⟩,⟨Z1308,Z5147,Z1308,Z1308⟩,⟨Z2217,Z5831,Z2217,Z2217⟩,⟨(R u127 Z3051 127),(R Z6754 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z585,(R Z4557 u36 36),(R (R Z7587 u94 94) u122 122),Z585⟩,⟨Z1493,(R (R Z5250 u20 20) u84 84),Z1493,Z1493⟩,⟨Z2365,(R Z6160 u116 116),Z2365,Z2365⟩,⟨(R u127 Z3250 127),(R (R Z6883 u68 68) u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4869 u106 106),(R Z7693 u94 94),(R u79 Z786 79)⟩,⟨(R Z1759 u106 106),(R Z5365 u86 86),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2598 49),(R Z6346 u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3465,Z7132,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3724,(R Z7269 u116 116),(R u65 Z129 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5033 u76 76),(R Z7846 u116 116),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R Z2028 u104 104),(R Z5709 u36 36),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2860,(R Z6626 u122 122),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z415 1),Z4002,Z7429,(R u1 Z415 1)⟩,⟨Z1366,(R Z5175 u106 106),Z1366,Z1366⟩,⟨Z2246,(R Z5942 u116 116),Z2246,Z2246⟩,⟨Z3107,(R Z6788 u68 68),Z3107,Z3107⟩⟩,⟨⟨Z669,(R Z4740 u76 76),Z7623,Z669⟩,⟨Z1511,(R (R (R (R Z5270 u20 20) u36 36) u84 84) u106 106),Z1511,Z1511⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6198,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7058,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R Z887 u20 20),(R Z4909 u76 76),(R Z7718 u94 94),(R Z887 u20 20)⟩,⟨Z1809,(R (R Z5401 u86 86) u106 106),Z1809,Z1809⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6450 u94 94),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3527,Z7163,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3769,(R Z7296 u94 94),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1261,(R (R Z5061 u20 20) u84 84),Z1261,Z1261⟩,⟨Z2108,Z5750,Z2108,Z2108⟩,⟨(R u49 Z2927 49),(R Z6685 u122 122),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z472,(R (R Z4218 u20 20) u84 84),Z7449,Z472⟩,⟨Z1394,(R (R (R Z5205 u20 20) u84 84) u86 86),Z1394,Z1394⟩,⟨Z2300,(R Z6006 u68 68),Z2300,Z2300⟩,⟨(R u127 Z3162 127),(R Z6827 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u70 Z715 70),(R (R Z4776 u20 20) u84 84),(R (R Z7642 u94 94) u122 122),(R u70 Z715 70)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5290 u20 20) u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2527 113),Z6242,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3320,(R Z7081 u122 122),Z3320,Z3320⟩⟩,⟨⟨Z962,(R (R (R Z4934 u20 20) u76 76) u84 84),(R Z7738 u116 116),Z962⟩,⟨Z1873,(R Z5514 u106 106),Z1873,Z1873⟩,⟨(R u113 Z2743 113),(R Z6490 u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3589,Z7186,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,Z7194,(R u1 Z5 1)⟩,⟨Z969,(R (R Z4941 u76 76) u86 86),Z7746,Z969⟩,⟨Z1896,(R Z5525 u106 106),Z1896,Z1896⟩,⟨Z2756,(R Z6500 u94 94),Z2756,Z2756⟩⟩,⟨⟨(R u65 Z233 65),Z3794,(R Z7321 u94 94),(R u65 Z233 65)⟩,⟨Z1268,(R (R (R Z5066 u20 20) u84 84) u106 106),Z1268,Z1268⟩,⟨(R Z2134 u106 106),(R Z5758 u36 36),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2953 113),Z6696,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z482,(R (R Z4246 u20 20) u84 84),Z7459,Z482⟩,⟨Z1401,(R (R Z5213 u20 20) u84 84),Z1401,Z1401⟩,⟨Z2327,(R (R Z6018 u68 68) u116 116),Z2327,Z2327⟩,⟨Z3175,(R (R Z6834 u68 68) u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4782 u20 20) u84 84),Z7648,(R u15 Z738 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5296 u20 20) u84 84) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2532 113),(R Z6252 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3327,Z7101,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3637,Z7229,(R u65 Z28 65)⟩,⟨(R Z1072 u86 86),(R Z5001 u76 76),(R Z7768 u122 122),(R Z1072 u86 86)⟩,⟨(R u40 Z1927 40),(R Z5559 u106 106),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2790,Z6540,Z2790,Z2790⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),Z3832,(R Z7351 u94 94),(R (R u70 Z299 70) u86 86)⟩,⟨Z1297,Z5114,Z1297,Z1297⟩,⟨Z2151,(R Z5789 u106 106),Z2151,Z2151⟩,⟨Z2989,(R Z6738 u68 68),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z550 79),Z4466,(R Z7567 u94 94),(R u79 Z550 79)⟩,⟨Z1447,(R (R Z5234 u20 20) u84 84),Z1447,Z1447⟩,⟨(R u48 Z2351 48),Z6130,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R (R Z3225 u94 94) u122 122),(R (R Z6862 u68 68) u122 122),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z757 79),Z4836,Z7680,(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5339 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2549 49),(R Z6292 u122 122),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3434,(R Z7118 u94 94),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3696,Z7251,(R u65 Z71 65)⟩,⟨(R u88 Z1158 88),(R (R Z5020 u36 36) u76 76),Z7833,(R u88 Z1158 88)⟩,⟨(R u70 Z1969 70),(R Z5653 u36 36),(R u70 Z1969 70),(R u70 Z1969 70)⟩,⟨(R u127 Z2834 127),Z6588,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3874,(R Z7391 u122 122),(R u79 Z346 79)⟩,⟨(R Z1335 u94 94),(R Z5154 u36 36),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2225,(R Z5841 u106 106),Z2225,Z2225⟩,⟨(R u127 Z3063 127),(R (R Z6761 u68 68) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4609,Z7593,(R u15 Z622 15)⟩,⟨Z1499,(R (R (R Z5258 u20 20) u36 36) u84 84),Z1499,Z1499⟩,⟨Z2383,Z6170,Z2383,Z2383⟩,⟨(R u127 Z3255 127),Z7043,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4881,(R Z7699 u94 94),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1765,(R (R (R Z5375 u36 36) u86 86) u106 106),Z1765,Z1765⟩,⟨(R u113 Z2633 113),Z6410,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3493,(R Z7142 u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3745,Z7283,(R Z163 u36 36)⟩,⟨Z1235,(R (R Z5041 u76 76) u106 106),(R Z7851 u122 122),Z1235⟩,⟨(R u48 (R u40 Z2038 40) 48),Z5717,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R u40 Z2873 40),Z6660,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u65 Z440 65),Z4146,(R Z7435 u94 94),(R u65 Z440 65)⟩,⟨Z1376,(R (R (R Z5193 u20 20) u84 84) u86 86),Z1376,Z1376⟩,⟨(R u48 Z2255 48),(R Z5968 u68 68),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3121 u116 116) u122 122),(R (R Z6807 u68 68) u94 94),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R Z693 u6 6),(R (R Z4751 u20 20) u84 84),(R Z7629 u122 122),(R Z693 u6 6)⟩,⟨Z1516,(R (R (R Z5276 u20 20) u36 36) u84 84),Z1516,Z1516⟩,⟨(R u49 Z2511 49),Z6214,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7066,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R (R (R Z4922 u20 20) u76 76) u84 84),(R Z7723 u94 94),(R (R Z913 u84 84) u86 86)⟩,⟨Z1814,(R Z5416 u86 86),Z1814,Z1814⟩,⟨(R u49 Z2706 49),Z6460,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3540,Z7168,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3604,Z7200,(R u1 Z9 1)⟩,⟨Z1027,(R (R Z4950 u76 76) u86 86),(R Z7756 u116 116),Z1027⟩,⟨Z1901,(R Z5535 u106 106),Z1901,Z1901⟩,⟨Z2768,(R Z6520 u94 94),Z2768,Z2768⟩⟩,⟨⟨(R u70 Z275 70),Z3800,(R Z7332 u94 94),(R u70 Z275 70)⟩,⟨Z1283,(R (R Z5072 u20 20) u84 84),Z1283,Z1283⟩,⟨Z2139,(R Z5763 u36 36),Z2139,Z2139⟩,⟨(R Z2961 u122 122),(R Z6704 u116 116),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z491,(R Z4266 u86 86),Z7477,Z491⟩,⟨Z1410,(R (R Z5220 u20 20) u84 84),Z1410,Z1410⟩,⟨Z2331,Z6102,Z2331,Z2331⟩,⟨Z3192,(R (R (R Z6838 u68 68) u94 94) u122 122),Z3192,Z3192⟩⟩,⟨⟨(R u79 Z744 79),(R Z4791 u86 86),Z7655,(R u79 Z744 79)⟩,⟨(R Z1628 u24 24),(R (R Z5304 u20 20) u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2537 113),Z6262,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3357,Z7105,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3644,(R Z7235 u116 116),Z35⟩,⟨Z1083,(R (R Z5005 u76 76) u106 106),(R Z7794 u116 116),Z1083⟩,⟨(R u40 Z1935 40),(R Z5569 u106 106),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2800,(R Z6557 u116 116),Z2800,Z2800⟩⟩,⟨⟨(R u15 Z315 15),Z3847,Z7357,(R u15 Z315 15)⟩,⟨Z1301,Z5129,Z1301,Z1301⟩,⟨Z2155,(R Z5801 u106 106),Z2155,Z2155⟩,⟨(R u63 Z3025 63),(R (R Z6745 u68 68) u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4494,(R Z7579 u94 94),(R u79 Z557 79)⟩,⟨Z1455,(R (R Z5239 u20 20) u84 84),Z1455,Z1455⟩,⟨Z2358,Z6140,Z2358,Z2358⟩,⟨(R (R Z3229 u94 94) u122 122),(R (R Z6873 u68 68) u122 122),(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4860 u36 36),(R Z7685 u116 116),(R u48 (R u15 Z762 15) 48)⟩,⟨(R Z1733 u36 36),(R (R Z5353 u36 36) u86 86),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2574 113),Z6310,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3454,(R Z7123 u94 94),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3704,Z7255,(R u1 Z91 1)⟩,⟨Z1174,(R Z5024 u76 76),(R Z7839 u122 122),Z1174⟩,⟨(R u40 Z1978 40),Z5662,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z2846 127),(R Z6598 u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u40 Z371 40),Z3880,(R Z7412 u94 94),(R u40 Z371 40)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5158 u106 106),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2236,(R Z5850 u106 106),Z2236,Z2236⟩,⟨Z3082,(R Z6769 u68 68),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z647 79),Z4637,Z7603,(R u79 Z647 79)⟩,⟨Z1504,(R (R Z5262 u20 20) u84 84),Z1504,Z1504⟩,⟨(R (R Z2396 u106 106) u112 112),Z6182,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3259 127),(R Z7050 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4888 u106 106),(R Z7703 u94 94),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1796,(R (R Z5383 u86 86) u106 106),Z1796,Z1796⟩,⟨(R Z2645 u116 116),Z6430,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3500,Z7150,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3760,(R Z7287 u116 116),(R (R Z167 u20 20) u36 36)⟩,⟨Z1248,(R Z5046 u76 76),Z1248,Z1248⟩,⟨(R u48 (R u40 Z2045 40) 48),Z5729,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u88 Z2900 88),Z6668,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4190 u20 20) u84 84) u86 86),(R (R Z7441 u94 94) u116 116),(R u65 Z449 65)⟩,⟨Z1383,(R (R (R Z5197 u20 20) u84 84) u86 86),Z1383,Z1383⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R Z5986 u68 68) u94 94),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u63 Z3127 63),(R (R Z6817 u68 68) u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z697 u6 6),(R (R (R Z4768 u20 20) u84 84) u86 86),(R Z7633 u94 94),(R Z697 u6 6)⟩,⟨Z1520,(R (R Z5280 u20 20) u84 84),Z1520,Z1520⟩,⟨(R u49 Z2517 49),(R Z6224 u116 116),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u127 Z3292 127),(R Z7071 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z934,(R (R (R Z4926 u20 20) u76 76) u84 84),(R (R Z7727 u94 94) u116 116),Z934⟩,⟨(R (R Z1865 u104 104) u116 116),Z5442,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u49 Z2719 49),Z6474,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3559,(R Z7172 u122 122),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,Z7219,(R u65 Z19 65)⟩,⟨Z1046,(R (R Z4969 u36 36) u76 76),(R Z7760 u116 116),Z1046⟩,⟨Z1918,(R (R Z5544 u36 36) u106 106),Z1918,Z1918⟩,⟨Z2775,(R Z6525 u94 94),Z2775,Z2775⟩⟩,⟨⟨(R u70 Z286 70),Z3814,(R Z7340 u116 116),(R u70 Z286 70)⟩,⟨Z1288,(R (R Z5078 u36 36) u86 86),Z1288,Z1288⟩,⟨Z2143,(R (R Z5769 u36 36) u106 106),Z2143,Z2143⟩,⟨Z2976,(R Z6710 u122 122),Z2976,Z2976⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4310 u86 86),Z7481,(R (R Z508 u76 76) u106 106)⟩,⟨Z1427,(R (R (R Z5225 u20 20) u36 36) u84 84),Z1427,Z1427⟩,⟨Z2342,Z6110,Z2342,Z2342⟩,⟨Z3197,(R Z6844 u68 68),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z748 79),(R Z4798 u86 86),Z7663,(R u79 Z748 79)⟩,⟨(R u88 Z1649 88),(R (R Z5311 u20 20) u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2541,Z6274,Z2541,Z2541⟩,⟨Z3412,Z7109,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3651,(R Z7239 u94 94),(R u1 Z43 1)⟩,⟨(R (R Z1099 u6 6) u24 24),(R Z5011 u76 76),(R Z7809 u116 116),(R (R Z1099 u6 6) u24 24)⟩,⟨Z1955,Z5589,Z1955,Z1955⟩,⟨(R Z2804 u86 86),Z6564,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u79 Z328 79),Z3858,(R Z7361 u122 122),(R u79 Z328 79)⟩,⟨Z1305,(R Z5138 u36 36),Z1305,Z1305⟩,⟨(R Z2211 u47 47),(R Z5820 u106 106),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u127 Z3045 127),(R Z6749 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z579,Z4522,(R Z7584 u94 94),Z579⟩,⟨Z1490,(R (R Z5247 u20 20) u84 84),Z1490,Z1490⟩,⟨(R u48 Z2362 48),Z6152,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z6880 u68 68) u122 122),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4866 u36 36),(R Z7689 u94 94),(R u15 Z766 15)⟩,⟨Z1737,(R Z5362 u86 86),Z1737,Z1737⟩,⟨(R u49 Z2595 49),Z6334,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3462,(R (R Z7127 u94 94) u122 122),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3718,Z7263,(R u65 Z126 65)⟩,⟨(R u88 Z1218 88),(R (R Z5029 u76 76) u106 106),(R Z7843 u116 116),(R u88 Z1218 88)⟩,⟨(R Z2024 u104 104),Z5679,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2852 127),(R Z6618 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z408 1),Z3885,(R Z7423 u94 94),(R u1 Z408 1)⟩,⟨Z1355,Z5169,Z1355,Z1355⟩,⟨Z2241,Z5868,Z2241,Z2241⟩,⟨Z3091,(R Z6783 u68 68),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z658 79),(R Z4733 u76 76),(R Z7620 u116 116),(R u79 Z658 79)⟩,⟨Z1508,(R (R Z5267 u20 20) u84 84),Z1508,Z1508⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z6192 u94 94),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3264,Z7055,Z3264,Z3264⟩⟩,⟨⟨Z882,Z4903,(R (R Z7709 u94 94) u116 116),Z882⟩,⟨Z1800,(R Z5394 u86 86),Z1800,Z1800⟩,⟨(R Z2669 u20 20),Z6442,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3517,(R Z7160 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3764,(R (R Z7291 u116 116) u122 122),(R u1 Z212 1)⟩,⟨Z1257,(R (R (R Z5057 u20 20) u84 84) u86 86),Z1257,Z1257⟩,⟨Z2084,(R Z5736 u106 106),Z2084,Z2084⟩,⟨(R u49 Z2917 49),(R Z6678 u116 116),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z459,(R (R Z4206 u20 20) u84 84),Z7445,Z459⟩,⟨Z1390,(R (R (R (R Z5201 u20 20) u84 84) u86 86) u106 106),Z1390,Z1390⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z5996 u68 68),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u127 Z3152 127),(R Z6821 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u70 Z708 70),(R (R Z4773 u20 20) u84 84),(R Z7639 u94 94),(R u70 Z708 70)⟩,⟨Z1526,(R (R (R Z5285 u20 20) u84 84) u106 106),Z1526,Z1526⟩,⟨(R u49 Z2524 49),(R Z6232 u122 122),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3299 127),Z7078,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R Z941 u20 20),(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R (R (R Z7731 u94 94) u116 116) u122 122),(R Z941 u20 20)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z5464 u36 36),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2733 113),(R Z6484 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3575,Z7179,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,Z7225,(R u65 Z24 65)⟩,⟨Z1064,(R Z4983 u76 76),Z7764,Z1064⟩,⟨Z1923,(R Z5552 u106 106),Z1923,Z1923⟩,⟨Z2779,(R (R Z6532 u94 94) u122 122),Z2779,Z2779⟩⟩,⟨⟨(R u70 Z295 70),Z3823,(R Z7345 u94 94),(R u70 Z295 70)⟩,⟨Z1293,Z5104,Z1293,Z1293⟩,⟨Z2147,(R Z5777 u36 36),Z2147,Z2147⟩,⟨Z2984,(R Z6733 u68 68),Z2984,Z2984⟩⟩,⟨⟨Z512,Z4410,(R Z7485 u122 122),Z512⟩,⟨(R Z1443 u76 76),(R (R Z5229 u20 20) u84 84),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2347,Z6122,Z2347,Z2347⟩,⟨Z3203,(R Z6854 u68 68),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z752 79),(R Z4819 u106 106),Z7674,(R u79 Z752 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5329 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2545 49),(R Z6282 u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3418,Z7114,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3689,(R (R Z7245 u94 94) u116 116),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1148,(R (R Z5015 u36 36) u76 76),(R Z7814 u122 122),Z1148⟩,⟨(R u70 Z1959 70),Z5606,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨(R u63 Z2814 63),Z6572,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3864,(R Z7376 u122 122),(R u79 Z340 79)⟩,⟨Z1316,(R Z5148 u36 36),Z1316,Z1316⟩,⟨Z2218,Z5835,Z2218,Z2218⟩,⟨(R u127 Z3056 127),(R Z6755 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z588,(R Z4558 u36 36),Z7588,Z588⟩,⟨(R Z1494 u94 94),(R (R (R Z5251 u20 20) u84 84) u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2367,Z6162,Z2367,Z2367⟩,⟨(R u127 Z3251 127),Z7038,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4873,(R (R Z7694 u94 94) u116 116),(R u79 Z787 79)⟩,⟨(R Z1760 u106 106),(R Z5371 u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2607 49),(R Z6348 u122 122),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3467,Z7133,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,Z7270,(R u65 Z130 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5034 u76 76),(R (R Z7847 u116 116) u122 122),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2029,(R (R Z5710 u36 36) u106 106),Z2029,Z2029⟩,⟨(R u40 Z2862 40),(R Z6628 u122 122),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u1 Z420 1),Z4006,Z7430,(R u1 Z420 1)⟩,⟨Z1369,(R Z5176 u106 106),Z1369,Z1369⟩,⟨(R u48 Z2248 48),(R Z5958 u68 68),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3116,(R Z6789 u68 68),Z3116,Z3116⟩⟩,⟨⟨Z671,(R (R Z4741 u36 36) u76 76),Z7625,Z671⟩,⟨Z1512,(R (R (R Z5271 u20 20) u36 36) u84 84),Z1512,Z1512⟩,⟨(R u48 (R u40 Z2465 40) 48),Z6200,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨(R u63 Z3268 63),Z7062,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z888 u20 20),(R Z4910 u76 76),(R Z7719 u94 94),(R Z888 u20 20)⟩,⟨Z1810,(R (R Z5402 u86 86) u106 106),Z1810,Z1810⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6452 u94 94),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3528,(R Z7164 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3771,Z7298,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1262,(R (R Z5062 u20 20) u84 84),Z1262,Z1262⟩,⟨Z2121,(R Z5753 u36 36),Z2121,Z2121⟩,⟨(R u49 Z2929 49),(R Z6686 u122 122),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z475,(R (R Z4222 u20 20) u84 84),(R Z7450 u116 116),Z475⟩,⟨Z1395,(R (R (R Z5206 u20 20) u84 84) u86 86),Z1395,Z1395⟩,⟨Z2301,(R Z6010 u68 68),Z2301,Z2301⟩,⟨(R u127 Z3163 127),(R (R Z6829 u68 68) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z720 u94 94),(R (R (R Z4777 u20 20) u84 84) u106 106),Z7643,(R Z720 u94 94)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5291 u20 20) u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2528 113),Z6244,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3322,(R Z7096 u94 94),Z3322,Z3322⟩⟩,⟨⟨(R Z964 u84 84),(R (R (R Z4935 u20 20) u76 76) u84 84),Z7739,(R Z964 u84 84)⟩,⟨Z1885,Z5519,Z1885,Z1885⟩,⟨(R u113 Z2744 113),(R Z6492 u122 122),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3591,Z7190,Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3598,Z7197,(R u1 Z6 1)⟩,⟨Z1023,(R (R (R Z4942 u36 36) u76 76) u86 86),(R Z7747 u122 122),Z1023⟩,⟨Z1897,Z5531,Z1897,Z1897⟩,⟨Z2757,(R Z6504 u94 94),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z237 65),Z3795,Z7322,(R u65 Z237 65)⟩,⟨Z1273,(R (R Z5068 u20 20) u84 84),Z1273,Z1273⟩,⟨Z2135,(R Z5759 u36 36),Z2135,Z2135⟩,⟨(R u113 Z2955 113),(R Z6698 u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z483,(R (R Z4250 u20 20) u84 84),(R Z7460 u122 122),Z483⟩,⟨Z1404,(R (R Z5214 u20 20) u84 84),Z1404,Z1404⟩,⟨Z2328,(R Z6022 u68 68),Z2328,Z2328⟩,⟨Z3177,(R (R Z6835 u68 68) u94 94),Z3177,Z3177⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R Z4783 u20 20) u84 84),(R Z7649 u116 116),(R (R u15 Z741 15) u47 47)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5297 u20 20) u84 84) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2533 113),Z6254,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3328,Z7102,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3639,Z7230,(R u65 Z29 65)⟩,⟨(R Z1074 u86 86),(R (R Z5002 u36 36) u76 76),Z7772,(R Z1074 u86 86)⟩,⟨Z1929,Z5563,Z1929,Z1929⟩,⟨Z2791,Z6546,Z2791,Z2791⟩⟩,⟨⟨Z300,Z3842,(R (R Z7352 u94 94) u122 122),Z300⟩,⟨Z1298,Z5115,Z1298,Z1298⟩,⟨Z2152,Z5793,Z2152,Z2152⟩,⟨Z2990,(R Z6740 u68 68),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z551 79),Z4470,Z7573,(R u79 Z551 79)⟩,⟨Z1452,(R (R Z5236 u20 20) u84 84),Z1452,Z1452⟩,⟨(R u48 Z2352 48),Z6132,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R (R Z3226 u94 94) u122 122),(R Z6869 u68 68),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R u15 Z759 15),Z4841,(R Z7681 u122 122),(R u15 Z759 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5341 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2550 49),Z6298,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3437,(R Z7119 u94 94),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z88,Z3697,Z7252,Z88⟩,⟨(R u88 Z1159 88),(R Z5021 u76 76),Z7835,(R u88 Z1159 88)⟩,⟨(R u70 Z1970 70),Z5654,(R u70 Z1970 70),(R u70 Z1970 70)⟩,⟨(R u127 Z2837 127),(R Z6590 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z349,Z3875,(R Z7394 u122 122),Z349⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5155 u36 36),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2230,(R Z5842 u106 106),Z2230,Z2230⟩,⟨Z3068,(R Z6762 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z634 15),Z4611,(R Z7594 u116 116),(R u15 Z634 15)⟩,⟨Z1501,(R (R Z5259 u20 20) u84 84),Z1501,Z1501⟩,⟨Z2384,Z6172,Z2384,Z2384⟩,⟨(R u127 Z3256 127),Z7047,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4882,(R Z7700 u94 94),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1786 u36 36),(R (R Z5379 u36 36) u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2634 113),Z6414,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3495,(R Z7144 u122 122),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3756,(R Z7284 u116 116),(R (R Z164 u20 20) u36 36)⟩,⟨Z1236,(R Z5042 u76 76),(R (R Z7852 u116 116) u122 122),Z1236⟩,⟨(R u48 (R u40 Z2039 40) 48),Z5722,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R u40 Z2876 40),(R Z6662 u116 116),(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨(R u65 Z441 65),Z4158,(R Z7436 u94 94),(R u65 Z441 65)⟩,⟨Z1377,(R (R (R Z5194 u20 20) u84 84) u86 86),Z1377,Z1377⟩,⟨Z2258,(R Z5970 u68 68),Z2258,Z2258⟩,⟨(R Z3122 u116 116),(R Z6808 u68 68),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z694,Z4757,(R Z7630 u116 116),Z694⟩,⟨Z1517,(R (R Z5277 u20 20) u84 84),Z1517,Z1517⟩,⟨(R u49 Z2514 49),Z6218,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3273 63),(R Z7067 u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z914 u84 84),(R (R (R Z4923 u20 20) u76 76) u84 84),(R (R Z7724 u94 94) u116 116),(R Z914 u84 84)⟩,⟨Z1815,(R Z5417 u86 86),Z1815,Z1815⟩,⟨(R u49 Z2707 49),Z6464,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3543,(R Z7169 u122 122),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,Z7215,(R u1 Z12 1)⟩,⟨Z1031,(R (R Z4951 u76 76) u86 86),Z7757,Z1031⟩,⟨Z1905,Z5540,Z1905,Z1905⟩,⟨Z2769,(R (R Z6521 u94 94) u116 116),Z2769,Z2769⟩⟩,⟨⟨(R u70 Z277 70),Z3810,Z7334,(R u70 Z277 70)⟩,⟨Z1285,(R Z5074 u86 86),Z1285,Z1285⟩,⟨Z2140,(R Z5765 u36 36),Z2140,Z2140⟩,⟨Z2966,(R (R Z6706 u116 116) u122 122),Z2966,Z2966⟩⟩,⟨⟨Z502,(R Z4278 u86 86),(R Z7478 u122 122),Z502⟩,⟨Z1413,(R (R Z5222 u20 20) u84 84),Z1413,Z1413⟩,⟨Z2338,Z6104,Z2338,Z2338⟩,⟨Z3194,(R Z6839 u68 68),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4792 u86 86) u106 106),Z7656,(R u79 Z745 79)⟩,⟨Z1629,(R (R Z5305 u20 20) u84 84),Z1629,Z1629⟩,⟨(R u113 Z2538 113),Z6264,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3359,(R Z7106 u122 122),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,Z7236,(R u1 Z37 1)⟩,⟨Z1085,(R Z5006 u76 76),(R (R Z7795 u116 116) u122 122),Z1085⟩,⟨(R u40 Z1936 40),(R Z5571 u106 106),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R Z2801 u86 86),(R Z6558 u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u15 Z318 15),Z3848,Z7358,(R u15 Z318 15)⟩,⟨Z1302,(R Z5131 u106 106),Z1302,Z1302⟩,⟨Z2156,Z5810,Z2156,Z2156⟩,⟨(R u63 Z3031 63),(R Z6746 u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4502,(R Z7580 u94 94),(R Z562 u76 76)⟩,⟨Z1465,(R (R Z5241 u20 20) u84 84),Z1465,Z1465⟩,⟨(R u48 Z2359 48),Z6146,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u63 Z3233 63),(R Z6876 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4861 u36 36) u106 106),(R (R Z7686 u116 116) u122 122),(R u15 Z763 15)⟩,⟨(R Z1734 u36 36),(R Z5354 u86 86),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2577 113),Z6314,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3456,(R Z7124 u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3706,(R Z7256 u122 122),(R u1 Z92 1)⟩,⟨Z1181,(R Z5026 u76 76),(R Z7840 u116 116),Z1181⟩,⟨Z2015,(R Z5663 u36 36),Z2015,Z2015⟩,⟨(R u127 Z2847 127),(R Z6600 u122 122),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z3881,Z7413,(R u88 (R u70 Z382 70) 88)⟩,⟨(R (R Z1340 u94 94) u122 122),Z5160,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2237,(R Z5851 u106 106),Z2237,Z2237⟩,⟨Z3085,(R Z6780 u68 68),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z648 79),(R Z4665 u106 106),(R Z7604 u122 122),(R u79 Z648 79)⟩,⟨Z1505,(R (R Z5263 u20 20) u84 84),Z1505,Z1505⟩,⟨(R (R Z2397 u106 106) u112 112),Z6184,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3260 127),Z7051,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4897,(R (R Z7704 u94 94) u122 122),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1797,(R Z5387 u86 86),Z1797,Z1797⟩,⟨Z2652,Z6436,Z2652,Z2652⟩,⟨Z3503,(R Z7151 u122 122),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z194,Z3761,Z7288,Z194⟩,⟨Z1251,(R Z5050 u76 76),Z1251,Z1251⟩,⟨(R u40 Z2046 40),Z5730,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6670 u122 122),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4194 u20 20) u84 84),(R Z7442 u94 94),(R u65 Z450 65)⟩,⟨Z1387,(R (R (R (R Z5198 u20 20) u36 36) u84 84) u86 86),Z1387,Z1387⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z5990 u68 68),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u63 Z3128 63),(R (R Z6818 u68 68) u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u70 Z702 70),(R (R Z4770 u20 20) u84 84),(R Z7634 u94 94),(R u70 Z702 70)⟩,⟨Z1521,(R (R Z5282 u20 20) u84 84),Z1521,Z1521⟩,⟨(R u49 Z2518 49),Z6226,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3294 127),Z7072,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z935,(R (R (R (R Z4927 u20 20) u36 36) u76 76) u84 84),(R Z7728 u94 94),Z935⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5447 u106 106),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2727 113),Z6476,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3560,Z7173,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,Z7222,(R u65 Z20 65)⟩,⟨Z1048,(R Z4970 u76 76),Z7761,Z1048⟩,⟨Z1919,(R Z5548 u36 36),Z1919,Z1919⟩,⟨Z2776,(R Z6526 u94 94),Z2776,Z2776⟩⟩,⟨⟨(R u70 Z288 70),Z3816,Z7341,(R u70 Z288 70)⟩,⟨Z1289,(R Z5086 u86 86),Z1289,Z1289⟩,⟨Z2144,(R (R Z5771 u36 36) u106 106),Z2144,Z2144⟩,⟨Z2977,(R Z6712 u122 122),Z2977,Z2977⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4374,(R Z7482 u122 122),(R (R Z509 u76 76) u106 106)⟩,⟨Z1433,(R (R Z5226 u20 20) u84 84),Z1433,Z1433⟩,⟨Z2343,Z6112,Z2343,Z2343⟩,⟨Z3198,(R (R Z6845 u68 68) u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z749 79),(R Z4816 u36 36),(R Z7664 u116 116),(R u79 Z749 79)⟩,⟨(R u88 Z1650 88),(R (R Z5312 u20 20) u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2542 49),Z6276,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3413,Z7110,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3661,(R Z7240 u94 94),(R u1 Z44 1)⟩,⟨(R (R Z1100 u6 6) u24 24),(R (R Z5012 u36 36) u76 76),(R Z7811 u122 122),(R (R Z1100 u6 6) u24 24)⟩,⟨Z1956,Z5597,Z1956,Z1956⟩,⟨(R Z2805 u86 86),(R Z6566 u122 122),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u79 Z331 79),Z3860,Z7366,(R u79 Z331 79)⟩,⟨Z1306,(R Z5141 u106 106),Z1306,Z1306⟩,⟨(R Z2212 u47 47),(R Z5821 u106 106),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3049 127),(R Z6752 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z580,Z4542,(R (R Z7585 u94 94) u116 116),Z580⟩,⟨Z1491,(R (R (R Z5248 u20 20) u36 36) u84 84),Z1491,Z1491⟩,⟨(R u48 Z2363 48),Z6156,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3248 127),(R (R Z6881 u68 68) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4867 u36 36),(R Z7691 u94 94),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1750,(R (R Z5363 u36 36) u86 86),Z1750,Z1750⟩,⟨(R u49 Z2596 49),Z6336,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3463,Z7129,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3719,Z7266,(R u65 Z127 65)⟩,⟨(R u88 Z1228 88),(R Z5030 u76 76),Z7844,(R u88 Z1228 88)⟩,⟨(R Z2025 u104 104),(R Z5692 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2855,(R Z6620 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z411 1),Z3886,Z7424,(R u1 Z411 1)⟩,⟨Z1356,Z5171,Z1356,Z1356⟩,⟨Z2242,Z5890,Z2242,Z2242⟩,⟨Z3094,(R Z6784 u68 68),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4734 u20 20) u76 76) u84 84),Z7621,(R u79 Z659 79)⟩,⟨Z1509,(R (R (R Z5268 u20 20) u36 36) u84 84),Z1509,Z1509⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6194,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3265 63),Z7056,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z885 u20 20),(R (R (R Z4904 u20 20) u76 76) u84 84),(R Z7710 u94 94),(R Z885 u20 20)⟩,⟨Z1801,(R Z5395 u86 86),Z1801,Z1801⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6446 u122 122),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3521,Z7161,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3765,(R Z7292 u122 122),(R u1 Z213 1)⟩,⟨Z1259,(R (R Z5058 u20 20) u84 84),Z1259,Z1259⟩,⟨Z2104,(R Z5737 u106 106),Z2104,Z2104⟩,⟨(R u49 Z2920 49),(R Z6680 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z470,(R (R Z4210 u20 20) u84 84),Z7447,Z470⟩,⟨Z1392,(R (R (R Z5202 u20 20) u84 84) u86 86),Z1392,Z1392⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z5998 u68 68),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3153 127),(R Z6824 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z710,(R (R (R Z4774 u20 20) u36 36) u84 84),(R (R Z7640 u94 94) u116 116),Z710⟩,⟨Z1553,(R (R Z5287 u20 20) u84 84),Z1553,Z1553⟩,⟨(R u113 Z2525 113),Z6234,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3317,(R Z7079 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z960,(R (R (R Z4931 u20 20) u76 76) u84 84),(R (R Z7732 u94 94) u122 122),Z960⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z5465 u36 36),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u113 Z2738 113),Z6486,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3578,Z7183,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R Z7226 u122 122),(R u65 Z25 65)⟩,⟨Z1065,(R Z4988 u76 76),(R Z7765 u122 122),Z1065⟩,⟨Z1924,Z5554,Z1924,Z1924⟩,⟨Z2781,Z6534,Z2781,Z2781⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),Z3827,(R Z7348 u94 94),(R (R u70 Z296 70) u86 86)⟩,⟨Z1294,(R Z5105 u36 36),Z1294,Z1294⟩,⟨Z2148,(R Z5780 u36 36),Z2148,Z2148⟩,⟨Z2986,(R Z6735 u68 68),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z518 15),Z4418,(R Z7486 u116 116),(R u15 Z518 15)⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5230 u20 20) u84 84),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2348,(R Z6125 u94 94),Z2348,Z2348⟩,⟨Z3211,(R (R Z6855 u68 68) u122 122),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z753 79),Z4823,(R Z7677 u122 122),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5331 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2546 49),Z6286,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3420,(R Z7115 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3690,(R Z7246 u94 94),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1153 u24 24),(R (R Z5016 u36 36) u76 76),(R Z7815 u116 116),(R Z1153 u24 24)⟩,⟨(R u70 Z1960 70),Z5630,(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u63 Z2815 63),Z6578,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3866,(R Z7387 u122 122),(R u79 Z341 79)⟩,⟨Z1317,(R Z5149 u36 36),Z1317,Z1317⟩,⟨Z2219,Z5836,Z2219,Z2219⟩,⟨(R u127 Z3057 127),(R Z6756 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z590,(R (R Z4562 u36 36) u106 106),Z7589,Z590⟩,⟨(R Z1495 u94 94),(R (R Z5255 u20 20) u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2368,Z6164,Z2368,Z2368⟩,⟨(R u127 Z3252 127),Z7040,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4875,(R Z7695 u94 94),(R u79 Z792 79)⟩,⟨Z1761,(R Z5372 u86 86),Z1761,Z1761⟩,⟨(R u49 Z2609 49),Z6402,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3488,(R Z7134 u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3737,Z7279,(R Z139 u68 68)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5037 u76 76) u106 106),(R Z7848 u122 122),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z5714 u36 36),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u40 Z2865 40),Z6654,(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u1 Z426 1),(R (R (R Z4054 u20 20) u76 76) u84 84),(R Z7431 u116 116),(R u1 Z426 1)⟩,⟨Z1370,(R Z5177 u106 106),Z1370,Z1370⟩,⟨(R u48 Z2249 48),(R Z5962 u68 68),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3118 u116 116) u122 122),(R (R Z6790 u68 68) u116 116),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z677,(R (R Z4744 u76 76) u106 106),(R Z7626 u122 122),Z677⟩,⟨Z1513,(R (R (R Z5272 u20 20) u36 36) u84 84),Z1513,Z1513⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6202,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u63 Z3269 63),Z7063,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z889,(R (R Z4911 u36 36) u76 76),(R (R Z7720 u94 94) u116 116),Z889⟩,⟨Z1811,(R Z5406 u86 86),Z1811,Z1811⟩,⟨Z2700,Z6454,Z2700,Z2700⟩,⟨Z3530,Z7165,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3773,(R Z7304 u116 116),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1264,(R (R (R Z5063 u20 20) u36 36) u84 84),Z1264,Z1264⟩,⟨(R Z2130 u106 106),(R (R Z5754 u36 36) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2930 49),(R Z6688 u122 122),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z478,(R (R (R Z4226 u20 20) u84 84) u106 106),Z7451,Z478⟩,⟨Z1397,(R (R (R Z5207 u20 20) u84 84) u86 86),Z1397,Z1397⟩,⟨(R Z2318 u47 47),(R Z6012 u68 68),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3164 127),(R (R Z6830 u68 68) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4778 u20 20) u84 84),Z7644,(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5292 u20 20) u84 84) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2529 113),Z6246,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3324,Z7097,Z3324,Z3324⟩⟩,⟨⟨(R Z965 u84 84),(R (R (R Z4936 u20 20) u76 76) u84 84),(R Z7740 u122 122),(R Z965 u84 84)⟩,⟨Z1887,Z5520,Z1887,Z1887⟩,⟨(R u113 Z2745 113),(R Z6494 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3593,(R Z7191 u94 94),Z3593,Z3593⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39432 ok39432)
