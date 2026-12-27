import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s35570 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408193) (lf 108861583835156) (lf 57349)) (node (lf 6509830161) (lf 105564056027200) (lf 6509830161) (lf 6509830161)) (node (lf 57729259970569) (lf 112155823800348) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 945860934504169484) (lf 16443613413) (lf 16443613413))) (node (node (lf 9740205143287027277830) (lf 3490145) (lf 7231970447087142141994) (lf 9740205143287027277830)) (node (lf 131403384971407) (lf 79173158895632) (lf 131403384971407) (lf 131403384971407)) (node (lf 12322920488879339913230) (lf 6863008549512073887796) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194287) (lf 14497079384) (lf 16175194287) (lf 16175194287))) (node (node (lf 1224996691971784712) (lf 963877532305375248) (lf 1098981670956531768) (lf 1224996691971784712)) (node (lf 1107989974220161174) (lf 1008885489690476560) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9076798002144061571222) (lf 963870381587464246) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17181868248) (lf 9002893888271801679880) (lf 17181868248) (lf 17181868248))) (node (node (lf 31338296188937) (lf 963877534318641198) (lf 945863680867319876) (lf 31338296188937)) (node (lf 1581121) (lf 1008918473160097816) (lf 1581121) (lf 1581121)) (node (lf 105181121531399715726983244) (lf 8265105225299742343240) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 3326211) (lf 8117414146134136815628) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335435) (lf 3293511) (lf 8117540251321749930004) (lf 1335435)) (node (lf 11745419399) (lf 1080976073842098252) (lf 11745419399) (lf 11745419399)) (node (lf 99740291233317385855918146) (lf 1008926169741606940) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1621357445551800420) (lf 882810541734133802) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 13624270987) (lf 3375473) (lf 111062083518506) (lf 13624270987)) (node (lf 100617462112403) (lf 8855220860888101011472) (lf 100617462112403) (lf 100617462112403)) (node (lf 63228026216531) (lf 8855301945472603127860) (lf 63228026216531) (lf 63228026216531)) (node (lf 140753663541484) (lf 6567671468958578475016) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 12013707411) (lf 13086916632) (lf 852024) (lf 12013707411)) (node (lf 103916399648923) (lf 864786790262095896) (lf 103916399648923) (lf 103916399648923)) (node (lf 12691792317210438565912) (lf 918836586887086138) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 68726792364093) (lf 7969939270536971042824) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698111123) (lf 981891933230809140) (lf 134153707094086) (lf 14698111123)) (node (lf 1663171) (lf 123153624596504) (lf 1663171) (lf 1663171)) (node (lf 1827035) (lf 8855446073854818779212) (lf 1827035) (lf 1827035)) (node (lf 3408153) (lf 9002902897670079692812) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9463472261) (lf 3162451) (lf 7231970444888118886438) (lf 9463472261)) (node (lf 837765199679471754) (lf 123158389325908) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51132458688581) (lf 7084387489496965791790) (lf 51132458688581) (lf 51132458688581)) (node (lf 16846250155) (lf 1062954527366152242) (lf 16846250155) (lf 16846250155))) (node (node (lf 112709673787531) (lf 3391869) (lf 1062947375842525234) (lf 112709673787531)) (node (lf 3557187605) (lf 837748703850086416) (lf 3557187605) (lf 3557187605)) (node (lf 51132995625029) (lf 8265069185507607035956) (lf 51132995625029) (lf 51132995625029)) (node (lf 9224480056519836713138) (lf 8707529810309797806088) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46732801155093) (lf 105564055535644) (lf 8117450201319434911804) (lf 46732801155093)) (node (lf 68723839311931) (lf 1080962874132037656) (lf 68723839311931) (lf 68723839311931)) (node (lf 121510733439131) (lf 8265060184905422045248) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105595) (lf 8707529812508821061644) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736230924) (lf 1008913531129298998) (lf 120960775323736) (lf 85837127663781805736230924)) (node (lf 1026930679425286276) (lf 927840484519739420) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 843877) (lf 123153624596564) (lf 843877) (lf 843877)) (node (lf 3178789) (lf 7231871355800711905300) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355786375) (lf 3277145) (lf 120957419880486) (lf 13355786375)) (node (lf 1433647) (lf 1080987066810892384) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 8855337970971087274030) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080994218402152652) (lf 107764958167108) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 5301985295) (lf 878297594512916496) (lf 118759201898546) (lf 5301985295)) (node (lf 134152566751380) (lf 918813494458548240) (lf 134152566751380) (lf 134152566751380)) (node (lf 102762089264516544363790356) (lf 7379562420672666271798) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023667) (lf 945830694041878536) (lf 2023667) (lf 2023667))) (node (node (lf 3691192343) (lf 131952334995484) (lf 8707854098070271393852) (lf 3691192343)) (node (lf 8389107741) (lf 963875879145439256) (lf 8389107741) (lf 8389107741)) (node (lf 53332555816989) (lf 1080969472007602240) (lf 53332555816989) (lf 53332555816989)) (node (lf 8657969249) (lf 801717703244398604) (lf 8657969249) (lf 8657969249))) (node (node (lf 1269903) (lf 1080971125435793466) (lf 9003074072938827055186) (lf 1269903)) (node (lf 118211393151111) (lf 900825483422728220) (lf 118211393151111) (lf 118211393151111)) (node (lf 1925315) (lf 9127583752) (lf 1925315) (lf 1925315)) (node (lf 3506479) (lf 882786895388934164) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 155659) (lf 3522881) (lf 7969903248337021779988) (lf 155659)) (node (lf 15101075617) (lf 927851485340483656) (lf 15101075617) (lf 15101075617)) (node (lf 110514274869385) (lf 1080976068271767580) (lf 110514274869385) (lf 110514274869385)) (node (lf 1892455) (lf 860280997248581652) (lf 1892455) (lf 1892455))) (node (node (lf 9731907717) (lf 3195235) (lf 8117414162626811232298) (lf 9731907717)) (node (lf 1974447) (lf 900799095143366672) (lf 1974447) (lf 1974447)) (node (lf 131405532684431) (lf 819754093865517108) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911023) (lf 1564776) (lf 16040911023) (lf 16040911023))) (node (node (lf 88520417976457) (lf 1008913528579162128) (lf 972885277557686328) (lf 88520417976457)) (node (lf 31339772813337) (lf 105557411463192) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287348821) (lf 8855446061760190873654) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389615675) (lf 8117459179931387346952) (lf 8389615675) (lf 8389615675))) (node (node (lf 84628054252200188107210772) (lf 1008913530592428078) (lf 9002983993249698086980) (lf 84628054252200188107210772)) (node (lf 11806492703664705601568) (lf 117653516222488) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 123709890977997) (lf 981894678251782216) (lf 123709890977997) (lf 123709890977997)) (node (lf 3326217) (lf 7453367388276404027404) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3244363) (lf 9003001981259928535060) (lf 7158066364012550996100)) (node (lf 15503515783) (lf 981897979403911246) (lf 15503515783) (lf 15503515783)) (node (lf 99740291233317385788735498) (lf 123153624596508) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1621357445551784008) (lf 11409285162) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 7453250302387237781643) (lf 3506545) (lf 11409358890) (lf 7453250302387237781643)) (node (lf 102816619585683) (lf 7527082309176361648144) (lf 102816619585683) (lf 102816619585683)) (node (lf 102158438020455122562727954) (lf 900818887158333492) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679251) (lf 76974940848136) (lf 7852679251) (lf 7852679251))) (node (node (lf 12013756563) (lf 123158389325848) (lf 990907372917112888) (lf 12013756563)) (node (lf 138001394393243) (lf 95663149137944) (lf 138001394393243) (lf 138001394393243)) (node (lf 15101272279) (lf 8855419042361449857082) (lf 15101272279) (lf 15101272279)) (node (lf 114852675792889672121417788) (lf 8707854069482969071624) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 981886983751221386) (lf 98966986260532) (lf 1062958370959196230) (lf 981886983751221386)) (node (lf 55531042054213) (lf 864786790262095900) (lf 55531042054213) (lf 55531042054213)) (node (lf 12987084341976450695256) (lf 981897974504915022) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3375389) (lf 120955675049996) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221601413) (lf 3293523) (lf 8117414160427787976742) (lf 13221601413)) (node (lf 8633913991695749628042) (lf 10939760724) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132458688525) (lf 8043618181331607306286) (lf 51132458688525) (lf 51132458688525)) (node (lf 68727060930667) (lf 12818645048) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 918813498284261508) (lf 3506557) (lf 7748479285549995622450) (lf 918813498284261508)) (node (lf 3825639445) (lf 8043645186436697161744) (lf 3825639445) (lf 3825639445)) (node (lf 46734814781461) (lf 981883680853753908) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936101522781798452) (lf 6567806576947399835656) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 83418980840616371656237074) (lf 112161125400604) (lf 891816087292264508) (lf 83418980840616371656237074)) (node (lf 4094124061) (lf 100061195714584) (lf 4094124061) (lf 4094124061)) (node (lf 138003407855819) (lf 8265069192104676802624) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056439) (lf 7969741114352389636108) (lf 2056439) (lf 2056439))) (node (node (lf 778273) (lf 107214598537270) (lf 14764802140) (lf 778273)) (node (lf 56630687948871) (lf 1080962874132037660) (lf 56630687948871) (lf 56630687948871)) (node (lf 942187) (lf 8855446081551400173658) (lf 942187) (lf 942187)) (node (lf 3309861) (lf 6567806583544469602324) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355901063) (lf 3473755) (lf 9002956955159259398182) (lf 13355901063)) (node (lf 11142328850567594852390) (lf 131954482577520) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 130306960629957) (lf 918829989817319470) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307833233612) (lf 13288333382) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 11745222795) (lf 837759150552727568) (lf 134152364916786) (lf 11745222795)) (node (lf 31339772796967) (lf 918813497142902800) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106587207) (lf 8855301946572114755638) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880279) (lf 1098953083654176776) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642899) (lf 878300895061114926) (lf 7969885260326791331908) (lf 14429642899)) (node (lf 105565801365684) (lf 918844280247222296) (lf 105565801365684) (lf 105565801365684)) (node (lf 51133398229021) (lf 8265060189303468556360) (lf 51133398229021) (lf 51133398229021)) (node (lf 2105569) (lf 801717706465624076) (lf 2105569) (lf 2105569))) (node (node (lf 1564823) (lf 918841539252813888) (lf 1564823) (lf 1564823)) (node (lf 8486430125394151096454) (lf 963875879145439260) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8929278100447367282850) (lf 1062954524547579912) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309875) (lf 990873288056438804) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 120956211920916) (lf 1204357)) (node (lf 1466531) (lf 981894683016511560) (lf 1466531) (lf 1466531)) (node (lf 972888033719779464) (lf 1008919572671741980) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7986798631) (lf 12819005460) (lf 7986798631) (lf 7986798631))) (node (node (lf 1138699) (lf 3342691) (lf 107763548586026) (lf 1138699)) (node (lf 1974417) (lf 1080943082922541072) (lf 1974417) (lf 1974417)) (node (lf 1071978770998018190) (lf 837768495059386420) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129856946281) (lf 16376127604) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 720655664502898824) (lf 107212048400400) (lf 13288128568) (lf 720655664502898824)) (node (lf 1405154423445291032) (lf 5637373976) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 53332287348761) (lf 8855301948771138011194) (lf 53332287348761) (lf 53332287348761)) (node (lf 16846250203) (lf 7748542312855034740744) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269787) (lf 107214061666350) (lf 1062957271447568452) (lf 1269787)) (node (lf 1153027620231151776) (lf 8322187288) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 123160135155916) (lf 927853679062138956) (lf 123160135155916) (lf 123160135155916)) (node (lf 3440913) (lf 882782499758440460) (lf 3440913) (lf 3440913)))) (node (node (node (lf 73733) (lf 3391821) (lf 7231889380094826070054) (lf 73733)) (node (lf 1400875) (lf 1080977171206242382) (lf 1400875) (lf 1400875)) (node (lf 120410282221707) (lf 7527082325669036064814) (lf 120410282221707) (lf 120410282221707)) (node (lf 7181262891) (lf 1098983323848310826) (lf 7181262891) (lf 7181262891))) (node (node (lf 42333143932939) (lf 3277173) (lf 8707836073776157229098) (lf 42333143932939)) (node (lf 8929061901273753084066) (lf 810727106085814288) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 981902380672499858) (lf 900818889842688052) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846332147) (lf 8707493781512778776584) (lf 16846332147) (lf 16846332147))) (node (node (lf 1220629) (lf 95668450738204) (lf 1062968266563715128) (lf 1220629)) (node (lf 9224227824150620029098) (lf 95665833492504) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1794139) (lf 7896107289032050409536) (lf 1794139) (lf 1794139)) (node (lf 1056887) (lf 666609714423037964) (lf 1056887) (lf 1056887))) (node (node (lf 51129237020685) (lf 864791194952532022) (lf 13556842570) (lf 51129237020685)) (node (lf 97926681079912863791333380) (lf 1008901980485435420) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12987084341976450662432) (lf 1008919574550937678) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3490077) (lf 8117513225325939146764) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1006706695) (lf 3424597) (lf 7969876236634862157862) (lf 1006706695)) (node (lf 4093992973) (lf 1080981571400237142) (lf 4093992973) (lf 4093992973)) (node (lf 59928551661581) (lf 7379562416274619760686) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930661) (lf 12819333180) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1171471) (lf 3506559) (lf 107764085456946) (lf 1171471)) (node (lf 7852236853) (lf 7527172381168909221904) (lf 7852236853) (lf 7852236853)) (node (lf 51133264076821) (lf 8855401024664405458996) (lf 51133264076821) (lf 51133264076821)) (node (lf 13724936101521842143284) (lf 7453250292487068925960) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 98966046916740) (lf 113262784528412) (lf 129754989428796) (lf 98966046916740)) (node (lf 35738221977629) (lf 864793387331960856) (lf 35738221977629) (lf 35738221977629)) (node (lf 8191345281055680184474) (lf 1008911876090396736) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023615) (lf 6936741460621285212172) (lf 2023615) (lf 2023615))) (node (node (lf 516111) (lf 927843788759089210) (lf 16375513192) (lf 516111)) (node (lf 98531217821732469624815622) (lf 100061195714588) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990885) (lf 860264503768612872) (lf 1990885) (lf 1990885)) (node (lf 3309863) (lf 7305712375291212873748) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13745036271623) (lf 3244381) (lf 6936777505910978658346) (lf 13745036271623)) (node (lf 11745452199) (lf 864770297587499024) (lf 11745452199) (lf 11745452199)) (node (lf 1062970472097464516) (lf 1008901980485746734) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584211047) (lf 1098987173548294214) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892968591) (lf 900809545336029200) (lf 8707836078174203740210) (lf 13892968591)) (node (lf 65424633159703) (lf 981863889644453904) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441748167) (lf 900819986669961270) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577650871) (lf 7969840191345168711688) (lf 16577650871) (lf 16577650871))) (node (node (lf 963870385950048390) (lf 878304193596047406) (lf 115461874925636) (lf 963870385950048390)) (node (lf 532543) (lf 981894675969933336) (lf 532543) (lf 532543)) (node (lf 53332555767837) (lf 8265069196502723313736) (lf 53332555767837) (lf 53332555767837)) (node (lf 3162371) (lf 9395699724) (lf 3162371) (lf 3162371))) (node (node (lf 2214830105) (lf 107215269298240) (lf 2214830105) (lf 2214830105)) (node (lf 48933166964805) (lf 918844280247222300) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047258181) (lf 860285394758287372) (lf 7047258181) (lf 7047258181)) (node (lf 3211577) (lf 7453367392674450538516) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 7969939277134040809492) (lf 1204359)) (node (lf 1324114369164197927) (lf 109959484866627) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1663051) (lf 123151745450012) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 12819152934) (lf 16577781959) (lf 16577781959))) (node (node (lf 10403029131) (lf 3309929) (lf 9002893906963499352106) (lf 10403029131)) (node (lf 32439150206995) (lf 7379481334988652527632) (lf 32439150206995) (lf 32439150206995)) (node (lf 47834460741651) (lf 864790090139303988) (lf 47834460741651) (lf 47834460741651)) (node (lf 1657395039200723048) (lf 1099008064269221996) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 3422773267) (lf 107214061027352) (lf 13556596792) (lf 3422773267)) (node (lf 94905178124558541550665770) (lf 131948911755288) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 48933972287513) (lf 8855337977568157040698) (lf 48933972287513) (lf 48933972287513)) (node (lf 68727732084845) (lf 120955406614536) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6107144219) (lf 900827139937992756) (lf 118760544075846) (lf 6107144219)) (node (lf 614467) (lf 1008926169741606936) (lf 614467) (lf 614467)) (node (lf 778331) (lf 1080976068271833164) (lf 778331) (lf 778331)) (node (lf 3178773) (lf 7748524300655548481548) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630618117) (lf 3440975) (lf 97867675353126) (lf 4630618117)) (node (lf 102816082649227) (lf 117660831105108) (lf 102816082649227) (lf 102816082649227)) (node (lf 8634004080183119200394) (lf 810743598760230958) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726059) (lf 891817741525762098) (lf 15906726059) (lf 15906726059))) (node (node (lf 5167521805) (lf 3449251) (lf 846774590507515954) (lf 5167521805)) (node (lf 1482805) (lf 7379535378184181071888) (lf 1482805) (lf 1482805)) (node (lf 51133264076883) (lf 8265060178308352278580) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577880243) (lf 7453151213295266594824) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944596496389) (lf 100066497314844) (lf 1099008059235991608) (lf 15944596496389)) (node (lf 1548349) (lf 98961684070424) (lf 1548349) (lf 1548349)) (node (lf 104576584825608357357961242) (lf 900825486912454720) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007727) (lf 81373255860236) (lf 1007727) (lf 1007727))) (node (node (lf 85837127537679366701088780) (lf 107214598209590) (lf 120960372670546) (lf 85837127537679366701088780)) (node (lf 112713432342661) (lf 837768490630152220) (lf 112713432342661) (lf 112713432342661)) (node (lf 1013431976714764448) (lf 1008926169741606996) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3440927) (lf 8707836057283482812428) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4765048839) (lf 3473751) (lf 7969885243834116915238) (lf 4765048839)) (node (lf 892989) (lf 1080983768276009050) (lf 892989) (lf 892989)) (node (lf 100344827939107644646129676) (lf 864786794288775214) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8389501005) (lf 891820491177246788) (lf 8389501005) (lf 8389501005))) (node (node (lf 5301739535) (lf 107212047581200) (lf 7969885250431186681906) (lf 5301739535)) (node (lf 134702322573461) (lf 8043681215233716191248) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327672045637) (lf 8855446060660679245876) (lf 64327672045637) (lf 64327672045637)) (node (lf 2023543) (lf 97865662087176) (lf 2023543) (lf 2023543))) (node (node (lf 98966046916740) (lf 119857706909724) (lf 8117540273311982485564) (lf 98966046916740)) (node (lf 68723839311901) (lf 900825483422728216) (lf 68723839311901) (lf 68723839311901)) (node (lf 1810525) (lf 963875881695756352) (lf 1810525) (lf 1810525)) (node (lf 2105473) (lf 7969759128750899150860) (lf 2105473) (lf 2105473))) (node (node (lf 1319063) (lf 981886984287633466) (lf 990907373722501202) (lf 1319063)) (node (lf 113812943986823) (lf 918836583665713180) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990887) (lf 882810539452432392) (lf 1990887) (lf 1990887)) (node (lf 3359023) (lf 8117369114535909539860) (lf 3359023) (lf 3359023)))) (node (node (node (lf 40133852274697) (lf 3375457) (lf 846770192461004842) (lf 40133852274697)) (node (lf 16040452263) (lf 79170474541072) (lf 16040452263) (lf 16040452263)) (node (lf 8707854107422429315212) (lf 963865986091106350) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449731119) (lf 1098989372571549770) (lf 7449731119) (lf 7449731119))) (node (node (lf 10035172900632860393480) (lf 927831143100301328) (lf 945859281344233528) (lf 10035172900632860393480)) (node (lf 135801968418983) (lf 8265105194513416765456) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311441649815) (lf 918834385179476022) (lf 119311441649815) (lf 119311441649815)) (node (lf 17181884660) (lf 107761266884616) (lf 17181884660) (lf 17181884660))) (node (node (lf 31338296188949) (lf 927848737299611694) (lf 129755526299716) (lf 31338296188949)) (node (lf 1581247) (lf 927853678659469336) (lf 1581247) (lf 1581247)) (node (lf 68725718556749) (lf 981894675970031688) (lf 68725718556749) (lf 68725718556749)) (node (lf 3227907) (lf 1098955282677432332) (lf 3227907) (lf 3227907))) (node (node (lf 2214797329) (lf 1008911880586788928) (lf 2214797329) (lf 2214797329)) (node (lf 48933166964745) (lf 1008916274136809500) (lf 48933166964745) (lf 48933166964745)) (node (lf 893029) (lf 891817738975625228) (lf 893029) (lf 893029)) (node (lf 3473723) (lf 8117450179329202356244) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 155653) (lf 3440961) (lf 7748524305053594992660) (lf 155653)) (node (lf 6510092321) (lf 107215269625920) (lf 6510092321) (lf 6510092321)) (node (lf 57730333745161) (lf 963882476215304220) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676933) (lf 105012756545548) (lf 15906676933) (lf 15906676933))) (node (node (lf 9740205143287027277828) (lf 3514795) (lf 7453331375972059414570) (lf 9740205143287027277828)) (node (lf 8781505959233624260750) (lf 783705503086903312) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405532717255) (lf 7084369478396991160372) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943823) (lf 14496292952) (lf 16040943823) (lf 16040943823))) (node (node (lf 1224996691971768328) (lf 981874338628845584) (lf 891820483057057848) (lf 1224996691971768328)) (node (lf 1107989974220062870) (lf 1080943083728535568) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798002144061472918) (lf 1008906378532257846) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056315) (lf 7453376393276635529224) (lf 2056315) (lf 2056315))) (node (node (lf 48932092846089) (lf 981880387217866798) (lf 9002956971651933814852) (lf 48932092846089)) (node (lf 11806208975238779568160) (lf 1080976068271767576) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 105180088500219139439820828) (lf 8855401035659521736776) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3178761) (lf 8707709956493916209164) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3342663) (lf 8707836061681529323540) (lf 1597579)) (node (lf 15503581351) (lf 112163273277516) (lf 15503581351) (lf 15503581351)) (node (lf 99739700883462732043010058) (lf 1080983764853276700) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282160193960349040712) (lf 891817740988891178) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11476885643) (lf 3408241) (lf 115460130095146) (lf 11476885643)) (node (lf 133602945179827) (lf 783705508321542160) (lf 133602945179827) (lf 133602945179827)) (node (lf 63228026183699) (lf 864790092823658548) (lf 63228026183699) (lf 63228026183699)) (node (lf 1990771) (lf 6936606350433440595976) (lf 1990771) (lf 1990771))) (node (node (lf 14161191059) (lf 117658683621400) (lf 15838576696) (lf 14161191059)) (node (lf 138001394393267) (lf 900815587817930776) (lf 138001394393267) (lf 138001394393267)) (node (lf 12691792317210438467608) (lf 1008908577555513402) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 114852675792889672658419804) (lf 8117513223126915891208) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550627467) (lf 1008913530995081268) (lf 7969939304621831503942) (lf 12550627467)) (node (lf 1728707) (lf 131949717749784) (lf 1728707) (lf 1728707)) (node (lf 1827031) (lf 1008918475039309900) (lf 1827031) (lf 1827031)) (node (lf 3424537) (lf 111060070252556) (lf 3424537) (lf 3424537)))) (node (node (node (lf 10000343173) (lf 3195219) (lf 103365233573926) (lf 10000343173)) (node (lf 1053944579064422562) (lf 131952334995540) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 59928551710789) (lf 7379535394676855488558) (lf 59928551710789) (lf 59928551710789)) (node (lf 15772246187) (lf 105015977410616) (lf 15772246187) (lf 15772246187))) (node (node (lf 112709673787525) (lf 3416479) (lf 1098976173398360114) (lf 112709673787525)) (node (lf 7852171315) (lf 7379562399781945344016) (lf 7852171315) (lf 7852171315)) (node (lf 64327672045651) (lf 8855364995867386429492) (lf 64327672045651) (lf 64327672045651)) (node (lf 2007157) (lf 9002677715489687502856) (lf 2007157) (lf 2007157))) (node (node (lf 29139004465157) (lf 107215269134364) (lf 882808888037507132) (lf 29139004465157)) (node (lf 4094124085) (lf 98964368424984) (lf 4094124085) (lf 4094124085)) (node (lf 138003542139083) (lf 8855355995265201438784) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105591) (lf 6272640659568023879692) (lf 2105591) (lf 2105591))) (node (node (lf 270363) (lf 1080963977066709046) (lf 14496366680) (lf 270363)) (node (lf 1026932878448541828) (lf 98961684070428) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 942181) (lf 131949717749844) (lf 942181) (lf 942181)) (node (lf 3195173) (lf 91269397528596) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208351879) (lf 3293529) (lf 11140923430) (lf 11208351879)) (node (lf 25841409253391) (lf 1080987068958376032) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960629963) (lf 900815591307804718) (lf 130306960629963) (lf 130306960629963)) (node (lf 131957302051044) (lf 1062957277017636932) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 9731956875) (lf 810737552788455440) (lf 120958225186866) (lf 9731956875)) (node (lf 1098981675319574676) (lf 7896125277042280857616) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 102762974726248130400632852) (lf 7527136373262611120182) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023655) (lf 972852292208754696) (lf 2023655) (lf 2023655))) (node (node (lf 5838675991) (lf 131954482479132) (lf 9003002003250161090620) (lf 5838675991)) (node (lf 106115557187765) (lf 1008911876090232856) (lf 106115557187765) (lf 106115557187765)) (node (lf 51133398294605) (lf 7600977402648716738632) (lf 51133398294605) (lf 51133398294605)) (node (lf 8657969217) (lf 6936777489418304241676) (lf 8657969217) (lf 8657969217))) (node (node (lf 1564827) (lf 102265521143866) (lf 9003002018643323879512) (lf 1564827)) (node (lf 127007486173319) (lf 918839882200645660) (lf 127007486173319) (lf 127007486173319)) (node (lf 1925283) (lf 945860934235734024) (lf 1925283) (lf 1925283)) (node (lf 3522863) (lf 9932570644) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 9518817189505810874372) (lf 3547567) (lf 8707773011286746021908) (lf 9518817189505810874372)) (node (lf 123158188531856) (lf 927851487487967304) (lf 123158188531856) (lf 123158188531856)) (node (lf 119310502125705) (lf 112158508154908) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986815079) (lf 860285395295158292) (lf 7986815079) (lf 7986815079))) (node (node (lf 13490004101) (lf 3228003) (lf 846770195413827626) (lf 13490004101)) (node (lf 16174817455) (lf 918813493921284112) (lf 16174817455) (lf 16174817455)) (node (lf 1071978770998051014) (lf 8264961099116549947444) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040714415) (lf 852063) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731940489) (lf 1080953530431176720) (lf 990899676335603768) (lf 9731940489)) (node (lf 35737953558553) (lf 109955994845208) (lf 35737953558553) (lf 35737953558553)) (node (lf 48934106603593) (lf 1008906380411404342) (lf 48934106603593) (lf 48934106603593)) (node (lf 8255135803) (lf 891787499989942280) (lf 8255135803) (lf 8255135803))) (node (node (lf 84628054252196339615170568) (lf 1080959579020197934) (lf 990899677141106756) (lf 84628054252196339615170568)) (node (lf 11806492703664705568800) (lf 119852807913496) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 123160135155916) (lf 8855446071655795523656) (lf 123160135155916) (lf 123160135155916)) (node (lf 3293453) (lf 107761535320076) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1089541) (lf 3260747) (lf 1098959680724336660) (lf 1089541)) (node (lf 8486322024707295297670) (lf 981897981551394894) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410416455883) (lf 131949717749788) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925227) (lf 945860936517435434) (lf 1925227) (lf 1925227))) (node (node (lf 1155085) (lf 3539313) (lf 129753781469226) (lf 1155085)) (node (lf 133603213631667) (lf 810727103401459728) (lf 133603213631667) (lf 133603213631667)) (node (lf 102158438020456222074355730) (lf 8043681235024925491252) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679219) (lf 7748263089678137262088) (lf 7852679219) (lf 7852679219))) (node (node (lf 14161240211) (lf 131954482479128) (lf 1062964968028782648) (lf 14161240211)) (node (lf 102816351084699) (lf 981880382318559256) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564384969) (lf 7527172407557188288576) (lf 14564384969) (lf 14564384969)) (node (lf 114852565098911132447113276) (lf 1062924286098735112) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15944730714125) (lf 107214464319540) (lf 115462277578826) (lf 15944730714125)) (node (lf 46734143692805) (lf 900815587817930780) (lf 46734143692805) (lf 46734143692805)) (node (lf 12986944728738600517664) (lf 1008919572671791182) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3391773) (lf 9396092940) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221666949) (lf 3342675) (lf 8707709970787567370278) (lf 13221666949)) (node (lf 499755) (lf 13087244372) (lf 499755) (lf 499755)) (node (lf 59928551710733) (lf 8264979110216524578862) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584194667) (lf 129755190755384) (lf 7584194667) (lf 7584194667))) (node (node (lf 112159850864778) (lf 3539325) (lf 8117414167024857743410) (lf 112159850864778)) (node (lf 7852204085) (lf 8265006115321614434320) (lf 7852204085) (lf 7852204085)) (node (lf 64327135158293) (lf 1008905279020630068) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724936101522781667380) (lf 765686707202113544) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 83418980840614172431630340) (lf 112155286855708) (lf 118759872987196) (lf 83418980840614172431630340)) (node (lf 8389107771) (lf 963870381587218456) (lf 8389107771) (lf 8389107771)) (node (lf 138003407855771) (lf 927847084676726848) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056431) (lf 8707610877302113878028) (lf 2056431) (lf 2056431))) (node (node (lf 221207) (lf 864793393975787578) (lf 129757136912476) (lf 221207)) (node (lf 98531217821735768226848834) (lf 98964368424988) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13060808272824844976194) (lf 1008926171620704346) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3326245) (lf 93468420816916) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13356032135) (lf 3490139) (lf 972868785957175334) (lf 13356032135)) (node (lf 11142328850567594852366) (lf 79166716444688) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121509793800333) (lf 927837186387722286) (lf 121509793800333) (lf 121509793800333)) (node (lf 131957302001868) (lf 945864786217418822) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 13892706443) (lf 878304191582781456) (lf 7969939293626715226162) (lf 13892706443)) (node (lf 31339772796951) (lf 927820693713305616) (lf 31339772796951) (lf 31339772796951)) (node (lf 103366625961301253300994070) (lf 864791192335286326) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880247) (lf 7231970428395444469768) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159239) (lf 819750800632234030) (lf 8707755023276515573828) (lf 12282159239)) (node (lf 12886450362) (lf 927851479636181016) (lf 12886450362) (lf 12886450362)) (node (lf 68725718605853) (lf 8855355999663247949896) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105537) (lf 8707664920497642422284) (lf 2105537) (lf 2105537))) (node (node (lf 1564815) (lf 927847087293972544) (lf 1564815) (lf 1564815)) (node (lf 8486466154191170060422) (lf 1008911876090232860) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876069) (lf 1098983321566609416) (lf 1876069) (lf 1876069)) (node (lf 3326259) (lf 1062930883168108564) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 9932963860) (lf 1335429)) (node (lf 160535408967684) (lf 1008916280780783688) (lf 160535408967684) (lf 160535408967684)) (node (lf 110514207752328) (lf 113258019799068) (lf 110514207752328) (lf 110514207752328)) (node (lf 6912794663) (lf 9932890132) (lf 6912794663) (lf 6912794663))) (node (node (lf 5033271307) (lf 3178857) (lf 7969876238833885413418) (lf 5033271307)) (node (lf 131954281660560) (lf 79173158928400) (lf 131954281660560) (lf 131954281660560)) (node (lf 8781650092016033906830) (lf 7379562419573154644020) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 70926084186217) (lf 16375513183) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1204243) (lf 10938974232) (lf 945864778902454328) (lf 1204243)) (node (lf 1405158271937314840) (lf 117653515763736) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 48934106505241) (lf 864793391358541882) (lf 48934106505241) (lf 48934106505241)) (node (lf 16846250171) (lf 8117477194329896861704) (lf 16846250171) (lf 16846250171))) (node (node (lf 1946378259) (lf 878301994975412276) (lf 1098986069003403332) (lf 1946378259)) (node (lf 1597507) (lf 1008923970718318616) (lf 1597507) (lf 1597507)) (node (lf 14832845004) (lf 963882476215369804) (lf 14832845004) (lf 14832845004)) (node (lf 3457297) (lf 8707745985290935238668) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630585349) (lf 3490125) (lf 7305676356389798494246) (lf 4630585349)) (node (lf 3959808043) (lf 1080977173353726030) (lf 3959808043) (lf 3959808043)) (node (lf 129207314800843) (lf 810743596075876398) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040960235) (lf 105015306289202) (lf 16040960235) (lf 16040960235))) (node (node (lf 15944059559941) (lf 3309941) (lf 8707854088174666743850) (lf 15944059559941)) (node (lf 8929043885775664726162) (lf 7379517363785671557136) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1089988771729391762) (lf 918833285667848244) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662547) (lf 6272559592575707807752) (lf 16443662547) (lf 16443662547))) (node (node (lf 15944596496403) (lf 107214061027356) (lf 1098997064119550008) (lf 15944596496403)) (node (lf 9224227824150620029082) (lf 864790088797028376) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398278219) (lf 8043681241621995257920) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056879) (lf 7231790286609372577804) (lf 1056879) (lf 1056879))) (node (node (lf 51131384569877) (lf 878307492667850806) (lf 129755928952906) (lf 51131384569877)) (node (lf 97926681115941660810297348) (lf 1080959575597105180) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 141302345474265) (lf 1008923970718318676) (lf 141302345474265) (lf 141302345474265)) (node (lf 3522845) (lf 945832894541742092) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3359063) (lf 8117450189224807006246) (lf 2617319431)) (node (lf 7315365931) (lf 117660831416406) (lf 7315365931) (lf 7315365931)) (node (lf 59929625468941) (lf 7527136368864564609070) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727060930637) (lf 12617244732) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1140973579) (lf 3539327) (lf 7969876243231931924530) (lf 1140973579)) (node (lf 7852171285) (lf 7600959357463881646096) (lf 7852171285) (lf 7852171285)) (node (lf 64327403610181) (lf 8265123228703135580212) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662517) (lf 93467615510536) (lf 16443662517) (lf 16443662517))) (node (node (lf 10000416900) (lf 10939432988) (lf 134153036005436) (lf 10000416900)) (node (lf 68723839311925) (lf 918836583665713176) (lf 68723839311925) (lf 68723839311925)) (node (lf 9224371956933029675162) (lf 1080969471202066496) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1958111) (lf 7231889365801174908940) (lf 1958111) (lf 1958111))) (node (node (lf 778255) (lf 927848738104918074) (lf 134156257230956) (lf 778255)) (node (lf 98531217821735768159698950) (lf 100063880069148) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876163) (lf 860268901815189512) (lf 1876163) (lf 1876163)) (node (lf 3162411) (lf 97866467393556) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40133852209159) (lf 3277149) (lf 7231925411090868355114) (lf 40133852209159)) (node (lf 11745452175) (lf 900799095143333904) (lf 11745452175) (lf 11745452175)) (node (lf 990904631520952460) (lf 1080959575597416494) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584211023) (lf 13556768842) (lf 7584211023) (lf 7584211023))) (node (node (lf 7600842263877932630150) (lf 900827137522073616) (lf 1062947375842918450) (lf 7600842263877932630150)) (node (lf 93696104730989123407855638) (lf 1008885487811330064) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415315) (lf 7896107283534492270646) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577896665) (lf 846751503716155400) (lf 16577896665) (lf 16577896665))) (node (node (lf 31337759301653) (lf 864786796906020910) (lf 118760409858116) (lf 31337759301653)) (node (lf 516155) (lf 1008916274136809496) (lf 516155) (lf 516155)) (node (lf 68725987057741) (lf 8855365006862502707272) (lf 68725987057741) (lf 68725987057741)) (node (lf 3187075) (lf 945832893065134092) (lf 3187075) (lf 3187075))) (node (node (lf 2214830097) (lf 963877535526600768) (lf 2214830097) (lf 2214830097)) (node (lf 57729259987013) (lf 927851479636181020) (lf 57729259987013) (lf 57729259987013)) (node (lf 860261) (lf 105012756152332) (lf 860261) (lf 860261)) (node (lf 3277113) (lf 107762072190996) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 8117513229723985657876) (lf 1335431)) (node (lf 1324114368627269638) (lf 109964250021960) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 50033081294923) (lf 131948912214044) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577781927) (lf 11140849702) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476770955) (lf 3342697) (lf 108863060230186) (lf 11476770955)) (node (lf 11289920813158069854226) (lf 7527055287578597376016) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 63228026200147) (lf 7896071253637961613364) (lf 63228026200147) (lf 63228026200147)) (node (lf 1657395039200706664) (lf 5460866824533992112136) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5570453523) (lf 107215269134360) (lf 14093533240) (lf 5570453523)) (node (lf 94905178124558541550665754) (lf 8321728536) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332287234073) (lf 900822188377571386) (lf 53332287234073) (lf 53332287234073)) (node (lf 70926889558109) (lf 9127657480) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 3959644171) (lf 927848737702264884) (lf 120959567364166) (lf 3959644171)) (node (lf 680003) (lf 1080983764853276696) (lf 680003) (lf 680003)) (node (lf 778327) (lf 112158508220492) (lf 778327) (lf 778327)) (node (lf 3277077) (lf 7969885229540465754124) (lf 3277077) (lf 3277077)))) (node (node (node (lf 172037) (lf 3457359) (lf 846767993437749286) (lf 172037)) (node (lf 129205167055019) (lf 119857706909780) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634058123378647646346) (lf 7527091332868290822190) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943819) (lf 12819251250) (lf 16040943819) (lf 16040943819))) (node (node (lf 1946263557) (lf 3187075) (lf 11945836594) (lf 1946263557)) (node (lf 3825639475) (lf 7527109330774125920272) (lf 3825639475) (lf 3825639475)) (node (lf 48933972369477) (lf 8855355988668131672116) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846315731) (lf 81372987424776) (lf 16846315731) (lf 16846315731))) (node (node (lf 29139004497941) (lf 107214597963804) (lf 7305793462074738245692) (lf 29139004497941)) (node (lf 35738222026805) (lf 963869282075574296) (lf 35738222026805) (lf 35738222026805)) (node (lf 104576584825608357357895706) (lf 918839882737614912) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 974959) (lf 7748299120674179547148) (lf 974959) (lf 974959))) (node (node (lf 85837127663781805736280084) (lf 963877534855512118) (lf 14093713490) (lf 85837127663781805736280084)) (node (lf 1026932878649893058) (lf 864790088797028380) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9445746397716005191840) (lf 1080983764853276756) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3473695) (lf 9003001976861882023948) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9597689991) (lf 3490135) (lf 111061815083046) (lf 9597689991)) (node (lf 892941) (lf 1080983770423492698) (lf 892941) (lf 892941)) (node (lf 12249124504285601103884) (lf 7527172397661583638574) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 110016824881924623630630988) (lf 13153894463) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5301723147) (lf 89619861569552) (lf 8707755013380910923826) (lf 5301723147)) (node (lf 134702859460757) (lf 8265042144118633463824) (lf 134702859460757) (lf 134702859460757)) (node (lf 51132995510293) (lf 1008905280899776564) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986896983) (lf 7969795155348894924808) (lf 7986896983) (lf 7986896983))) (node (node (lf 12080816260) (lf 119859854393372) (lf 972880880585080892) (lf 12080816260)) (node (lf 4094074909) (lf 918839882200645656) (lf 4094074909) (lf 4094074909)) (node (lf 53332555817045) (lf 8265123235300205346880) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658067569) (lf 8117333081340843999244) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319055) (lf 1008908582051905594) (lf 9003002015344788996178) (lf 1319055)) (node (lf 127008023060679) (lf 102260219002908) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892547) (lf 891817738707189768) (lf 1892547) (lf 1892547)) (node (lf 3408175) (lf 801722104512135188) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9739988966106397196292) (lf 3408225) (lf 11408965674) (lf 9739988966106397196292)) (node (lf 16040452239) (lf 981863889643962384) (lf 16040452239) (lf 16040452239)) (node (lf 1062970472097415308) (lf 8855446057362144362542) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16175194347) (lf 14094426194) (lf 16175194347) (lf 16175194347))) (node (node (lf 10035172900632860393480) (lf 927848735286345744) (lf 972880879511109688) (lf 10035172900632860393480)) (node (lf 135801968320663) (lf 8265123208911926280208) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116164807) (lf 7896125297933001785398) (lf 135804116164807) (lf 135804116164807)) (node (lf 140753999134936) (lf 7748515291257270468616) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 31337759285257) (lf 95668451049518) (lf 134153572876356) (lf 31337759285257)) (node (lf 1564859) (lf 112155823800344) (lf 1564859) (lf 1564859)) (node (lf 51132995575837) (lf 1008916274136907848) (lf 51132995575837) (lf 51132995575837)) (node (lf 3285391) (lf 7231970430594467725324) (lf 3285391) (lf 3285391))) (node (node (lf 4362346521) (lf 1008913531800387648) (lf 4362346521) (lf 4362346521)) (node (lf 57729259986953) (lf 1080973869248479260) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564549) (lf 909832137485139980) (lf 7852564549) (lf 7852564549)) (node (lf 3506491) (lf 882786897804951572) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 90119) (lf 3473729) (lf 8117459186528457113620) (lf 90119)) (node (lf 12953329809) (lf 918844286085726280) (lf 12953329809) (lf 12953329809)) (node (lf 12101460469257547055112) (lf 981896874993221660) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16443547845) (lf 1062954524816015372) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731907719) (lf 3539297) (lf 103365502009386) (lf 9731907719)) (node (lf 1581231) (lf 810727101253779472) (lf 1581231) (lf 1581231)) (node (lf 113813078204559) (lf 7379517383576880857140) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943791) (lf 14764728412) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956877) (lf 981891930814890000) (lf 13153894456) (lf 9731956877)) (node (lf 9076653868811560468630) (lf 95660598853656) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 1080963973643927606) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615731) (lf 108860778528776) (lf 8389615731) (lf 8389615731))) (node (node (lf 84626873552489231146975240) (lf 981891932828155950) (lf 8117540277710028996676) (lf 84626873552489231146975240)) (node (lf 11806492703664705601592) (lf 112158508154904) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 105181121531399715726917660) (lf 963880279742267464) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 3211529) (lf 9002857861673805905932) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3424585) (lf 9002983966861419020308) (lf 1335443)) (node (lf 12282290311) (lf 113262784577614) (lf 12282290311) (lf 12282290311)) (node (lf 99740291179273090748661770) (lf 119855089664028) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1621353597059760200) (lf 909832139498405930) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 13624369291) (lf 3457393) (lf 118758665027626) (lf 13624369291)) (node (lf 102816485367955) (lf 7084360451406527102992) (lf 102816485367955) (lf 102816485367955)) (node (lf 102158438020456222141603906) (lf 7527172400960118521908) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7986913395) (lf 7231754255613330292744) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013723795) (lf 117660831105048) (lf 16375513144) (lf 12013723795)) (node (lf 103916399583387) (lf 918829986595848216) (lf 103916399583387) (lf 103916399583387)) (node (lf 12691792317210304249880) (lf 1080966172667183162) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 114852675792889672658419772) (lf 8707809033486695284744) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698111115) (lf 1080962877555081268) (lf 8707809067571555745862) (lf 14698111115)) (node (lf 1613893) (lf 810743593928343580) (lf 1613893) (lf 1613893)) (node (lf 1827023) (lf 1080976069077368908) (lf 1827023) (lf 1827023)) (node (lf 3473689) (lf 115458116829196) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13221568645) (lf 3227987) (lf 7748479278952925855782) (lf 13221568645)) (node (lf 1053937981793255562) (lf 131948912214083) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 42336231399437) (lf 7527109347266800336942) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 1564728) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 79174300680324) (lf 3441021) (lf 7231970451485188653106) (lf 79174300680324)) (node (lf 64324987412501) (lf 7527136352371890192400) (lf 64324987412501) (lf 64324987412501)) (node (lf 51132995624981) (lf 927840487606960180) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727329169461) (lf 6272640657369000624136) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801187861) (lf 109962102112284) (lf 8707746011679214305340) (lf 46732801187861)) (node (lf 33539064504349) (lf 900819985864507416) (lf 33539064504349) (lf 33539064504349)) (node (lf 121510733373595) (lf 918839885421969472) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105583) (lf 6936723446222775697420) (lf 2105583) (lf 2105583))) (node (node (lf 270359) (lf 1080971125167358006) (lf 129756868477016) (lf 270359)) (node (lf 1630279) (lf 981883680853491740) (lf 1630279) (lf 1630279)) (node (lf 876647) (lf 8855446079352376918102) (lf 876647) (lf 876647)) (node (lf 3227941) (lf 7748380189865518874644) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355835527) (lf 3359067) (lf 129753513033766) (lf 13355835527)) (node (lf 61026049810471) (lf 123158389555296) (lf 61026049810471) (lf 61026049810471)) (node (lf 121509793849485) (lf 918829987132964910) (lf 121509793849485) (lf 121509793849485)) (node (lf 1080994218402152652) (lf 1098986074036666436) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9731956871) (lf 878300893047848976) (lf 11946229810) (lf 9731956871)) (node (lf 134153036538004) (lf 8043699229632225706000) (lf 134153036538004) (lf 134153036538004)) (node (lf 102762974708232082422267924) (lf 864791189650931766) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023639) (lf 990866690986672136) (lf 2023639) (lf 2023639))) (node (node (lf 5838921751) (lf 10939760668) (lf 1062952873401057340) (lf 5838921751)) (node (lf 105565801365684) (lf 1080969471201902616) (lf 105565801365684) (lf 105565801365684)) (node (lf 68725718605909) (lf 918844280784126024) (lf 68725718605909) (lf 68725718605909)) (node (lf 8657838145) (lf 97865930522636) (lf 8657838145) (lf 8657838145))) (node (node (lf 1826971) (lf 900825489529700416) (lf 1062968266563846232) (lf 1826971)) (node (lf 8486466157489772093634) (lf 927847081589604380) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990851) (lf 972882532000006152) (lf 1990851) (lf 1990851)) (node (lf 3162419) (lf 945837291111645204) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 115458653700116) (lf 1106053)) (node (lf 1368227) (lf 109964249694280) (lf 1368227) (lf 1368227)) (node (lf 119310502109321) (lf 113255335444508) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274567) (lf 891817739512496148) (lf 7047274567) (lf 7047274567))) (node (node (lf 13490069641) (lf 3260771) (lf 8707709972986590625834) (lf 13490069641)) (node (lf 1581201) (lf 79170474573840) (lf 1581201) (lf 1581201)) (node (lf 999912930287337614) (lf 8855256909476329340980) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8855513644349823500462) (lf 15839256684) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10805715085) (lf 1080971122617221136) (lf 107759119401016) (lf 10805715085)) (node (lf 35737953542169) (lf 112155286536216) (lf 35737953542169) (lf 35737953542169)) (node (lf 48934106603545) (lf 7379562422871689527354) (lf 48934106603545) (lf 48934106603545)) (node (lf 16846315739) (lf 8707754990291166740488) (lf 16846315739) (lf 16846315739))) (node (node (lf 84628054252200188107210760) (lf 1080971124630487086) (lf 8707854102468317904964) (lf 84628054252200188107210760)) (node (lf 12953559201) (lf 123151745450008) (lf 12953559201) (lf 12953559201)) (node (lf 123160135155916) (lf 1008916276016054344) (lf 123160135155916) (lf 123160135155916)) (node (lf 3375377) (lf 7969876222341210996748) (lf 3375377) (lf 3375377)))) (node (node (node (lf 872488965) (lf 3293515) (lf 9003074038853966594068) (lf 872488965)) (node (lf 1368201) (lf 1008919577168183374) (lf 1368201) (lf 1368201)) (node (lf 129206509478091) (lf 7084360467899201519662) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315742795) (lf 105014769811498) (lf 7315742795) (lf 7315742795))) (node (node (lf 15944059559947) (lf 3178869) (lf 134151828045866) (lf 15944059559947)) (node (lf 133603213598867) (lf 8264952072126085890064) (lf 133603213598867) (lf 133603213598867)) (node (lf 120410953375891) (lf 8265042163909842763828) (lf 120410953375891) (lf 120410953375891)) (node (lf 7718199347) (lf 7969624018563054534664) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161436819) (lf 10939760664) (lf 1098993765584617528) (lf 14161436819)) (node (lf 138001260109995) (lf 1008901980485435416) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272265) (lf 7600959383852160712768) (lf 15101272265) (lf 15101272265)) (node (lf 114852675792886373586534460) (lf 6272559594774731063308) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 51129237069837) (lf 837769597188259894) (lf 118760812511306) (lf 51129237069837)) (node (lf 97926681115943860034904130) (lf 918829986595848220) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 106390194929471084095537184) (lf 1080977167783460942) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3440925) (lf 129751768203276) (lf 3440925) (lf 3440925)))) (node (node (node (lf 882786900221427845) (lf 3375445) (lf 107763280150566) (lf 882786900221427845)) (node (lf 352269) (lf 981902379597906006) (lf 352269) (lf 352269)) (node (lf 59929625468997) (lf 8855274920576303972398) (lf 59929625468997) (lf 59929625468997)) (node (lf 68726792478797) (lf 134153237332024) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 112159649513604) (lf 3359103) (lf 8707709977384637136946) (lf 112159649513604)) (node (lf 64325255864341) (lf 8855301925681393827856) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133264076869) (lf 1080962874132299828) (lf 51133264076869) (lf 51133264076869)) (node (lf 13724904574675183108148) (lf 6936741458422261956616) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 83418980840616371454885892) (lf 112163272884252) (lf 120958896275516) (lf 83418980840616371454885892)) (node (lf 68723570860061) (lf 1008906378532012056) (lf 68723570860061) (lf 68723570860061)) (node (lf 138003407790235) (lf 963875879145603136) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056383) (lf 6567806579146423091212) (lf 2056383) (lf 2056383))) (node (node (lf 221199) (lf 878307492936286266) (lf 134155183489116) (lf 221199)) (node (lf 98530627489893313900199942) (lf 864791188308672540) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892581) (lf 1080983765658763354) (lf 1892581) (lf 1892581)) (node (lf 3162407) (lf 8707628896098669903892) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7305658333200028598407) (lf 3539291) (lf 8707836071577133973542) (lf 7305658333200028598407)) (node (lf 11142328850567594819598) (lf 783705503086870544) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 130305886822541) (lf 963865983540953134) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 108864469794886) (lf 1957999) (lf 1957999))) (node (node (lf 11745222791) (lf 864780748316999696) (lf 9002956961756329164850) (lf 11745222791)) (node (lf 30239992635415) (lf 8043708236831480463376) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511432038939215151126) (lf 7527172402059630149686) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781975) (lf 7305757404690416893960) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642887) (lf 878301994572759086) (lf 111063828348996) (lf 14429642887)) (node (lf 12685099188) (lf 109956800512024) (lf 12685099188) (lf 12685099188)) (node (lf 53332555767885) (lf 918844283468480584) (lf 53332555767885) (lf 53332555767885)) (node (lf 17248952545) (lf 9002812825677532119052) (lf 17248952545) (lf 17248952545))) (node (node (lf 8191210140627507527822) (lf 927848738507571264) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489704943750) (lf 1080969471201902620) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315726437) (lf 860268902083624972) (lf 7315726437) (lf 7315726437)) (node (lf 3424567) (lf 1098959680723943444) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 129752305074196) (lf 1597573)) (node (lf 1368103) (lf 1080973872671359048) (lf 1368103) (lf 1368103)) (node (lf 118760746303624) (lf 117653516222492) (lf 118760746303624) (lf 118760746303624)) (node (lf 16040911047) (lf 105013293416468) (lf 16040911047) (lf 16040911047))) (node (node (lf 5033517067) (lf 3211625) (lf 882798992432857130) (lf 5033517067)) (node (lf 1466419) (lf 6641611572038928285712) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 7527136372163099492404) (lf 1728595) (lf 1728595)) (node (lf 1657386792662171752) (lf 1062964973599031378) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 3422724115) (lf 13086457880) (lf 972886377069330488) (lf 3422724115)) (node (lf 1531963) (lf 119852807454744) (lf 1531963) (lf 1531963)) (node (lf 53332287332425) (lf 900822185693216826) (lf 53332287332425) (lf 53332287332425)) (node (lf 16846119099) (lf 115457848393736) (lf 16846119099) (lf 16846119099))) (node (node (lf 1946378251) (lf 837768497676632116) (lf 111063962566726) (lf 1946378251)) (node (lf 565315) (lf 1080981565829988376) (lf 565315) (lf 565315)) (node (lf 15034196172) (lf 981896874993287244) (lf 15034196172) (lf 15034196172)) (node (lf 3490065) (lf 9002893890470824935436) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409392645) (lf 3359055) (lf 8707628905994274553894) (lf 1409392645)) (node (lf 32438747488267) (lf 113260637421646) (lf 32438747488267) (lf 32438747488267)) (node (lf 129206509461643) (lf 8264952088618760306734) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846266603) (lf 860290894866645042) (lf 16846266603) (lf 16846266603))) (node (node (lf 1946296333) (lf 3342709) (lf 1062942977796407338) (lf 1946296333)) (node (lf 8929061900174174208146) (lf 7527091316375616405520) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1089990970752647314) (lf 7896125296833490157620) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16443662515) (lf 666607515399782408) (lf 16443662515) (lf 16443662515))) (node (node (lf 46730922074131) (lf 98966985670684) (lf 1098999263142838328) (lf 46730922074131)) (node (lf 9224227824150619963546) (lf 900818886352863256) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398212635) (lf 8265042170506912530496) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056863) (lf 7305577262904345001996) (lf 1056863) (lf 1056863))) (node (node (lf 51131384569869) (lf 900827140072210486) (lf 134153975529546) (lf 51131384569869)) (node (lf 97926681115943859833552900) (lf 95665833492508) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 123709890961569) (lf 1080981565829988436) (lf 123709890961569) (lf 123709890961569)) (node (lf 3359007) (lf 9002956940865608237068) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3408215) (lf 9002893904764476096550) (lf 4764803079)) (node (lf 7315218445) (lf 1008926174237950042) (lf 7315218445) (lf 7315218445)) (node (lf 12249124496039062568972) (lf 864786791604420654) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389533805) (lf 105015977771068) (lf 8389533805) (lf 8389533805))) (node (node (lf 1140973575) (lf 10939293724) (lf 8117450195821876772914) (lf 1140973575)) (node (lf 103915996995733) (lf 900799095949033488) (lf 103915996995733) (lf 103915996995733)) (node (lf 48933972254741) (lf 8855419039062914973748) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443547829) (lf 8707628889501600137224) (lf 16443547829) (lf 16443547829))) (node (node (lf 12080816274) (lf 13086916636) (lf 8117513251714218213436) (lf 12080816274)) (node (lf 4362575901) (lf 1008908577555300376) (lf 4362575901) (lf 4362575901)) (node (lf 9224371956933029609626) (lf 105561438453824) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1958079) (lf 7305676342096147333132) (lf 1958079) (lf 1958079))) (node (node (lf 86441664369572614215221262) (lf 102265520816186) (lf 8117540285406610391122) (lf 86441664369572614215221262)) (node (lf 118211393167559) (lf 864793387331960860) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876131) (lf 860280996443275272) (lf 1876131) (lf 1876131)) (node (lf 3391789) (lf 7748434233061047418900) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13745036271621) (lf 3293533) (lf 7305712387385840779306) (lf 13745036271621)) (node (lf 16040452267) (lf 918813493921251344) (lf 16040452267) (lf 16040452267)) (node (lf 1062962225558880396) (lf 95665833803822) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7584210991) (lf 111063493050442) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187857) (lf 918823943845543952) (lf 882808885621522488) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 1080943082922999824) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 119311441748119) (lf 8855337975369133785142) (lf 119311441748119) (lf 119311441748119)) (node (lf 17248985305) (lf 8707709954294892953608) (lf 17248985305) (lf 17248985305))) (node (node (lf 31337759301641) (lf 878307492130979886) (lf 120959433146436) (lf 31337759301641)) (node (lf 516151) (lf 1080973869248479256) (lf 516151) (lf 516151)) (node (lf 53332555702301) (lf 927851482723237960) (lf 53332555702301) (lf 53332555702301)) (node (lf 3195139) (lf 972854491232010252) (lf 3195139) (lf 3195139))) (node (node (lf 4362346525) (lf 981890282822516800) (lf 4362346525) (lf 4362346525)) (node (lf 40136939708425) (lf 109956800512028) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852630117) (lf 860290892316508172) (lf 7852630117) (lf 7852630117)) (node (lf 3359035) (lf 7748515297854340235284) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597575) (lf 3227975) (lf 945837292588253204) (lf 1597575)) (node (lf 1324114369164140550) (lf 1008918479804039244) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 58829979639883) (lf 8322187292) (lf 58829979639883) (lf 58829979639883)) (node (lf 15503777959) (lf 860285396771553322) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 3244397) (lf 891806191687614506) (lf 13624254603)) (node (lf 11289920815357093109778) (lf 783705505637187600) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 50033483997203) (lf 8043645206227906461748) (lf 50033483997203) (lf 50033483997203)) (node (lf 16175194349) (lf 6124949611188743929864) (lf 16175194349) (lf 16175194349))) (node (node (lf 10134659219) (lf 109964249595928) (lf 14496235576) (lf 10134659219)) (node (lf 94905178124558541550600218) (lf 810743593928343576) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12691792317210438565960) (lf 918836584202731578) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 68727329366109) (lf 129751499767816) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107389979) (lf 963877534721294388) (lf 13288407110) (lf 6107389979)) (node (lf 1614019) (lf 119855089664024) (lf 1614019) (lf 1614019)) (node (lf 778319) (lf 8265105227498765598796) (lf 778319) (lf 778319)) (node (lf 3293461) (lf 891789699013197836) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630683653) (lf 3490127) (lf 11140530214) (lf 4630683653)) (node (lf 129204361715851) (lf 119859854393428) (lf 129204361715851) (lf 129204361715851)) (node (lf 8634058124478159274122) (lf 819750795330633774) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943787) (lf 11946156082) (lf 16040943787) (lf 16040943787))) (node (node (lf 5167620109) (lf 3219847) (lf 972875381952938034) (lf 5167620109)) (node (lf 64325255864371) (lf 837748701165731856) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327403610195) (lf 918833288352202804) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846315699) (lf 7748299118475156291592) (lf 16846315699) (lf 16846315699))) (node (node (lf 46731190542357) (lf 102265520603164) (lf 107764756545596) (lf 46731190542357)) (node (lf 4362575931) (lf 981883680853491736) (lf 4362575931) (lf 4362575931)) (node (lf 121510733439179) (lf 7896125303430559924288) (lf 121510733439179) (lf 121510733439179)) (node (lf 909407) (lf 7969660049559096819724) (lf 909407) (lf 909407))) (node (node (lf 85837127663781805736280076) (lf 981884785264377910) (lf 129756465823826) (lf 85837127663781805736280076)) (node (lf 918844288368394372) (lf 900818886352863260) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1153045214564941984) (lf 119855089664084) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3490079) (lf 1062926485121990668) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3178841) (lf 115459861659686) (lf 10134560903)) (node (lf 7315365901) (lf 119857707188314) (lf 7315365901) (lf 7315365901)) (node (lf 121509793849541) (lf 900815588623450158) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507057873101) (lf 13154902084) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3154239495) (lf 107212047613968) (lf 111062620389426) (lf 3154239495)) (node (lf 103366241173652) (lf 8855337954478412857360) (lf 103366241173652) (lf 103366241173652)) (node (lf 64327672045589) (lf 1080962874937835572) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986798679) (lf 882780298319167496) (lf 7986798679) (lf 7986798679))) (node (node (lf 1237015) (lf 123156241842204) (lf 8707836083671761879100) (lf 1237015)) (node (lf 8389107765) (lf 927847081589604376) (lf 8389107765) (lf 8389107765)) (node (lf 53332555817037) (lf 981890280205271104) (lf 53332555817037) (lf 53332555817037)) (node (lf 8658067553) (lf 765688909446594572) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564833) (lf 1008913531397734458) (lf 1062964968028962898) (lf 1564833)) (node (lf 118210990497927) (lf 1080966172666970140) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892515) (lf 909832137216704520) (lf 1892515) (lf 1892515)) (node (lf 3440943) (lf 8707664924895688933396) (lf 3440943) (lf 3440943)))) (node (node (node (lf 9740205138888510980100) (lf 3440993) (lf 1062942977796014122) (lf 9740205138888510980100)) (node (lf 96218744414351) (lf 1008885487810838544) (lf 96218744414351) (lf 96218744414351)) (node (lf 1695823) (lf 1008901982364893230) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 14093639762) (lf 16175194343) (lf 16175194343))) (node (node (lf 1224988445433233416) (lf 89619862028304) (lf 990895278289027128) (lf 1224988445433233416)) (node (lf 855784546461073558) (lf 981863891926204432) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 118211661586583) (lf 8265060179407863906358) (lf 118211661586583) (lf 118211661586583)) (node (lf 16510779608) (lf 8117450172732132589576) (lf 16510779608) (lf 16510779608))) (node (node (lf 48929945329673) (lf 95663149309998) (lf 7969939303522319876164) (lf 48929945329673)) (node (lf 1564855) (lf 963882476215304216) (lf 1564855) (lf 1564855)) (node (lf 68725718556701) (lf 1080973869248577608) (lf 68725718556701) (lf 68725718556701)) (node (lf 3293443) (lf 103363488743436) (lf 3293443) (lf 3293443))) (node (node (lf 6509830169) (lf 1080969474624847936) (lf 6509830169) (lf 6509830169)) (node (lf 57730333745221) (lf 109959484866588) (lf 57730333745221) (lf 57730333745221)) (node (lf 958565) (lf 12818939916) (lf 958565) (lf 958565)) (node (lf 3350935) (lf 8707745989688981749780) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155655) (lf 3506497) (lf 111060607123476) (lf 155655)) (node (lf 15100813457) (lf 918844288233209928) (lf 15100813457) (lf 15100813457)) (node (lf 119310502125765) (lf 1008918473160097820) (lf 119310502125765) (lf 119310502125765)) (node (lf 134156258156740) (lf 1098983321835044876) (lf 134156258156740) (lf 134156258156740))) (node (node (lf 13490004103) (lf 3162467) (lf 7969840210036866383914) (lf 13490004103)) (node (lf 1433745) (lf 864770297587531792) (lf 1433745) (lf 1433745)) (node (lf 131405532717199) (lf 7527091336166825705524) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911055) (lf 14967079004) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956873) (lf 1008895936393117712) (lf 945863679390810168) (lf 9731956873)) (node (lf 35737953558581) (lf 98959536390168) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777753) (lf 100063880314934) (lf 1777753) (lf 1777753)) (node (lf 8389615707) (lf 7748524298456525225992) (lf 8389615707) (lf 8389615707))) (node (node (lf 84628054144109948558278664) (lf 1008901984982138926) (lf 8707836088069808390212) (lf 84628054144109948558278664)) (node (lf 96718788228421268288241696) (lf 113258019799064) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 105181121517887267174711324) (lf 8265123239698251857992) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 3293449) (lf 7305793435686459179020) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597587) (lf 3162443) (lf 990873288862040084) (lf 1597587)) (node (lf 15503646887) (lf 963883583041880142) (lf 15503646887) (lf 15503646887)) (node (lf 99740291233316286277107722) (lf 1080987063388209180) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1621357445551800392) (lf 12819185706) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 13624500363) (lf 3482023) (lf 120957688315946) (lf 13624500363)) (node (lf 133603213615283) (lf 7379508356586416799760) (lf 133603213615283) (lf 133603213615283)) (node (lf 102157552558725185994768402) (lf 7600959377255090946100) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8255348851) (lf 7305541231908302716936) (lf 8255348851) (lf 8255348851))) (node (node (lf 14161207443) (lf 123151745310744) (lf 972892974139195448) (lf 14161207443)) (node (lf 138001394393259) (lf 927837185984806936) (lf 138001394393259) (lf 138001394393259)) (node (lf 123709622509769) (lf 102262903570490) (lf 123709622509769) (lf 123709622509769)) (node (lf 114852675792889672658288700) (lf 9002956938666584981512) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698373275) (lf 1080971125033140276) (lf 8707854103567829532742) (lf 14698373275)) (node (lf 46734412161093) (lf 837765192095219740) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 963883575726997582) (lf 1843297) (lf 1843297)) (node (lf 3490073) (lf 118756651761676) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000375941) (lf 3277139) (lf 7969840207837843128358) (lf 10000375941)) (node (lf 1053944578863022218) (lf 131954482479188) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59929625469003) (lf 837765193840148526) (lf 59929625469003) (lf 59929625469003)) (node (lf 1941613) (lf 778296) (lf 1941613) (lf 1941613))) (node (node (lf 918813498284261508) (lf 3473789) (lf 103366038880306) (lf 918813498284261508)) (node (lf 4094107701) (lf 864770298930003984) (lf 4094107701) (lf 4094107701)) (node (lf 64327135158341) (lf 963869282075836468) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724936101522781798484) (lf 7748380183268449107976) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 83417800140907063963435012) (lf 109964249595932) (lf 108864268189756) (lf 83417800140907063963435012)) (node (lf 68723570860085) (lf 918834384642424856) (lf 68723570860085) (lf 68723570860085)) (node (lf 138003542139035) (lf 927847081992372288) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105535) (lf 91268860657676) (lf 2105535) (lf 2105535))) (node (node (lf 270351) (lf 100066497888310) (lf 134154915053656) (lf 270351)) (node (lf 47834058006599) (lf 1008905279020367900) (lf 47834058006599) (lf 47834058006599)) (node (lf 942183) (lf 1008923972597448790) (lf 942183) (lf 942183)) (node (lf 3260709) (lf 9002758786880050085908) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208417415) (lf 3391835) (lf 7969939287029645459494) (lf 11208417415)) (node (lf 11142112669538808283150) (lf 131952335093872) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 130305886871693) (lf 8855355985369596788782) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957302051020) (lf 13289119814) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 13892722831) (lf 878301992559493136) (lf 129754318340146) (lf 13892722831)) (node (lf 1499191) (lf 8855355968876922372112) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 8265006136212335362102) (lf 1761367) (lf 1761367)) (node (lf 2023607) (lf 1062924286098341896) (lf 2023607) (lf 2023607))) (node (node (lf 12282159251) (lf 13087244316) (lf 108864805060676) (lf 12282159251)) (node (lf 105565801365684) (lf 105561438289944) (lf 105565801365684) (lf 105565801365684)) (node (lf 51133398294557) (lf 7896125307828606435400) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105585) (lf 7969795157547918180364) (lf 2105585) (lf 2105585))) (node (node (lf 1237135) (lf 900827140743299136) (lf 1237135) (lf 1237135)) (node (lf 7896134315035445444742) (lf 105558753935388) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1990819) (lf 105012488110088) (lf 1990819) (lf 1990819)) (node (lf 3195187) (lf 972858889278521364) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 118757188632596) (lf 1138821)) (node (lf 1400995) (lf 963880284506996808) (lf 1400995) (lf 1400995)) (node (lf 118760746303684) (lf 963883575726948380) (lf 118760746303684) (lf 118760746303684)) (node (lf 7047274535) (lf 9932627988) (lf 7047274535) (lf 7047274535))) (node (node (lf 900799099506311300) (lf 3309923) (lf 7305793452179133595690) (lf 900799099506311300)) (node (lf 1974465) (lf 1008885487810871312) (lf 1974465) (lf 1974465)) (node (lf 1071978770998050958) (lf 837768492375031860) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1974385) (lf 15838576735) (lf 1974385) (lf 1974385))) (node (node (lf 10805715081) (lf 89619862355984) (lf 1098986069003108408) (lf 10805715081)) (node (lf 1405158271937331252) (lf 113254932381720) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 53332287348809) (lf 7527136375461634375738) (lf 53332287348809) (lf 53332287348809)) (node (lf 16846315707) (lf 111059801817096) (lf 16846315707) (lf 16846315707))) (node (node (lf 84628054252200188107194376) (lf 95668451377198) (lf 9003002007648207601732) (lf 84628054252200188107194376)) (node (lf 17248559293) (lf 131948912214040) (lf 17248559293) (lf 17248559293)) (node (lf 15034196186) (lf 1080973870054113352) (lf 15034196186) (lf 15034196186)) (node (lf 3408145) (lf 8117450174931155845132) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1409359877) (lf 3342667) (lf 6936741474914936373286) (lf 1409359877)) (node (lf 1360008) (lf 1008919579315667022) (lf 1360008) (lf 1360008)) (node (lf 113813212455051) (lf 7379508373079091216430) (lf 113813212455051) (lf 113813212455051)) (node (lf 7315742763) (lf 1062954526829281322) (lf 7315742763) (lf 7315742763))) (node (node (lf 1140957195) (lf 3195253) (lf 8117540263416377835562) (lf 1140957195)) (node (lf 6863008549520194945170) (lf 8855247882485865283600) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1089990970954113218) (lf 8855337974269622157364) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577896691) (lf 630578721601978376) (lf 16577896691) (lf 16577896691))) (node (node (lf 7748434236364146507923) (lf 13087244312) (lf 118754235842616) (lf 7748434236364146507923)) (node (lf 7010609527555859234970) (lf 1080959575597105176) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 123159866687688) (lf 900825484228100160) (lf 123159866687688) (lf 123159866687688)) (node (lf 1056891) (lf 6567707499954620760076) (lf 1056891) (lf 1056891))) (node (node (lf 33537050976269) (lf 878304194132918326) (lf 120959835799626) (lf 33537050976269)) (node (lf 97926090784102505085681668) (lf 95663149137948) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 12987084341976450695200) (lf 8855419053356566134862) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3473693) (lf 134149814779916) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1105927) (lf 3391829) (lf 7748515307749944885286) (lf 1105927)) (node (lf 892971) (lf 1008923977362178134) (lf 892971) (lf 892971)) (node (lf 51132458639373) (lf 837765196524503086) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315742797) (lf 882810542942093372) (lf 7315742797) (lf 7315742797))) (node (node (lf 112159850864772) (lf 3383707) (lf 9002857882564526833714) (lf 112159850864772)) (node (lf 4094074901) (lf 864770301614358544) (lf 4094074901) (lf 4094074901)) (node (lf 64327672078421) (lf 98964368687156) (lf 64327672078421) (lf 64327672078421)) (node (lf 112434676543674628493180980) (lf 7231889363602151653384) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 83418980840616371656237060) (lf 113260637044764) (lf 12617318460) (lf 83418980840616371656237060)) (node (lf 4362575925) (lf 1080963973643681816) (lf 4362575925) (lf 4362575925)) (node (lf 9224371956933029675210) (lf 981890277923520576) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023663) (lf 765688906225369100) (lf 2023663) (lf 2023663))) (node (node (lf 188431) (lf 900827140340645946) (lf 15838576744) (lf 188431)) (node (lf 98531217785703672605851654) (lf 918834384642424860) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925349) (lf 1080987064193646688) (lf 1925349) (lf 1925349)) (node (lf 3211559) (lf 7231925398996240449556) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1122313) (lf 3178845) (lf 801734195918815274) (lf 1122313)) (node (lf 91277957943849737030778894) (lf 810727101253746704) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130306960629901) (lf 981880382318870574) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584211051) (lf 1062958376529264710) (lf 7584211051) (lf 7584211051))) (node (node (lf 13892706439) (lf 878307490117713936) (lf 972875383026942002) (lf 13892706439)) (node (lf 65424633258023) (lf 927820696397660176) (lf 65424633258023) (lf 65424633258023)) (node (lf 103367511432038939215052822) (lf 7600959378354602573878) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577781943) (lf 103363220307976) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429905047) (lf 837765199141748782) (lf 7969903274725300846660) (lf 14429905047)) (node (lf 12886450356) (lf 963880277192015896) (lf 12886450356) (lf 12886450356)) (node (lf 68725987057749) (lf 8043708267617806041160) (lf 68725987057749) (lf 68725987057749)) (node (lf 17248821441) (lf 846753699786588172) (lf 17248821441) (lf 17248821441))) (node (node (lf 1318945) (lf 105564055699520) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 105561438289948) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 860280996711710732) (lf 7852597349) (lf 7852597349)) (node (lf 3178809) (lf 103364025614356) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 134150351650836) (lf 1138823)) (node (lf 30239724199943) (lf 1080973874818842696) (lf 30239724199943) (lf 30239724199943)) (node (lf 118760746287240) (lf 119852807913500) (lf 118760746287240) (lf 118760746287240)) (node (lf 16040911015) (lf 1062954525352886292) (lf 16040911015) (lf 16040911015))) (node (node (lf 9597722763) (lf 3260777) (lf 8707746001783609655338) (lf 9597722763)) (node (lf 32439284441139) (lf 6862972500923845558288) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033618231379) (lf 7600923348458071916596) (lf 50033618231379) (lf 50033618231379)) (node (lf 1657395039200723052) (lf 129755190755432) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5570207763) (lf 95668450738200) (lf 108858631045176) (lf 5570207763)) (node (lf 33539064487979) (lf 123151744991256) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332287332377) (lf 8265042167208377647162) (lf 53332287332377) (lf 53332287332377)) (node (lf 1130536563082215610) (lf 118756383326216) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 3959660571) (lf 900818886352986164) (lf 115462009143366) (lf 3959660571)) (node (lf 581699) (lf 117656066375704) (lf 581699) (lf 581699)) (node (lf 794719) (lf 1008918473160163404) (lf 794719) (lf 794719)) (node (lf 3522833) (lf 108861046964236) (lf 3522833) (lf 3522833)))) (node (node (node (lf 106501) (lf 3408207) (lf 6936777503711955402790) (lf 106501)) (node (lf 10994736881380318601226) (lf 113262784905294) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 8634058124478226456770) (lf 8855247898978539700270) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 15906726091) (lf 882810542271004722) (lf 15906726091) (lf 15906726091))) (node (node (lf 42333143965709) (lf 3252619) (lf 1098971775352242218) (lf 42333143965709)) (node (lf 8929061901273685835922) (lf 819734302656217104) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8929206034056095482002) (lf 8043699249423435006004) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880275) (lf 7231790284410349322248) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004465171) (lf 107214463729692) (lf 129749620686904) (lf 29139004465171)) (node (lf 9224227823600260169882) (lf 918833285130780696) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 67626072629275) (lf 8855337980866691924032) (lf 67626072629275) (lf 67626072629275)) (node (lf 1007735) (lf 7453151215494289850380) (lf 1007735) (lf 1007735))) (node (node (lf 85835946946058649289785356) (lf 927848737836482614) (lf 118761349382226) (lf 85835946946058649289785356)) (node (lf 125907840344261) (lf 819754091852234780) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214564942040) (lf 117656066375764) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3408159) (lf 972854492306014220) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2617434119) (lf 3424599) (lf 108862791794726) (lf 2617434119)) (node (lf 499725) (lf 1008926176385433690) (lf 499725) (lf 499725)) (node (lf 12249124504285601153036) (lf 8265006131814288850990) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584194637) (lf 1062954528037240892) (lf 7584194637) (lf 7584194637))) (node (node (lf 3154255887) (lf 131952334995523) (lf 108863597101106) (lf 3154255887)) (node (lf 134702859460787) (lf 7896107262643771342864) (lf 134702859460787) (lf 134702859460787)) (node (lf 64327403610133) (lf 981883683135504436) (lf 64327403610133) (lf 64327403610133)) (node (lf 134706416615604) (lf 7453286321284087955464) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 98966046916740) (lf 117660831105052) (lf 8707809062073997606972) (lf 98966046916740)) (node (lf 8389140541) (lf 1080966172666970136) (lf 8389140541) (lf 8389140541)) (node (lf 9224371956382669815962) (lf 8265105220901695832128) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445859000902036996286) (lf 93467883945996) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319067) (lf 963877535123947578) (lf 9002984000946279481426) (lf 1319067)) (node (lf 127007486189767) (lf 900822184887795740) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925351) (lf 860285394489851912) (lf 1925351) (lf 1925351)) (node (lf 3457325) (lf 7969795161945964691476) (lf 3457325) (lf 3457325)))) (node (node (node (lf 40133852209157) (lf 3318163) (lf 9002812842170206535722) (lf 40133852209157)) (node (lf 11745419407) (lf 927820693310210064) (lf 11745419407) (lf 11745419407)) (node (lf 1062970472097464460) (lf 8855401021365870575662) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7449960495) (lf 1062960575552520266) (lf 7449960495) (lf 7449960495))) (node (node (lf 9346855575561) (lf 918841536031588368) (lf 12616958008) (lf 9346855575561)) (node (lf 100617327796375) (lf 79173159387152) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415303) (lf 900819989354315830) (lf 135804250415303) (lf 135804250415303)) (node (lf 140753999134936) (lf 7305793433487435923464) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 48929945346057) (lf 900827139535339566) (lf 13154189380) (lf 48929945346057)) (node (lf 516143) (lf 109959484866584) (lf 516143) (lf 516143)) (node (lf 68725987057693) (lf 963880277192114248) (lf 68725987057693) (lf 68725987057693)) (node (lf 3219847) (lf 1062926485121597452) (lf 3219847) (lf 3219847))) (node (node (lf 6509830173) (lf 981891934036115520) (lf 6509830173) (lf 6509830173)) (node (lf 57730333745223) (lf 981894675969933340) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693637) (lf 882810539720867852) (lf 7315693637) (lf 7315693637)) (node (lf 3391803) (lf 7969876226739257507860) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204363) (lf 3260743) (lf 9002956945263654748180) (lf 1204363)) (node (lf 12282355879) (lf 1080976071694614604) (lf 12282355879) (lf 12282355879)) (node (lf 50033081278475) (lf 1008923970718318620) (lf 50033081278475) (lf 50033081278475)) (node (lf 1108016365720617126) (lf 860290894329774122) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 11476787339) (lf 3285391) (lf 8707755008982864412714) (lf 11476787339)) (node (lf 102816619602099) (lf 8264925050528321617936) (lf 102816619602099) (lf 102816619602099)) (node (lf 63227623530515) (lf 8265006135112823734324) (lf 63227623530515) (lf 63227623530515)) (node (lf 17248952557) (lf 6272523563778688778248) (lf 17248952557) (lf 17248952557))) (node (node (lf 10403094675) (lf 113262784528408) (lf 14764703800) (lf 10403094675)) (node (lf 103916399648939) (lf 837765192095219736) (lf 103916399648939) (lf 103916399648939)) (node (lf 103971162662587912732344344) (lf 8855355991966666555450) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 68727329366077) (lf 134149546344456) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550627475) (lf 981883685752750132) (lf 129755660517446) (lf 12550627475)) (node (lf 1630403) (lf 1080987063388209176) (lf 1630403) (lf 1630403)) (node (lf 1843423) (lf 8265123241897275113548) (lf 1843423) (lf 1843423)) (node (lf 3375385) (lf 8707754992490189996044) (lf 3375385) (lf 3375385)))) (node (node (node (lf 565253) (lf 3539279) (lf 1062940778772758566) (lf 565253)) (node (lf 129205167022219) (lf 123156241842260) (lf 129205167022219) (lf 129205167022219)) (node (lf 1679437) (lf 819750798014988334) (lf 1679437) (lf 1679437)) (node (lf 16846250187) (lf 945860937054306354) (lf 16846250187) (lf 16846250187))) (node (node (lf 81000833945388945089052676) (lf 3375485) (lf 990889780730855474) (lf 81000833945388945089052676)) (node (lf 4094074931) (lf 8855274904083629555728) (lf 4094074931) (lf 4094074931)) (node (lf 48933972369429) (lf 927840484922605620) (lf 48933972369429) (lf 48933972369429)) (node (lf 16309182643) (lf 8117233999950018412552) (lf 16309182643) (lf 16309182643))) (node (node (lf 46730922074117) (lf 107214866432028) (lf 7969876248729490063420) (lf 46730922074117)) (node (lf 35738222026781) (lf 1008905279020367896) (lf 35738222026781) (lf 35738222026781)) (node (lf 138003542139091) (lf 8043699256020504772672) (lf 138003542139091) (lf 138003542139091)) (node (lf 115457138689183988937637950) (lf 8117234002149041668108) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663780156267462668) (lf 981891933365026870) (lf 134154512400466) (lf 85837127663780156267462668)) (node (lf 8412634141899923931268) (lf 918833285130780700) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1153045214564909216) (lf 1080987063388209236) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3522847) (lf 1098955282677825548) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208302727) (lf 3211609) (lf 118758396592166) (lf 11208302727)) (node (lf 1351139265865924620) (lf 119859854671962) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 130305886871749) (lf 8265042160611307880494) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823949) (lf 13154115652) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5301723143) (lf 783715955024183312) (lf 115460666966066) (lf 5301723143)) (node (lf 134153036538034) (lf 900799098633388048) (lf 134153036538034) (lf 134153036538034)) (node (lf 64327135043605) (lf 837769591886659638) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 9127264264) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910023) (lf 123158389325852) (lf 990895279094595644) (lf 1677910023)) (node (lf 68723570810909) (lf 105558753935384) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725987057755) (lf 1008911877969543232) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658067521) (lf 9002776796880513089548) (lf 8658067521) (lf 8658067521))) (node (node (lf 1269911) (lf 1080966176089964602) (lf 1098993765584797778) (lf 1269911)) (node (lf 127008023109831) (lf 102262903357468) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990891) (lf 12818907144) (lf 1990891) (lf 1990891)) (node (lf 3457327) (lf 9002812830075578630164) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9740205143286557491204) (lf 3473761) (lf 1098971775351849002) (lf 9740205143286557491204)) (node (lf 131403384971431) (lf 1080943082922508304) (lf 131403384971431) (lf 131403384971431)) (node (lf 12322920488879339945998) (lf 1080959576402952238) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194319) (lf 14496235583) (lf 16175194319) (lf 16175194319))) (node (node (lf 1224996691971784716) (lf 107212048072720) (lf 1062952873400696888) (lf 1224996691971784716)) (node (lf 1107989974220161190) (lf 8855446040869469945872) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798002144061571270) (lf 918834387863830582) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17181884632) (lf 8707745983091911983112) (lf 17181884632) (lf 17181884632))) (node (node (lf 48932092846101) (lf 107214061338670) (lf 8117513256112264724548) (lf 48932092846101)) (node (lf 1564847) (lf 981896874993221656) (lf 1564847) (lf 1564847)) (node (lf 68725718491165) (lf 109959484964936) (lf 68725718491165) (lf 68725718491165)) (node (lf 3318163) (lf 7969840193544191967244) (lf 3318163) (lf 3318163))) (node (node (lf 4362346513) (lf 1080971125838446656) (lf 4362346513) (lf 4362346513)) (node (lf 48933166948361) (lf 927853678659469340) (lf 48933166948361) (lf 48933166948361)) (node (lf 827461) (lf 9396019212) (lf 827461) (lf 827461)) (node (lf 3375425) (lf 9002893894868871446548) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p35570 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x80c82743c1873a0f022dfc59f0b7d0f0e1ce83c2a58b083c96252c187464b02977c2012521497e3b2925ea4d70e84935523d872a48f292dc37324b5494e1cb9252a477012491d522b86f648aa141c37f0505124e2d284928483083c1204245841e0912121c20f048547a61d091e8877f0e741df454f8b42153a1ddc39d077510f61d0843c886f0e8421b448d8b4a1232245c5a5091512462d2849085ff0df417f430386fa0c0a182c37d060912be1d184ae866f0dec19b433186f60cc2197c37b065d08ae106822a848f083c12351f3813e47ca157c211055d0ace10882b2896f0e8c25b44b1874612c21f5c39f07d514162d185048a07168c28145018b46140217ec37d05f90c061be8300856f084415b42b184220ac215ac21105690926107824887db0e7c1f643e9873e0fa21f2c39f07c90f9e1cf83e688730e8421c443b874210ea25ac3a3096913fe2d184fe87230de41c845bb8b3e16ea976c67f23f5155e2d085568aa716842a945518b4215422aac5a10aa916e62cf85b88b6f167c2db45bd8b3e16f296fc39f25bd4afe1d192bea563083c95852378b4648da92bc21124ad49061be9240a5d7012c90552e983124b9e43e87a391721e8a3dbc7b703a94b962b792c690b7220c42d47ed91721fb27e3cfc11f8d4b8e139809f04894b863ce88b28c37186c37c48958c06225296fc06b0c3a0fb2076c0ed01d200a21d9c3950765413e2cb87650b593f1696686a089670e8c2594fc19f823f1426f904e9f83132c2638fc0a5bb0d542b892c6a5b7065c0dd52d9899645fa96bc4df0996460296ac1f725a722140dd87b390161eca12ec1bb04ba06e2963c203258d4b460ce870b092e14e2967c23b066116c62cb85b0878301141e052cd8cfa19ec2f452cb8b2e07dc2b885aca59309c41215069a052463c26491da89671afc25950558b461bb41ed85029f8f3f1c83484c920a912ce09684b2a58f165c3b285ad24c247da962c3a10c8617a2961c04724650f0e02483c286670dec19952c1824612d295fc5a10b4612ba95ec61b0c2e1d5a95dc3a3024612ca95cc3a309654ade30680550c4a4ad603f921b91321e1e43b87868fb3486c3ec52b381ae09b219ac37b06694ac632180a7048d4abe2f88624a55b1a2434285e8875f0e541d745bf8eda16fa568cad1016a2fc2955c4010be20eca954c7490e821bfa953c039254b17dc1da481590ee20523cec8770f394a8e2eb85d90e2d4a860a281ba891f167c073848ea53f0de43b7820907214a763b785bca53719d41bb80d704d54a6634b92979182230c45143898eba0dc4101835707114a5633a86550d2d4a4e3af8386a523165c3b085aea51b1dbc94647e591761f92947c6550cae368a946c59f041216fa945c0e702210bce1ba82f2a5131e1440752878a1214445bd525f86e2497a942c03307614a0e1cf806501e20fb2940c5090a222e426d4c4ad1b5149fe3ff927d919e1f6293dc5970b5e06e493cc87b0f57230c3d55277a43620d2067c63b0d19032e065800f019d49b693a917924da45b293ad275088a110c7d65275a36611447d152739df23c742218f0ea4e3073407f526f833214ea936c44b08863e2a912c5a501e24892935c09d087549a69349179089e3eb2934c44d08a63e2a933cfa9239611448ba52658c6e1992931c5970406497c2d79261900e22064418880a4bf080c1c5525d808e484c014525b8e16067418d52598b420dec38a8756a4af1afc09682b2a4ab17cc10952538c2601641e8525180fa493e3e18785917a1e12380c12123d51bf638087430df9493642988cf0f3d492e3b9880ca4931c7426e86cea48f010408580c8a48b0c940f6489d916e2272921c10901891c7e168871f0d9d4906378816f0601209e41388bb101948fe41388bb0f8148f62fd803d09be0ed291dc5e50ba20f0e23583c2a473132c08b814ca46f1bc40b78500a46b07dc0ea85ad0f6a233c43c479b8f8e227c3cd415b83aa219c46187b682ab056c0088154a467026c06252318b3e16fa916c3a1245948be9098150a45b190c0538438a4571c4c198522980064882913c09b04e2091290bc151003e484c08680c4a427047c08e81ec8f9b183c90b862524261f32912c68b091d488e2d2868b09250ef61ce83bca203084416c9100a4431aac14d521f8b4a123a90ec7d1104321dc410521b919e228290cc8bb104d20661ce83c28ee71dcc40c521780024856307821aa42722ec449520b873a482a3e9c8bb0fa5211e00f81588ef71dec42352118c1a0f3a44ac46907851dde3bb88948d8f18942e386c690371ddc40d520f873a0f023e7c7cf117a1f9a906c8bd0f9d482e30283c2905b04840ac477f8efe20b2904c8bb0f99481e3078624a40b048c0ac52038206480643f8793914e1e4a335c16902da00a2333c66b0b9e199a8ffc16b02ce00a28fec0d7020147ee2d0842b091d07460e881cd0e120c7439491f98fea233c45f51f786e20e228fac0b501f147ce106827d0481440609086b50565433e26c84c122590aae10685d9055608aa861d0c3219e44028f7d1ef058e0aec86351f19ec60b0c7c250cf85960aec86750c3858e430a880d10121870b4415f90c2a20342e41619100a3df42ec15f90f6a3db018c03381eca3d301248f451eb808e056274dc031007600dc74d51e988c20f0a8f3c203070d) (ReplayFast.packedGroup 6 0x4efe1bd93bea7ff4bcc2d653fd808a0ef29fdc35527b94fe63d1880307154fde321921ea7eb1eac0de53f382424fc60218156a7df49f413453ed8522199a94bd297244d4fae42b887ca75b4eb423f53e987b212429f3c3d5081d4f962338666a7c7075c1c853e188de16f29efc86710f54f768fb93db837a4f663d88806a7af036407f53d5a7060eca9e9c67301b24a929e8c653275d4f3e44085aea74b065c1a693a4a79b05840c653cb8d664aea9e4c2f705651eee3c987baa78f0854181483790ce20da9e2c8a10d2d4eee33a80d710f221fc93e8793114a4a6c9dd80fe8dd31ba43ab53c388364f0633c847ea77f1c3c19986b98d721d5a9dec67904d54eee12a8696a77318949dbc7770f854ed63558886a767201c44085b0a7631c4c19a53af81ae19d4952533f86b24cfa9d6d30301fd4eae06b80fea75315dc3ae85aea74f065c9d2c70906394e8e3b685bca74318e4121539f8c0a483a9cec75f273747dc3949399913e20029cbc1ff01724d7a9cac23306394e4e42b84eea72301e4080538f84064c6a987d30f0d2d4e3620c847ea71702d49be538980920ef29aec76326b94e1e0e6935ea70b084c9c1c7cb102d4e0603c851b02064dfe90085b0a6fb035c11980ff25364dee93e878ca6f30e1c9bbc7a703194dd68ff8302a6e7038424053718caa4a929b7c57724f14db638a85568327064c0dd527983ee02d4977927910fe07343c980fea6d716542aa53698dbe4d9e0b284eea6cb22b406a8770a63319cc98c536381b212041fd8698a6c3035c9afd1f7264203fa156c70f033e0ab419b535da6524d6e4558696a6b31eac3db53578e524d563d988caa6a7096c7ab5351833a1c2c18e534f9eb2096c858534d837a4d2e97e80fea6930aa417e5347848a0cda97ad2f50b5d49c693881bca68b180c1dd5343a64247da9a0c16303194cfe3af91f6a67b18741f5533b83c2044299cc1990ad61c1c29d53378ffa232299ac2070b7949e60fb9278a66710bc054533188564892992c75b264a4bba986c709244e19d411988a124fa1fd4986826a83a31c2439481d1117e49f4135532f88564cb60d387150aa94cae1ea848c8e6704f40dd469b87aa12443a785028d2b1a6c3998694a65307d4993532590f621fc44f88a526494c9e3b191f6a64b1ca4991c7390d2d4c863ca8806a63f1d948fb5279a5de49e40de531d91021f8298dc76523ee49842d7531981b211fa98bc0e725d94c560cb81bca627027406653118ce60f1c24048ab901222aa987d3070b611e9e3d38806a61b073418e530b83321c1c24b8538a61316bc983c88111514c163cb8100a60720d43c653018cf209b297fc10325fb1e4c3d752fb8ef6204a97cc7070a714a5e94b8728a5ef16b497ac72925e7227c43d52d1a5de4b3e9008100a59311ec23a842b0b1d4ade04f80a7243d480e10080b9240616ba959c05b00ba07b2955c5590b794a9e3be87bca54b03fc34b87978f2e22aa94ec67f0d414a561ea850291631c1c458529381b20402942c75d0aee16b293dc8a50d2d49be09686bf056949a6006801902b1499e39385f50e51485e0239216a4c7011c06252358b2e48d2363c5ef0d8d49261fd92b6a48707dc93d52278eb64a52908c5f524911c7e2fe871ea3fb0dc493151f5a4d2499a8f3c1f323e9234e2cc92d091a30dfc96748cf88a24a9a466c0332555230e10692c891830ddc95948bd8b3e4a7245dc371252522e61ca92a4916f0e5494248b18b3249ba453c3972421220e020924290ef083c913438b86e20e2a135c37704d510a61cc842890d707fc8fe45af8b2e16ba1e5c39707950f461cb83d085eb0dd417a426d86ee09b2133c37704cd10961cc842486330dcc18c426f86ee09ba134c37704d1202e1b891e6870f0dc41c3438586e20e121c1c37107050ec61ca83b0875b0e541d643b5872a0ed21e6c39707990f3e1cb83ce87a70e5c1e944a587361292255c39b0955129e1cd84a68a77166429d447f8b3a11fa3dcc80b0f71202640588088fc7202c3f1479790161e5a0eac88303a91ec644187b09067220c419483d910620f23fec88310d51e5644187948f4f220c3d3400b8ffa002a3e5c7fd0f951e263fe87888fd71ff43f5477d90ee1df243ac87710e9218e43b88628f1721dc3c5484990ee2122452c8a7114920ee453883a8fbf229c3ef47d7914e1f5a428c8b910a1215e45c8856904b22e4412489f91862302433c8c310cd213e461884e9063230c41847f791861fda3eac8c30fa92236467888c8f03233c3c04865919e2192429c8cf10a520d646788348feb233c3fa4891913e22c2439c89f10e5218644f88608fe7227c3f94871916e21c2414c8b71051217e45e885e8fe322f43f848879176221a3b8c8bb0ee1210645d88408e7f234c39f488f91a21cfa446c8cd0e7d172e44685ca9117222c2e548899112172a443c8870b951efe44885ca8f7b223c2e541d58f7a07523ddc7bb03a91ee63df81d48f6b1ee40ea47818f6a0752005c78100151df63be800a8ef31de400547758eea002a3b8c77100154bc6025881886370dcc18d431d86e60c7229cc5990a7113b62cd84ec89d7166c27544ef8b3613ba240c59d0901108e1cc8422884f0e64213442187321082254c39b095116b62cb85ac8b53165c2d445ab8b2e16aa971c20f25c522561ce8894a09f)) (q (ReplayFast.packedGroup 6 0x376a9d6c37b06fe093c1218dd5845a3752447c88f1cef539c7334e2f8bae08aa453c03307f61f2440a88b708a2110c453488f9cba38941fd888f116d3896018860d07f601541bf8379102e203c3c4877700fa188c07a868f0525223e018837b06f2223c74684510886229c92a82b9057e093c1b28e1e914f18341fd80550f821f243e187730f0e1ddc453807f00fa188c0fc80d90d224eb26fdc37b06f2495415c82bf06ca395a447c88f1bca39dc22294c31c0937961bd837f0c86029c124488f88a2110c447809b014e37ea447c37b06fe090242dc85b111d1df670c94e706f60df41bf877d0b9a17ac2e785d10c0a180c115804f002e006402f82491bca53dc7128e99049e38c2712c37b06fa0adc1bf82491c4a38741278e409c4b399c74483970d560fbc1bd837f04921834a7d8773110e53cc4538e2f08fa18b421c8e24a9f71f04a7cc03105864952a79c60d072e53caa7bce190efa0dfc1be85cd045600341de54f5a93a4842a79c773110e229c318862f08fa10e473b4de59bd2374e1278dd48327064c3124783a76e188a3bece190f061df46f2875129ce07a4283850306fa0dfc40c800d0022012c022822b1ba6376c2ec92b91bc613a425f8d929bcb1df470c8de5077610346ef54f18c6210926f2c22d1bc937be00888188efb3864a73875503d60df41bf84910efa2064006800f0456175c21c477d9c32539ca7884e700de0dec1be837f1032003400780110056012c024822b0bae17643048249056e4ae43be8def01260e6473380551c223a2473d8e271c76045c00585f30c621ab43df54f1a9de1e0c1dd852b06fa0de469e8cfb16fa0c2c72254ef8e8e1d4437f47838f063862a76c5f327734ee492a54eb8b3a03840ea54e98482387271fc2431c391e0ea73837b0eaa07ac1be837f10320eec006800f002200ac0258045009208ac2eb85d90c1209243c18491087137e642487c88f070dec1be82b70efa37bc1cc80931c22377c73383ef00aa0dec1be82b70f061dcc3b883d1022e045427392b91c7d1e0e3c180b900f937be1268e248efb380c6f68df91be237ec6e88def072e0b0408a8055012a49543be87c8a9cf0df41bf94e58c3a01ac11554b780760b240bd94b6a9c7175c00b822aa4d718dc93554e1811e005c06354df8f96084aa6ec18300fd0f2e30683caa9b713c4a6cc06107d5535e04a8631084d53561bd837906d5534e26b86cca9a318141e154cf8f8e224436454cd88da2062a65c37b06fa532609686bf056d0efe02283bea98f012440c54c588da0efaa61c37b06fe52e2a60c37b06fe4e82970c14b25c21b32a5fc6b5056152f635986d697732eec5dc8341179552ee1bd837906cd52e604d8240a96f052c3cd9254a96b180c23483baa96718141e054b18076052ca57c79b042552b61f994ab8c1a4abaa54c37f06f20a4aa53c4f1257552960219204a9471814a50c40d078132166428b350616324aa4fc6cd293b22443e3549b8d561b32a4cc3730e1222329afc7630d7b07fc9af46b98d7a1ae2a4bc7090e5152567f182d32249524e3b69334a923081c2df53c181c24f02a47c16309dd50862af87070eba07dc9d4835f284150b610080d9285a16c2a46c3fd255d522e01885fd0596522603f9487a49e084aa11c1a70e2a154a072c75d2845038e07180e500515216990838a816302c40ca81bca907065c384831a917b082445e5481840e48c2a3fc76528f94f5e10093d6a8fb08042d8547b8dbe059417a53a786c208cc9d354798aee06f2171c6c305c551de2ff83b2a6af0d349ab5475a3fe00a41508300a8e719cc34b525d8136083c92e528f8ad6159c6e04da1a51e373c32c8da0a8e31954396546f82de1412a36c55f163551ae38392f4a8d304ac09381eca8cf15cc2ba855d1849519632b8ba2a8c7518c2b985771619518e5c28575163551862b985750ada3072a2fc16102c633ea694c7090e0e34a29f4c0ef0cfe4fa2a2ec07927994f262b78517258d0aae15593c8a8b71d8432a87070abe1ca2a2cc21f05054fde122868327ed4c7e10187ff263d515e34580f109214cce075933285e705941795351867a08cc9a854558096055aa29c31d28a347dca27c7f71001513604d944aa80b50141d8544b8c720912a24c203263d511e3ff838aa54306642b392a08e171c2ca04527b8afe194c3ad81f7275249ec97a53d183e61d6c05b93d0a78b22349e2527183e61e543d89270a88b03640f99443a752480690080fea7a71d8410093d2a8831eec07f543f8082031297fd2ff036d50f6029821ca87701e40c654398c82091aa1bc13b03e206eaa1ac7070e5150cea0581baa863010c047542f82ce0bf2982c0d7260a489aa16c47f107621fa14bc29724b550962b781fd284950ae09082aea85305bc28154278ade4c92a12c517284716b4a10d2f30e4d074611981d0a5eb1d7497a541f87460e842a8540984664a6ca04831ca83b08cc94d42f38dbe0bcaa0dc431034a1552a08c42b2821506636281452051505e3ad81f30caa505605a92a4a7274e4c41c5413a6060402a08c7410e8a503e2aa81e1243d50369aa81bca8171ec43fd54098fee1f6a9abc1970e124d5c0de53258caa4c9293dc87f0e7249eaa03c1990a7122260f0855483271ddc4444137826e064aa02c62528071ddc4075377a6ee0e2aa00c0491129) (q (ReplayFast.packedGroup 6 0x385629e92c09c1717fc704c03f0425381e2fe86ab04260a6c700c7e50f81378e6f187c10426170c2e0829b0f9e08626f1d2090fca378a18bd4d5062d37de99f87810ffd37ce0fa93dc9be317fc01f9384990352bc0a64bb782361ab42544317862e3942317c6010dad0c5e31783171be20afc16e864d19020ba46f943178c5e0c5c12594c31c41223e0be807e862f0b7418b47eb8c6e19a218bc37b111e2edc70582bf191e0c5c3f54bb786f60de41678c8f067a3262447ce3b0c9a0dec1be8379057e092c3f584c909be223c1748bb6911f223c12c8e4a911f223c7188e2b1bdb1804a5e47eba98638223dfc7eb0f7d37ae22688b89bcb011c641c12302a532061bd837d06f22ede6408c83067e2eda6f1c2190b8e0a6a6e8c8ad0d9118be14a862f0bfe17f42fc8df71c92399473182d7111e3902317d4cb06f60df43178de51cba00fc6f18e151c0237b408b84c91c5a381c35a82b71be637ac008801904261f243ce881502960ecc0bd83ef011e3742716ce5d1bca18bc6f18e151bda532c700803f1c59385670a94cb1c9a132473d4e4d807e393416982130f922054722923c9c9b00fc6f582130f9220541da8e45887e032a717c04129c1380e008801f018d37ae1bd837d05720b2415886b51c99378e6f28e110c9a391407a8e5d007e18bca6582c904261f243e38787112238647018e2f1bd613240858de29bd7193401f80f50592084c3e487871c3220541da843f02160dec1be8deb0d6a0adc71cc011003e0332717d4cb09be042c6ef8de29c5b0b4c1098e278d52132ca4f4e1980a605ec03d4de586f60df471c942b0bbe0b5470c8df71c9e37941258e209c330df41bd942b057200fc70c8e25a9be22d270cc03f06fa0deca1582d5057238e42e885df0d464404a658e191c02381c6fa84c70e3e084c70287c9102a0ed421f86689c4717447164de586f60dfc6f24e19824237ee02381529bd3014c03f462fa9960dec1be8e5d007e18bc8808e3928561a8c15c92550f8e224473d8e91098e1b32317c62f1c213776037822e8c5f397401f94cb1bba49543e388910c5e137c73d8ddf8d521b32317cdfd0c5e530c713462f807e4954a658e7b0f9220541ca864d0c1e0dec1be811709920ed4466843f0c5e0adc008801f018e042c6ef462f8d461ad43174ddd86f60df415c82d305621ad4748462f872a1f043e48841110e2054254862f0c620ed42988e991cf210fc935488f86f60dfc31c8de48e9b14cc213464d9c32193401f80310e9a37a2326ce191c5e37744478e890be6193421f8e8d1c76389c736824d057237f492a846d045a1f2472e8ddf102a10041d84ddd9c32093c7178e26911f3864717888f1bfa37561268e26911f223c70c8e2f0c9a11b4746824f1c4d1d363268e191baa3a5423684610e9a37726eace191c5e09346ea488f9c3208b44474ddba7064952447ce771cba386474485f30c9a10fca738ddb0762377c40b87cb1c3238bc73b8e890be6539c71292551c46223c1278dfa9d2b38641168dd09cef386411680311bbd39d630686229ce31acc95c4e6f84264e0c1d84e6b8bbe0922730c2cb0425396601983b3251201f2721c80f0eee4aba6edc3f30802376a71ac5d70cd138be1bd837d06fe376612194e304811df63c38e168c9b1df432685f30bfe3982326ce891c321df4326888f29ce1d1c1be875106fe1be43008e351cb239ac71783fb0bae376402f822a9c6b00fc10988a70f861ddc71a84011c8618a271ad4e706fa0dfca7b8ddb0c42017c3478e3490b320ec42c4e2fa9ce39643068e2f0cc21f0c34787770c4139ae70c94e70efa39643068e2f0f861ddc3118e438d1e199a717c37d06fe084c0188dd90cd2017c7174e419c42092c7274e3f82361dc271cc37b06fa38de09082b69c6b08ac2eb86609c5b177c3344e1d8a7a12ba70bc05500fd38363a387510df1379e01d817b2911223e15c888f057e0aeca5d8e42911f39b41bd83792982387412583671c691936447864d057239b416182cb1c651936a73864d1cb23984306822d1bb20fec01893b89ba74edc310464d8c9a39dc4538dd28c9b223c744839529ce229c71c8e6f007e532c73586a9098e084c3e087c90f8e205444888cd11721b3ca7b864d110d375e9ea8212914f00fc10987c30eee52b2447d4e706f60df44478e891bce38fc15c8dd71c1a006402f82b70d6a39947388deb1d3200cc45382129c1b38fc15c8dd71c5a0dec1be837f0456176415b812129960ae4a738e171c6e39ac7208e0c9c2f3a5470b8e41807e495426493d49c6f0df41bf822b0bae0ae401f9255114e4eb26ebd4e71c6e38e4720803f1bae495271fc37b06fe39b47208e750bae093c71f4dd7914e08b46eb4e7586f60df41bf822b002e093ca744e6d86f60df41bf82b1055e176400c822a9c930dec1be8e65297e38da716c37b06fa39947318e3704b21ad415882d71c9d379ea738de71cb20fec6f44de7a9ce0fcc20094f2911f223c7308dd39d2e08b46f394e71cda0fd401f8dd31cea110c45b88170f96084c15d8e489bcb026c1244dd39bca093c716488f911e374a6f4c22d1bb1374e6e98ddd845a37a26e9d4fb1ba608b46ee4dd39bca08b46e954fb88321d32a7bd4e706fa0dfc304860d0456017c6ed474d8e9a0dec3aa837d06fe4eb42eb86450456005c12054f3845a) (ReplayFast.packedGroup 6 0x154ad18e74abbf0b84152836aabbb04a40f655db81ce026404e85a52b66123238cc719111957660d3819f0969575e09d8f40abab05bc18155d38a521bfaae8c019011d573e78e91cf07f6467a84ec3f5213946a628d947c9e573cac8c883f52351527e309949eab9b076428155b5a122426c1fa8ed287f30fe48ce52538252494aa96c1f506b222eaa3cc867100150360cc940d2869061609d8184838b56d42aa41c1863e0b820dfc1bf038607020c7c5972a5a51e20c5c18f038a062aae5c1cb037557262ab858eab8f0c7c1b54cf59a6e33d41858b749d230b5c748537983f64de2ae2c46b0779570e04c80c4ab83011404755bf9b3219546cd55bd8caa3512addc6550cae35b2adcc1a7066d56de9448082ab6b069c1b655b380d213e41f5525386420ad206fc00d01bd20863e8882124a5569610195a4ab6302640665595801e5652ad7c7450e9e1b5437c55ad864a091aad5d2e90b6156a61e384eeab4f0484159516b87f610048b5480ba09e498440555a58eca4ecc40555a3a43601f2ad0c01f0189567e10f8302ab3b00cc03e959ba51222daaccc27f0d19565e04d80c8ab2b005c047559380c20fa2ac8c6ab022a0a72a65d4cb0761530e0518244a91b17c4a4652bfa57e530a9c0c1f9270155c62f786ccaad307fcab84dd78be2375a703c2c31c0d51ae2af946a9bcf0b246f342ab80ce0aaaa38c75b28e151e60fb9478a84b1d74a12545d83f25172986c34b26194d860ff9360a83315f4a0c5567aad2559aaadc2012ab5563e085943eaa9300ecaa4558d8c02198aa86c0392a192e7601c8b9ca9d70ddca75528f8ac24a3a9e1c0e12785562e0ff93aaaaeb0d849b7531b84024c6a985c567261505ae0b59574ab130d549944e31807e38c2a41c34d29054cfe0fa933ea75307dc9d448d18e262342467c395119d23361ca88cc90171d9440555878c1a183c82b55298be254a2ac2c04908c24c4aac1c53d0875560621780eb091955fe02186050812483aabec5f11c1150a63789428aaf701a41f355798c2a0fa2abbc06503d955d61128302aae755cc6bf851716ed55ce28a851b172155c61c1927f11813bde77b95712ad20fec8bb5571aace3be277bd5712ace3bdaab8d56922cd55be8d083f323a155b673b8ea8aad704546404e799cf20b0416990e89cf339e480b556988020fd48ce55679e360fcc78255658d720ad22d2c5a501ce07b2492c1fb0311248e49189250bd1558e0fa81ff03f629aaab0d5612ac6326409d8b5eaac7051409e8b32aac32c245dd814117cd4d8e33980d9100e20143ca883d114a4d8c080555f8d0617a2aaec589085650442de81d703b615543a5921eaab7035c90092eea7f707dc3b293faa3fb1d948fe55598caa1d6c34b555781b219cc240555584121dbc2dd4545814a151421d55538136091aaa8c1f7037537be25885d11bdd553e08b94b0990300ec640554d85b60552a6ad4d51831552e300951aaa930b241095547813609c412048a78be2229aa37c31f06d91d36299946f0e995516008920e9cdb39b441087c8aa8717cc16494b7000e379aaa0c783042553a601d94e8aa7f132c366489d80320aca0a5c03b0295196e44e865a9baf00fc1fe8dd6aa7b00fc6eb553b81360912a9cc2b902a94ee62608441277153163018049298954de024920e875b390c1d64387861a06243d383869b9b373461555358522198aa99c01f001e054aa98c56b2a5f15dc6dc552d8f661cfaa46c3fd291a500c1d84dcd9b9a15846e7552b8c025402a94c401116d549e3078622aa4b167c2d0858eaa4718e4123552184061d941c59261209d1eee3dd810089471dc42518886aa3f20f423f551d81b208049bfd37f0201546e31c8662aa334c1c34b55178a662edaa8ac6b502420b6415a43cf80b2184c1e754cd8092180ca664e4b8ef220a47254e358b9a38d2a89c46d25d55446234950f8c064bc2a86c4450769542e00884b0aa13167c2d08c1d1b7a15846e055078d6a0ad206fc0170189036e06d80df0ee1541644f8724aa070c7c1b34b9d889e0ed25ccc30106060a8c11385e8962b2c54a818b990aee2e72a81c5610ad62e82a80c6b50dad4ef607093bca9ff11240d88c02a9fb147ca7dc85f101d53de3b092ef260e1a62a79d3990e4d4afe35992bea9d30b4c10954e38c6e10daa70c06107cd537e331863708e54f763ae872ca70f15fc05b81f30eb60d649c393dca9ab307460bc55f182d51b638a81a706694e6e3af870727354cf6035933c962b2c54a368b16a9a71d9c37f54cba806188aa61d46925714cee0eb933aa9771da499a54af8bde534aa4fc05904351d3604984490e9952261268ed4a8df1724254543d863e4ac23f4c8490fd150ae3a786a0a7ab14b42df53b98a6636529d6c6390cd14e1631b84389d33190c21d4e658092012c30286031cca3a649c284cb1f5d4e1674c84cb1c9949ae372852ea47b09c41224e659cca3a6674a8f389d2f183c029821a9d2b096c80a4e91863e0ad273cc2c31fa5392e049862d1c9539960158e651ca139de12d8f1c9cdb18341fd8055079d39962f586a905a6527c1094e638c1e50f2728ce4d1f5d393e30683fb0c49393612d91d28eeb48343ba4e4b88961092724c45107613906378946e9c770f941f68061082d38c601b80311d4938b6109821d1c5748343e14e218d66)))) (q (q (ReplayFast.packedGroup 6 0x11047d157138ad215d46dc5711849a4212737c5ff007e39ba8efcd3b06aa3002815d1df099240aab05c24b04ae3d4a05fc1b1029a002405f534fa69e582ab87d1bb232e0fec78a570da6a642aa945c207251557ae09e8feeaa331d84a8c95eaabcb57945c78b958a122e52af2c5172bc94c263b093090d2d566630b9598a6a7093c9a9570b8be60fec02a9250ae133ddc126907cae03096cb80560ba16209347dc515b83fa582a778d15b1de122ae45593269d4f3a9c1f98eae915722acb5f54f1812a53c2b83c4bf09a2476a80dc4d7099e12f480d4fed9efe09348434e9f84963a7a7f2c059254d3f867f08fed098e3f928c8c2e52db20b7a793c5f30bf217fc8c84f019e02137c264912c9e03443c26591069d873c0475b8ebd098e3b0a780cf0109be13247934f019e02132c77d4d818d521b3a5b9cd810a1a2dcab7bc33f2ded5c168828edf08024482b03d6071da55c0e777914f080244f2b80c24f1d3d522612690b49d635224758534f849e4d3a13fc27f2cdd494601892510425033e24180ceadff425c1259144ab6f22dc01995b6adfb092c8ae56f982f63f2ab52c6bf2d495aee2fc8212a2cb17cc6f34ddb9dea45948a280331bb654a2765c24f1d953436b7c8be106923432b3ed6bb2cf95bee2b08d94adf30d5419e8bd6adef065c6f956f58cae5afab79c7f90fbe4ef2b3ed68d2cf95bc6b76825b1ef95bbe600851716195bb67d6915104a242aa687c3491a1d5bae1aa833d17b95ba6009802101995b9e1038110adcb07ec0fa8b0aadc7406c2638ff8adc304f40c356df8ec60e2a03bc07703194c1e9838694adbb07ec0c34d099a120c2c5cf56dba766497ab6cc12102a55b5e1198268adab0fd47ce56d3841a08bab68c761261d5b3e10196cd8eca16c49309448ad9711bc08856c98c1e53b2b63c42b09195b1606080c323fd2e66b238b98ad8707640f38110ad83134c6eb56bf8ec61a5ab5ec39f073a1042b5dd68d03f607d458b561b8e12065cb0d56b98e0e06642b585388ea71d2c0cf8753066d586eb0d8728ad6f06849b556b5888a4462272c49509c9547ea8f8806ad672b3c1af8aa4ad6349bc72056af80b20872399c57d0e65597eb2f93a4868b0d141a38beead5b0b3c80b56ab83f607c454356a9840616c2b53c89f0e455a9609684b4ad4745ec8d083f51e3d599e14f966706655736ae69230ad430104047569fad3e0d4c1ac8a84ad3f2a4c1a88ab0ad07075c2de46c19e2e5a0c88e42a385461b02b4ec359281909be070826ead37445489783f322114ffe2bb93fe8ea71d543a981252bb95a662ee85e30d195a5e30a83ec9ffb11147fe56958d6a0acab49c0e709195a462fc8de6ad1f3c5c8cc83fb23855a3610181f703fa2c22b45c16b28e9456e8ad83fd08063baa8add14307fe3bca778d15b227e100477856899e2e45cc1fa9198ad0f15842b88d78ad0b3c5c8b9840123855a0e0bd900ead0318541f2406d8036005c006822523fe01b2688cd6117da0d34688567fa00e40542218ff299e7058c0b08cf2ac5b58d4b16433b86760d441a98bdeacfb2d8c0f88beaacf746b48b991b727724702b26c5db2c9959ae3aa874b0ea61d14b3556798c7610e2b3bc099012e07b2b3ac049018949163aa87532cba58949225673801a003c079567180ca0fa2b37c63d048959b605181ecacd74af41155669962e051459f566783be0c02b32c00d002e0332756c4011d59598e0239661819a007c0a954258e120d2ca12565fa3f2525a91ac561033248d2b2ec63d0485596e2c49422acb301740b856578caa195c65e5655881a11c2801c4972005594e71d840e880b101426484eaaca3006c1f455cb827a07ec1ac857d1176200c40387a30f62572ab27c1d90a01530e19894c306650e9e09e83a71fe559362f0868cac9714b4a4056498c66198a42cc8592621591e106821105fd591631e953aab97572c0c45643a9060d340cb9432ac830384988555f8d0e557ab1fc2a706654b9e2b8813d0b564b9c0c3563d802a008c066563b843e5752b1cc7cf053958de3a2874f0da61be2b1ac3a3073e13fab19c21107461afc2f456318a561bfab17c83d26214ba628b81fd027a4ba4965562d8cd6140ab15c497232d58a6006822a8b531d742d4562781e607b22d4c5730b514b4e28a81f70ae24b4ab12c09f0489588e95c8556ac43470c8b983f3233120de41b93c2ac3f077c282561d828204f45d25551832e1eacaa8539381c205949c9561ba6aa06ea816c6c520590c663848318a7ff4ffca4b5393878e1b7c9c95619a24244441f99104ac2f04f40df56158fea4e9ab09c31f0485584632c857f037e4d54396560f8f2a1fea969d2d30b55583600f801901e5582e97485aaac130a7c9205607a152100484853dda7fe4f72b02c16509d9580eb0296031791581609d813d1999580e0a08c1aa5ab4b542d7560186c60adc17055ff9d523eac2008f8aabfb018424655fb8e8a1d3c37c48219042527aafcc75d0ade16b29c9d393090157de39895a8a49b49340c655f58dbe13ba405c57706b2202a84dd09b07e64242ab7d56f22f50c160ef8304abe707dc98ac349262957c62aa854f03424ae2ad2c34f2b4957be3d38924abdb1d842d855eb8ec216a2af4d2df08250bd63f682f4a90f521c03d55e78c1a53b2af2c5111b69578e01f83b4abc3) (ReplayFast.packedGroup 6 0x15aca0656b1ad6249029e6c5cf0bbe1b5a5dcc30b27990d161f783ba86772ee419d834517a94e3626c8b9c8dd3201c41e867301b24e3406c8807100a1e5445280ff28e602ac32384768b47168c37458158d720adac09c0bd1be54b86354811725c11a6e19082b68823039c34d83d52d8610442309692af17010cbc54103881252ca07ec0fd038e040ac08c1df066560363af81990ad637caa09c1ff01b2504caab57ffb01a5ffac07c52d251960361428b29051a29e458880b503e64eac3ca88a9244e2e42c05c6552e5158fe387963eb013156445e58078d8651c2c02c3d52d25600e2e685d90dad600605593d2a60f4c1c97757ff851e2e3a9e7c761279d59b6120809f2cd95ff606b867511824dec08057fb8dce1bfabfcc7612fef4eecbab538b83e64e2a7f0c53f095d3c067808fe0afeb1a1ca6c57f3881a4ff20c5c18b27f307ec9fc578182365e02bf8d17708a2473abf7c63708755fb65ad8ce306123252bf5c5e30baa19a2b5acf712d6a4412ba8c4732ea211eabf4d109224e13247f357e78cae19646e157478bc2174c33055dd841e5d1a84bc37d02ce57747a9c6e706010a8615082fc8eeb3d4c84b824d1f25086e3ba821aafcb042cb5057e383f607fc53e53938cf24e4abf0cc011b3615dc6cb429b8c1e0ba4312889324121f9410e8007053538962fe8e251b015d8e3af86552ec60e129eec75d27b943b608b84cb09531aa42544fd5a1da3f7c2638fd4a1db137c26490eca4cb180c93240e58aee07dc0725261aeae4984b6f48d38aca234abefc079030d501e2b3940689ff1b9427f486790ce2152beec2d7248106860d281a0afb7232c39248119022160abecc70d2f661552bebc2070b715f5620397caafa7122cbe4921eafa3180433057cf834e4db425987150665232e465880923ed4a56372852b25295ed620797b508295f3630086a0af9718141dd57b387421804bd957598e8a1d0cbac41a1834200a2be4c1e1090a155ab27d35b0dca593abe3c08d2d852226245848d0e9622229b6c1a726d91c3638687110bd15f1633f921eaf87039c24857c18096483abdfc013004a054abdec4f10a7a560c2ef84aeaf770184b5057b990e6160abdbc7690b6d5ed60228818af6718dc2f457b180725e5441383b091671a743ab4849909222caa6dc40b29b518c62ce8599012a18c42144e2f821638ba437c42110de1602bd7c67f2f5b1d9c35046f78dca1bdabd5c10b2d425ea600c8152af4f102ca18523fa47e10a2bd2c2d502a95e8e23397a1813a0322bcfc2d32e495e760218c82af2b16742cc97948b0316642cb8580894b16642cd86a90949042608485a4a5f716642cd84c70d524bec45c45818e3a160297dd2fb09495e6e2cd859702fa12fc28f978f10822172bccc861103d5e5e04b809d243d10862ce85990c5a10821e5c59d0b360f2abcac09308455e4e97d978eaf2306c42c1578f8b32166c08b84a6af1b108c437d21910dd5e2e0918028af131db42db57878eda4a721e6c05507995e16025860308be2062bc1c6ad09555e06356829aaeff100c314577d8c5a109a9f5d5ed27d613ba95bc67f256e512abbdc37d0dce1d5a74cc0a71d315dde0359776aef31b9437c51ed8eda19fc2de81db092142760098021019142568f6822aa11f100484e4ecfa11e42541fd8ece9f373e347cd83f31f6d5dde30e83e8a8730c9ca1c5433832e50cc9d246b78d761adc3ab577583e207cc53a51f9a3f20c72bb9c6b10d5e1d5abb8c1f306c202d40de576f83fe5db61ab91f6a82b07cca0a576b83fe0cf48fb530181c24c02bb3c7652ecd5da6403888128f95d9e10196daaecb1b8c37085e8a8bb07fc18593f928b95d8e39c8724aec319d4460575fa4d61be2baec6392aa552160ff9484aeb71b94bacc3d5252a079c2485485a90a040292fc80324bd5d1614980f10d165d12a1dc1f928751e9e3d396deaeaf1d84a3e575587aa515a281c4fd00d20faa041c6e50a050206041800101015d4e3b4852d0b6d5d4631b843cae9f0f94b40974d8c321d5aba5c47708e65d26301920eae8f08341415745a44a4ac4141406580ca0f9aba1c1ff23ed53cea7991f6ae8307fc3b1936323ed1f6633a86970fb209b2b9fd48501fd373e6e79012ae7b00ec109879b028d5cee8c59181898a4602b9cc3a1073a17842e9866308e15caeb95848aae6f1acc257502ba056464ab28c5dd2ca15cd6b9a8c9306ae32c2b9ac34f06ba34e2b99c67311554d0e9a18102ae6303649af572f8b9a175c331572d87ca5cae1f58065243d5ca60f98361016a5032716c30d061638b2b93c04b0779553e31a8662a8a70cf411987630cea553c13581c7039a514aaa7c7db24fa1fdc3ff831d03864c9a9adc76924610e163b1935b0709053e2ff84c92a9d05260a780030291373e7f983f3200137266e48dcf0ad6309a70cc02f1c310aae09282aaab3318f4acc56ab83f25aaab1dc6e72c754dce33c9372ae4b00c492a564b8ed2592aaeac6f12ba9128e1cd84a2ae473dc4126907aae1b4d4cb86824d1f594c4e23293129ea7096c1278f52ae43294452d8497148d5c7e12c971ea91352247de571f84b6093c7a8571dae3a459c1fb9176ae3b0ff41f8919caaf30184abc571b9f4e46b42229172ae333e9c12690a4abcb57946df4895808a2252b8bc7a7070520464388810ae2b)) (q (ReplayFast.packedGroup 6 0x24740fc97f9251a284a4f4c5e5004e005415989e902ae0e8c8758fd7099228324f4c5e5004e0acc4cc85d30582279c36b902493cf009c00a8158939b17942e986d693673b8c1d18f212d7a26642f28027073e0aec76d82b3056a390418a8a0f311e125c5064975861a24724a1d59b00fd23be30996ae916308043b285b1110a202443f879310f249f4458806f11de62043b280230bc20e741cf8289048a5d0c4a18979141625d4ac5494380461784122839d073e4f5c4a1897584a256d24a1c97704a24ef248dc9c91c82294a477c201073e0e74209806f116321acc408289252625e241dc57711b90dd61ba837712d920de14781b88f670a340dc4499873e0e84b4941b98372280a23cc7670df10f2610092010b5d0e9e1a581d08373250c0dc89fb0aee07dc3ae83a1074627c41d3936d139a065c1a683c913e614242d6887b0f5661f21e4c3a307424db44e681970dca58d448d852b027a4b4c4f343a793e206e44fd857703ee009c1ce8015073e0e8c4fb858f074e27cc72086e5136658d448d815302c2141c295813d200a3fe44f383f525cd0e9e2bb81f70eba142498593df0b5906e61d3839312ea0e7c1d081b913fe61ec4f989f108f227dc1e4930b11de21a4b25883b13ce5a4cb2089ec88f31da42c48f22879306640f9930b06c21eca0dcc3a7072625d41bb839d073e0e841d1988113da246c2ce80e103e220dc47783c90ab2162423c89f708ea27c40cc80ab027a06e43d488650f024c2c0b08498906f246cc4089ed004e00541cf83a329265244b2585890a52279c4f8815313ee27cc09e83c720050e9e4f488b1106e23bc4f88027073a0054b2589e71236054c1d3483787460e84b1e9747310227b441b936d139a0e4c4ba80e113d215fc0f980b7269522c6b1e9747073e0e84c3889fb03ee1d744f4857f072625d41d083a313da16bc43c887b106a1eac44f93c3278227dc9b689cd302e112cc3a483793ee27a42bf839312ea106c41b88b0ac7b27a41ce83a12c7a49b2c40c39f074261c2751d8811d46259ac49c08d082549ae297926b0a090e4e14383929fcb18b47f2589184024c22c47c3a10746273c9b68a10b11b26ac4d0875b0caa0d84a06580b94c6299452b875b3015293e1cf83a302c2058c4e08e41149d622e32a9496b113239c7208900b10b621447f58878a5a5552c42c57111b9620e32a970887270a141c94ea394ca158452f4e9f9d3e3a8ab68c6732da16206c40856b0aee295ac40c95f0abe256ac3fd87f0afa15dc520587f92aa15bc4af4eb792aa3adc4a347b390da1eccc3ec73312354d2e9a580b7302d61e629598778dca58d224cc9b31c8227ca1c9c289072511e6501858913ee1c1c4a1819913e21564013839d002a191c2378361016a5dc43d487b110ca232429c872b02a6132c2638f328793008c1ce8015074203142394393872627a4b4189ed13fe19cc477987d30ee0f2445486570d2d0f2606c879501fe02dc4a1439393fe5a0c4f688ef30f26204c3f89fb0ec20804037843f0ce60e4c1ce83a107de5af4283852b0b624c3ca1689f3123627c443e887910fe191c038807510a220d43c988a52aae4f5c34c83c90156024c2f686251c8611e444985590ee204d424c84e0b10301bcc3f852d2d7961fe4f38079123561f63ad8a02b0f35a0c4f689ff0ce623bc06c9879140561ee37285292c6961e6c3b81010f2a22a4aac587783f2246ac3ac34d292d5a0e345839f074203c424951d983b60a0a8c2d1d90992409a8b0c39f074219fc24950b3a3aa461426391e29d7b3af48b0824f21113bf61ce83a323aa461426490209d7b092c12c90b29d6f24541f7801d073a005446e808f00f23af475b8efd09923afa75bc4c509823ada791d683283d3af61ce83a31d7a3c8c26d8efab0e71d2c24958718cfe122ac37d3d726f64ef2c34c39f0742035c06c9868b0d70e7c1d1816102c661aa911c0f1244561b614f8f52b0d726e47208a38b0d32894911897eb0cf0a2412258658ca64c22c31c1c105c961862be8c06b0bf44941639152b0bb004400781a8b0b71d5c2a49820b0b3118c90f58578daa1bf2378c3030c321bc4a6c52d583ee158496a5855a02e13248df58538682525ac28c57703ee4bd2c27c6190dca536223ec47d0849613633f9578b097081c9ad4ce9861633a2c24c6330c6a1d5ab13d6772c4d611e3628517308d409681282c31fad611e2b793dcb08b580c58c81451681610e60d8d531b7e202c6e15367a29a44f42278f7ca49b1b543034d11add63442674c6df02c649349b34b4f969e33a418583091941610628b8dc4b07f0b2426a953cb07b1acc25a583b8e9e1d1437f443581d610d2c1cc76b2ff533a65a0830716c9323688384bd221d2d3e6468b4f061a33a2c1bc2450482190419958358c321b941f657f1afe23eaac19c6e50a0160c6b5b8590b05f00f41d8582d8be2183ca6551ada35a11147d34b5faffe2d7a21ac435243d54f62ff953ca4df49bc92056978cfe5a5a732c3bd1cca0eeac15c0e72f8954a63b4852929010a6e35582bd0535390e2008e432a5160a61ea97c2a9bb014ca6e58278c3a490411558258c7e150c21d5823814e190c12258218d6e12d2c0fc6050dad1df63be87c8b03b1accc0dc53d0969606605a80fea68707fc1aa80b526854ca619f9328b02f065c1a681bca81b) (q (ReplayFast.packedGroup 6 0xe4c0dc876b0b76054494f83911d4607bc102895513da0dd452d89112d4e24247ef828f10f6243444f836128b5296e94f80d71fae26441479575131927b63b5839103b217942e986e730da1b5c37c4375872606e43b585bb02a20e8c1d0936d253e3a8c4aa8391040a0dd44dc816113da2424147980a93db1dac1c8820507460e849b68315147238244f68a5f246a0a3c3b08a6893db28e44f6828f2aea296a704ca39122227b4b5349f78dce0c0a4c9c76b0722081446e929f12be0a3c9e141518b7625541d183a126da0e7c1c981b90b760d8c4c98e41149a0054011802702a20ce40f88e0902760a340628ff7033227dc48d899112220ddc06b80b50f021ea40db4ff78046178412285d3120a02d4796828f049e198c7a049f783e206642b594370f5261ac4fb88ff1fee1e027efc75d0b5938260f883a307424db41cf8e41149a06e41b18393135626844b48e09133a15ac0cc81631d6e0a344724eb781ae4d64bb84993932626e40f88309051a0a3c47289a7016a62324c9c937061224ea2ddc1b907460e849b68027073a00541cf815313260ae41b1929f2d5e163c2dd813d1ff2401445391848b7728e4013801502a60e8c1d0936d03720d8c94f858f0b761dac1c8820503de0e4c4b3893312b6257c75b88dd2bf214ac43e887912ae215c93e849702c613b439d86df118224ec10a89e8932706e43b585e50ba61b5c4c98fd58dce1be24c9c5e50ba61b5c013801502a60e4c00e839d0bb60e8c159822b1f8e264c18482e9126e3f5409e8fce9327179401382b30ba61b5c00a8153139224ec4c986c5027a0aec7ef56bd840a0e42b57d6af0ab615c44ad56af92be159c52b44e389c6213c3ed49438066250a75bc027002a054c75b56a787420e8c482936d11d53b8e1d083a31dc55a76122832e93ef0dc41bb89f6ad13283c24b988eac83123447d51f9873e0e8c4eb8e41135d3c860cc856906aa604a469c1c323f1107e20f8f2112f1219eacd886711a558f62a781d70e8216f2700c0c51c0158d60fd96dea9233e2ca488fa4ab37125cb0254f7873a0e7cc494e438ce619d447d968311c1107e339867913191076101855b2dbe5afc9eb80d92aae50b4a7b81010c1a107420f85ed005a0fec02a86252492390c449817b09461382a7dc3a3201952462638faea83f191c9ce53df936a01e447353cf83fa56aa9e1ca3912c64b3c4995003873e0e8480153b386e60ddc4b8534b81b2035c4a8968312654b6eb41891ea5a7273c03c88eaa59f0804bfc5201b102269a8d6cea31212602c4af51a384024b3a8c3c75d2ed25dba8b7c2030eba4ecc1c44a4d8b3616645264fd781b2035c7eb5169869a4b6a89fc39f074626dc7208a26a2670e7c1d1988892370e7c1d1816302c2246a896c28f0cc543ae1cf83a312da39044c0509383ae0cd24f3ca39070a008c4f3506bad4e21ea833d3cf115141663b2875f14c941460fa87632d3940961ac980c991b323426984bb22594026336848aa007039c24945258a4a53ec1d74ff781a261a27f3c3c726e53f5e5179683131128e651c8fd71fce247428589209fcf14342898a0c9faf141c7914a398a0e61dc51c85070bca174c2f085db124614647918a0e9eeb03442464f23873a0e7c2074f218cea28ca77ed07f049a3de2771c9d726da293276dc1f5033206ea72cc7070ebe1c9a704c37106ee0e4c4b44e018cc611d24fdc0b51be5279eac7934e83cb07943ab45bb873a0e8c2dd8efd098a136c8be497593ce27ec4ba839d0746442489391330bfe1ab426386cd116a280e3e58e0a93cf25d45018e0121f60b6c4f34e01870a008c12b8f750216498a501c97507460e744fd97e9073a44241cf969b2a7927ee4ba82b90582279c7f345bb873a0e841d18ff7201240648108533098216ea4bac2bb12ea0e144fd8e01045a280a700c9fb12ea38043e08e0a9c030e7c1d192090fca23bcbc091a293f70e14174822d13f641aa501c3a320ce17fcbc08e011c1127fe16d836e92eb0e141ce89ff05d225d24ffc39d074645f41cf9169070a5e043f3920d11de25d217fc6e705fd27ce17489f32f0127ee1ce839f20a2229c82c49f7872625fa4f9c7e7241a23ba4f8c1172e7912ae2cd85990955002e005882f085116ee1d083a3147a507c2a78a4b03ae1d042dd987e93db1d7491a49998932266a4bac22d20a10e161ce839f2d120e7c1c282b912ea3c5c8cc85ff1cde10fc01180150742015492880f5133127a614f82ff05fa1d24c084999819246b24bac39d070a44241d1839d22fa0e848b796bd004617844ba8393037225dc147828d048a285c47990930466623c4e7853306c64a7c89f8a1304a2556a4bad6bd13320c2c4ba89b493335af448e49758ba617841ce86e729a6286c3318a170caa461a1c2d6bd13320e144f4839d12ea44224f4d6bd072606e4147828d13da23ca4d9c6e729a50e16b5e8999070a0a24147829112ee06e4479834f13d226cc33c9881141527a614781b9052223cc0ff8975070526ce06b81b9100e1ffc3ca927d04d60934ac54385ad7a266450b89b32d060e4c1438a0b069e23cc4ba97310ce6096c1c249b3ad7a285c4d9839f074627a47208a0f133217fc4bb867513da23cc14681b9123a0d3c3b181fb02c60c341c183870ffe050493e8e5900a6014413649edad7a25dc50b80f50526) (ReplayFast.packedGroup 6 0x4d2a20dc39303f60dc4b41839f0746273c4da88f3141639042ce80d9141e10743dd415b80b20e7c1d193b302b6390420d87f1139e23cc4bb8a0f083a07e406b859b0f77058c3dd47f1873e0e7400e80150f6b023c77b45bbae023ac229bc86b26f62302249c7f10f85106e20d88e100f225da20dc01d002a023c20d8079004601642f0824911d608cc1ce839f211e3b3a20dc41b042a05d40c0839f0746056c72080592766273c4798a0f01ae166c20e81d50fc208cc133441d832e251a20dc01d002a023c11743ab8ed61d9c149415b804601642f08249003a005404785e5004e0e742ed839f056e08ac0ad81b90756107447588f311c208cc20d849305d240c41fa903289270e741cf907507ea41ca20ec05902b606e41d5801d0bb608ac01385e5056e00540478023092625dc03c8933018a1072249c05902b606e41d5801d0bb608ac01385e5056e008c2f08249002a023c2498079139e251c0628233016a3d341748f428927008c2f082490836008c00a80c5046624fc20ec0b51d3a0ba4750441b9d920ba476243ab803a008c2f08249002a023c4d793df12da174c2f089c9051e198c4e282330caa3b520adc05927660c2c4d793df11ce25b41ba886b02a307ec51c878d0f2621fca3f89c130f626ec2cd81630f02065c49d405982a20c2c0ad805913820e8c1d0936d137e28e44dc855b258e0d5c4e4405980b20ea62968f2280b30544185815b30f626ec24987b50b760e8c1d0936d137e106c00e85db04560e7400a839f136a023c4dc84971d8e3c1c77d80590c260eac1d48e2c88375a0c4db841b0512271220dc8e714721d8c3398537138251f4a16887d10f221fc442841b10a220d43c988a5101210744dc453791ce19cc3b1859903f60dc4c3d89bb02c61ed4a098101078e1e344da88350f02255423f86d90a6e22323daca3900de4f7c296838489270544185815b07460e849b689bf0b760a1c4b6849305222712249c499136e07ec51c8493138261ecb2589bb136a058c1e393111072215c43684ea89271d8c33c930f2bda21e4442927d10124ef4129932682b716ec0a8830d02b60e7c1d18e41133a058c1d0936d134229340fd89ab11ca24da0adc4930b7605440fd830b0f6a20ec24c815b144920eec3681e7073e0e84b20415bb0da05741d183a126da0e7c7208a4d06e21264515913f146e2544985819902b51ed6c3681510b7620ec3b481d925560a7c373986d03be05442dd82ff043e20ec1cf83a31c8225543da80230bc2091419b870312ce1d7c3738769053e0bfc10f986d03be07ec01185e1048a1be419786c3067253ca3dac15d07460e849b68a4d03f60dc443481990f6a215c4888a3914a6292c50d8497078e13aa488c1fb02ba2392434c027002a054c1d183a126da0c541cf8ee3147a623c09e83c7200120ee1d183a126da28e441d8a5f14ae3a8c4ad8359258d20eec36815d07460e849b6839f1c8229340fd896920b228e4b54829f05fe087cc3681df110a202401185e1048a0cbc19c9448892716ec0a8830d03f6124c43480f50dce28e400e80150512269c3b1883b00de023c08089550f26268c43f947c9077087c117449389260e8c1d0936d073e390452685bb02a20c340fd8315107661b40ae89111dc6294c472895692230a7c17f821503f628e44889059130a51f443c927d2602461c4c84985b0da05741d183a126da0e7c7208a4d14ae25a653288e512bd244607a86e707460e849b6801d002a0e7c488898512fe125c4aa808f12ee01e41e38f0692ab1da429686fe92230a7c17f821530da077c0ae83a307424db401185e126021f7493e88570ffe2444ba183392d39244651c87310ebe13b452f8497149520ee37389ab147220ec8c389a290771da44e686f8892716ec0a8830d1076124c4b4899b131a0e7c1d0891103ce27dc10a89550ffe49f4804826c931b1d8c9004955ae860d5c4d5491187420e7c246449380460e7c1d0986d053e077c0f382ff122225542494911b0da05741d183a126da0e7c7208a4d03f628ac51b895111cb0dc40cc8df690775a0c47245bb82a20c340fd830b0b765a0c41d80d9136e2396434899a9077054418581fb061a16ec41d828711cd21b624b89b89077054418581fb061a16ec41d8869853e087c17f483b82a20c2c0fd830d0b760a1c47245bb86ea16ec06880230bc20e7c1d080d701b225a44bc986d053e24422ddc37501a220ec2dd91610522238407088fa8b770dd406880230bc20e7c1d085bb10da2384472890d1c8661b414f88691223077c249874b268d21b61ba83a307424db41cf8499083e21a44bc8989130a43acb25897712fe0f1cb1548698ebe07341d183a126da03844cd8a2b227e61b414f81df05fe289410a8565092e4be4434886d0fbe202413491f704620ce4197483b804626444d5891101c261b414f8a3703be266417f45bb86ea008c41d85bb134e2634c36829f01c2077c17f8a331333400c4aac74b04fe0cda41dc6e701a228e41cf83a111c2239441d92c701c20ce447d98732ccd16ee1ba81cd07460e849b68a390b762614875855f209e21e443292f9092e25fa2ddc0e1133219d41d183a126da28e4c36829f03be0bfc10a84991456157c82792c710f20ce493e832f046209a21bac39f074225b406b80e111ce5a4c4db415187460e849b683151472))))) (q (q (q (ReplayFast.packedGroup 6 0xe1600a802705720e140ab841d04920a340dc834f0bca1cc40a08145122917960ad876300b228e4490986b26f10e1651c801d002a0e14c25808e883b0ae401380150ed261ec2969335141e247450681570bca050420e8a10849301641ce824907ea441241bc1410e6301647f145e58a5e0ae40ad868f0bca009c2e980150b12055c48e8a0d14361b5cba38a070282194c81643a18ec651720adc15b00b20e741cf9619142e283414781b90e6224720adc15b00b228e42f28027074225d441b82b3217920de51c8059073a0e7c15c85dba2124454453912e87430164013839d002a0e7c1d1852d0742298c52094f7121220dc14484130bb61bcc0a98f00906f14b41d0883714c50e8642c83a1106d216602c8a39148e21640dc95210ade29a242cc92b148e01640138023002a0a3448680c512c61ed60a9813d016a3cc21d0d4f700b228e4a9083a131091ece02c8ede8e6f016451c9766883b125ca7d424980b20e7c888415b82b610741248291003a005439b87b312121ed4296808e8f6b0e7c1ce87bb1dee23ca3d9c05914726214a9047378dce0a242ed839f00b20e743dd9619123a2834398c0591472286cae589468bb707fc02c8a39003a0054037808f12aa62041d089291fae26245178a4f031a1e7c3d287a324fa1e4c40193bd01f209441c143a1947222c2124c15b0dce0e7c1d18e4100b228e400e8015125629440fd8163049201bc1d087b28493056c49581fb00b228e41248a630eca5b6a124c737121a0e7c1d18e4114a20164013839d002a592c24c8a17148e28cc12483c70bb6440a1d0ca5102c607ec02c8a39073e0e841d1806f011a063450b879f10a6126451983c72b52444c398972126f24db4b7547b3811e06344aa87a324be298a39bc92b083a0164013839d002a14b450b8a47049201e476e85db8992054c7f1415b82b60e4c01185e1048a06e43b586e700b20e741cf828d0df20a3c495890d2b1a176c03c8413142d176e7658ee682b70e4c01185e1048a06e43b586e700b2179401385d3051a1be40ad85db056a0b5ca1f828f13265c7c33189e1069243fa2edc22d05fd056e00e801503720a3404783930046178412285e50ba61b5c14f815a883b1074c1c81b8883b26cc495839f07463904528816314720e14037805903f606343d1841d1006278419e88bb14d110764d9839f0746390451c8059224e0e849b69720849301641ce839f0746444c88383f51dc1054636f959a80b30544124805906eb28e4494916f125d05460a883ef003a0e7400a839f0f6a61ec124815100b217942e985e10bb6126448f8923125e0d5c148892b0ce61954aac88ab1152071cb17425387260e841d1886926da46b2124c83700b224ac0dc828d11b20e4c48c80d70cea24bca0b891482a30544a7b80591239054602c891d073a0e7c2098059075224a4037805911b2054449582011472620448f841d0eca20da0a8c20114720e7c1d087612eae21fc20e8793123e3dd4080405982a21ecc12480592c960e741cf82911dee285a02cc151051a06e418587b30932592c3b4859f00b21a3c12989cf136a0a1cb2689772ef61c0ca29425382a20a1c3478151051a06e418587b3093261ec3b4859f1472593412987370e065dec4dd89b706ea058c42c95a884a7054414681b909320164470815100b20a340dc81fb06161264347841f0ec6239c070945323f24c4441f88350fc6202445093bd264e094c34b48e789321a3c20f8971067a22ac32a899091c3274ca2989788f6728e40a8805911ce1ecc0fe828d03720c2c47089ae91cf239c51c8249070a0e7c1d18e410a5d1ece0a889c106161eca473c2490f75238619e96cc8493054402c80230bc2042c1438291049221b62e985e11077198cb86441baef205d629786fc82a320ec0a8805911c206e418581fb061a05d40dc85e5004e0adc4d7833d10da14b420d486d94720e741cf897521a643bc45390d882eb08b44fb82ff03ce1b9c4aa829500de0e7c1d0848d03f6416447380230bc2091c51c833d10da0a24b66905903f60cf48fb87ff0fea29940ba831891cf28e447589dd083a274a470c05900461784123828f10db174c2f0866300460054062970c82b70a3c01380230bc20e7400a83a102a60314170958d13ce14b4936815b143a28844a68a232aea23da434c9dd1312298c9868a64907705443ddc39f073a104a20ec0d926fd106e51c96cd138105d60fd8a39067a08ccb66898882b7008c1ce80150742031423a415180b2008c2f083a10746056c1c9830b02a205d49ef821f051227dc17f81df03ce0a5412382830e96155c969839303f6106c4868763067a2414a28925a88370e4c0fd83712d0601e45058a17083a167406c876303aa201cbb54151872607ec1b89683073e0e8c20d87bb226620ec8fc913f1c82054241dc3932d06275c513828914a21d8c9b1976a8f77106c1c996830f7623ac4e98289078e504c4f047bb8f76106a0a8c0d902a204023ddd683003a005404782890f760e7c47d83c71e091eee0b1839303f65a0c51c87bb106a214c41d8793100a21a443691f7264e1cc4ad48a3290db0d0451b931114d121a606c8869146520ee1c981fb2d0628e408080d9146620ec0c387a3100621a69938341146d20ee06c9683269604f451247bb872607ecb41878d0ffe040406c8a332652) (ReplayFast.packedGroup 6 0xa3421e828f0422175401085e3041e004c3b5839103ae0cbc33180c506865bc2396c1d907211ba649e80b511d11996bf596f0887b0844bdf82dc86870d0c4ca834b13510d0e1ae834313c50cfe21e833f0cca0a1c14288ed0512242c37488e903721cb44818339271e157c48746e990ce23e43398203067a22ac32a890e8ccb199421e833f10ce0a2414286e913d520ee12790848dd327f42ea85e3041e198c500970d0caa6002332c43d067e23f433288ff04021d94433938f28925b3428386e9100a229441d80d12bba19b4aac8a3490771a3c2ea85e3041e20ec9af48ff867a23f2332c315070223fc144866501b21d942ea85e3041e1af441dc0ab10752406012801302ad23f621e833f11fa240419c872d0512277a480c33f087a23f447f80d90eca1af405582890baa178c107883a91ff219c1448a3091fb1d94100886711fa4e3ca2496cd0a0e1ba44e881b91452157c51a46e9900e20f43ca85592e625d04b9986e92526555c229806f078a105450248fd90ce0ce439689d104ae09649e9443d887a0cfc4338a2d05122984142828713f2241c47e8339067a1cb44ed48fd83fe19ccb98825b115523ee8e5824f214d23dec29939b10d923ce3af976e91e315c447e486993fa1d9453389df0baa178c331820f06d62584b78857710d123ae4788a5511d62572478c8f112b2156c4a948f18ac215c451d48eb8ace28fa21ec33f050e10f2473c8e712c2299cc068a5891cf1d8c32a896514ba06646f948e183fe5b7a332c9fd067a277a21ec769067e199421e820d041e14b4918983b23b1237e51d895313de292405a980c8e5b0844107832f066207843a595dc8bc31034117443d90ce59441448211041e10f40eb81db041257742f0874b066e237c77b8a0911e2251450a89e51a1a1cb246fc0130baa483a21ec8670512175401085e3002616f42c4920f087a175401085e30026380246ec1ff2e6521b648181b911d10d061a097428ccb0cfc143833f213a0a242ea85e3041e1994b86486781e21a2caee47f18dbe219a3dad7eb2e191cb605a9730867f263c19f87f112620dac0dc87f112e621b44c1856b0e5a1ed4458c25b27351cb63f8897303f6245a19fc0210026237406296e90e5a261c19f898e8e5b1fc44b9893103ea22c4323886d0baa178c396898f0cc64e6ca49858913050cfe43687f112e65124400889f0eca24c445886470422083c3da857700b20cfc381833091bb21b4107971110da3df246cd7111ef922ee14880c48f6b21b43f889730ebe60344c181b90f6a25ba458c86d1162093c8a848b1841e4214436c7f112e60d5c4c7486981565bda42cc21122c60b0c86548538bce175436b48378ad639623f8c28d11be0834147898b0f7625ac10885d50042178c00987f1131e198c49880c50caa02d47a582e91ed51fc6147898b051a175401085e3041e004c4c78663018a620a3ddc211041a0bfa3d9c75b311506e60d381b8867f25bc498898f267e1ffc3fa81f5067e1c243d993a48f6b07d419f91f70ffe1fd40cb898f0e124e943968df30f6709549ce472d931e15f44bd46858d0a0a0a395c72d0e5e1caa39bc1f1290615dc3fd9643110205fc7ef47318e921d0c1b193e3066517961e3883510a6120439d95a88bc3004c00d808e8bb71a2cb3c45d389e24cf225ec333065e1266320953a883f00543b38fc4883b1bcc37a8756875336345fc856b1b0d0e8e26d84c922510e7e30785f30c490e76371861e86a70d4c605439389a612f48bf4387899e133425c918286eb159c2be85711b95094e7be914d03623fba124c1f703ea07cc56541b98422083c38a833682b707d40f988ec80b315dc39440278b2a1542011c0231dd60fec8a1402387ea0fcc779401d892e441a00ac253049214b400a83751251005612982490a5a61e40dc815b00b20054484890111fe1d840b192e911b900561249879003a0e4c0ad8059147200543b092cf130225fc0b192e91265005612982490a5a06e402c80270046005452080c50f6a257a124c0230bc200741c982450372056c02c8a39002a0e8c12488f312ee4b3c0628947142602d4c3d8f731e9e2834119968886eb00741c981b902b628e446c92cf123109260dc87f0803b06e40ad8059003a00541ba8737070e07ec04796df10061e8c12480591472284cc3d8a0f141a058c492813d128d0e1e1ba891d0372056c3b183810d1e016446c81ff2dbe0a4c9b192da86eb094c296837504a614b40ad8763070206e4347805903f65b7c40288a5070e0a4cb418a2f14ca1954a39438782b6016451c952124c262120dcc3870f760e1c143828d0372056c34780590ba617841ce839f0cc6107477b83a8883b056c3478499083e1d8c1ce839f1dee5ce448e8977143615640fd865506ae07449cd988e875356ec891438780461784143824502b61a3c085886c870b17ec1d942539472094c02c839d073e176a129c38504a624a451c80592b4a06e40ad839312324b3c14688d884a70e140ad8a39070e0e4c0dc825303fa57b443f88a50ec20ea40b0816321d6489c48d43a99472056c0fe95ed00b256ac0a0828d02b623fc9dd897e84a70e141c381b902b61a3c1468252870f056c02c8a390ec656941a781fb149e0e1c0a08a40870b0ea400e8015070a023c00a80270572055c124891d106e2832124c2490f65)) (q (ReplayFast.packedGroup 6 0x2422458c28f116125c61f88f9c8f6b42743da496f867e4eac9be879513c622a4913406980d255da4b6c56b2e5125ae945848f12d65a4c3a2840b290125ae073928b091e5fd42464969816e49c235ec0b50d79259e33986571155258e838824f2199257e077802892b7073c0c6495786aa4e3a4a9c20125a109be33c826e92a32ea45e68be527262fa24a6c141061a14340b195ef0705251e28496ce8c5315ccc324627809648122e0c6290b82189a447c02f111d251630a974c802b0054bc5493f802a5f62386c0150e19068600a81a092770054bb24939802a4dd249bc0152d8924ce00a8b9880db00540364931802a5a2a497c0152abd038e00a80e292570054a3a4929802a4972491c0152559248600a92cc923f00548ff466b802a19aa014c015005117a600a85e8868f0d64a9693990e550a5e1a38296923b19e4ab4490980b20ce419f8233135a271c0dc8363127226f448489b09237093c12d8f42922715849fd490da06a09347a5490983ea15ac8128255273523f6372852b29a507960f181e48ccb07dc332453b8a2e14ea21ec36108790d063af8340906f0d6441b4393899e0e4a473c0e730b12356035982691a71114bd848bf8be6398245dc52b2eb50c7613a831c91630dbc02c48698eca5aa2433c6bb1fc11a6e094869a90b317ec9c647f98be655223efc2032fc50a860b382a08f6714a4b27473388be4992385c46f01951ba604d9438886b1a0c21a40ed802a098419f80ec817f00d405f4677869a586a332c75d27fd14ee0f892e6887b02f4b08434383e21cca18ec63d24890bbe35992be85c715ecb89426389ae5c1a10bc19d0e15066e073921e831f512493f826c82330cfc130829280b30cfc1088021041e004c1a18263087a01640c782ef05c60314b8f866504ca0c1429d85310ebe245411988670e121ffc40090711ea249f43fa889f006e4ef49d3831d0e4a23544a781cd0232066c703842b04d6085c8418677001519961a182e30026008406282ef087a098c19f820f0cca08cc7a886e9128202d447646e9867e08cc48a87ff24fa1fd49de9351274e2564aae894e8ccb063c02c86e904c50b8e0c7855900b2098c19f82e32926199411986e9921224f2332c5d50bc6198c02c843d04c60d0c107908d0caa277c4b089fd274a513c99f42e3831e0164131833f0a7608cc14882e28a7724f42bb89da860b25042bb89f885df10f410796e90cc90b8e02c843d04c60d0c2ea85e3041e198c846865510d229820c7c059087a098c1a1833f0042083c009818f128224f4119870928a6258417188bb2e3d0b8e384875f30a6234c9ce418f831e016421e826306860cfc10782e3139608cc0cb93a721121fec3fc87f50f621f7c45f97710f6623b44fe853b05dd0b8e131833f267e1ffc400927d0fea1f549d38305049e0cfc131933f0ffe49f440087d50fea4e9c182889f100e1ec402c843d04220084009872b0d86216445880c50dd20b8c8f8899490b310f4131872b0d86016442c824d05c62652458c43d042217542f1820f0522198cb7890cd2dd2042c161843f08d6376a29dc43d041e004c073982b25da4c4c3324305831e016421e833f0baa178c1079089277a2744182908d04be198cbf593170dd10c1602c82630042083c00986552e3e277c06293133055063e1a18263087a01640c7833f1282256449e870704664d440ce94530ff61fe43fa89610ffa1f7c3ff853b277a245420c982b129d063e02c843d04c60d0c19f818f13ea27643af82332cbe096cb7b418f80b210f41318343067e1c1c0cc818f139608cc9d387fb0ff21fd43d887fd0fbe22fcbb8853b0f6623b420c89fd30560bbe9de89ea831f066421e82630ebe07d44588df280b30164108820f06621d040dc8263031e156499a826585de15dc132418f8422083c1978305015601640c782630ebe06441988703037210f46f988fd0522239a47ed39d03f6244a182c91b00b3063c131875f0422083c19781d706621d0438181b9087a008400980c5122a5c7c400889f0e5215642de805905df25642af895c80b31ca402c82658ad629520c7c211041e0cbc0c88305037210f41318343067e0ddc010820d002627d44d889410b3215ac0c788ed018a056c05a8eb71e8a0bb47b1418f86860844107894104c606e44fa856b0b320c144d883310e0610f4106891b031e23f421e82630686083c132908d0caa0a444fe426586860cfc21e826306ee0844132829113fa1d6c32a8729219a243445f418f8422083c19796e901560d0c4a08263037227d42b583051362075c0c883310e821c0c21e833f06ee083423785bd2196422482489f905de09943ae818e923710f42ea85e3041e54d4b78443d84c60d0c1ab83611281098e1a18a0104c60d544b24263867e0d0c5008211041e246c11989e303720cbc1828a5d0322271c4b2859903ea10f44d4830704c6201c1c1491b84220834107902f20e241e417487bb138d24662b5943684c70cfc1bb8211041a083c18390b9207641e4176826303a9245ea249743120d0bc63ff927d100e0ddc06b81ff11820bc40ea49158ebe5d0c99f88da92231da42de490d85de2232171c211037e1cac09882e2921315f44ea4905907a4f0247fc56512a50c16108820d041e0cc41978749060923f6817824f2095219e19f820d041e08cc1a5902e8687) (q (ReplayFast.packedGroup 6 0x243c00d815b1352006c01281f312c9009600d8059004a278c0dc836312ca0cfc06b8191026e479a0c8ca5d12ca066405a805906721e3c3d581bd0ace237a012c01b004a065c4b24025867e08cc06b820f032238a419f8377042208340ea815d004a0bf44e34191867e08cc02c83390fc21fec08cc26b0e724e52012c1611259006e00d8025067e09841498025032223d448586550eb60cfc33a815b11c6016419c836311d204640e84191921619543ad833f0cea056c471805906720984149836311d2236c2bf81d0804b00940c887b5032223d414788ed0ebe016419c8907122e15cc1018801113e196447b4191851e23b402c8191042e099448181b906d5099602c83390ebe245c400889f120e080c2af825b11ed085e0ad88e3051e23b43af802500b20ce4108955d11b6245448181f5100e2004383856b03321ec444f81bb0262214a0c8c28f11da00940c889072aba236c812890283230a3c476802500b20ce419f875d0712080c40087d5113e1d9c94e864704be23dc119855f10d9006e00d828f0e5e056c0128059067e04640c88363042e1d6c4b089df03e602d49d3940b302d085e19f821704ca5574182896113be298405a93a7281657ca182c05906720cfc33a8655264a07444ed4217867e085c4b681990caa5dc44ef96150f51085e02c8339067e258410b893c84cb016419c833f14b2276433a865503a1064602c89a506da24d43ad8655037225b44cf41198042004c06280250baa178c2ac88bd04ca10ac89684768037046400d8191060a1d7c0ff8059067247dc4038795067e035c1068ddd0201064608c801b00b20ce40c88941271e25720c8c05906d606e429a833f01ae016419c890880371cbc012802100260314aae867f003617740c8894113ea06642b597710f52219499c84190285064602c836b06de0ce4108820f03fe1d7c8fb880710021ec444f87db12b202d43fb89fb037e04c442981910e060cda429c7270d860b823fbc059067215f446f47db83fe1d7c02c83390fb64e6c4b688fe8fb7083c9a947b5afd65e1a3bcc19728111cbe10787b48c2302d4a2145e787d63bda178c573271d0bb67bc82c31ec1056e2f3815b05da0bc41078efc85db0bb42f3c02100260314165815b0bce09340ad821105763db22f3c211041e0aec83b42f18042004c06242ed82b60bb410880210026093416180c51ec10bb6108820f20de0b0c83f4299833224620adc2b910a5050e3b4921f0916076c918852d0a520faa02bc3f70c490096012805712ca1d6c02c8339067e4c3432a9227127a228c0dc889f12b223fca1a4057804a015c0a188e9067e4c34487414380ae00940f980b512dd015e0128057121e07cc19f80d70372016419c80b527564d7c3c787ab140229741b189a92542292202bc02503720cfc33a805701ae505a02bc75b00b20ce419f89030e0e15ac32a9296804b056c02b802500b20ce40a1829905da250449e938f037209944b242ed8402016419c833f016a4eac3c9887f100a4ea4a248a0085330cfc02c833913b6257405a81b903e64eac52a878f03321eac47581bc852f1eacbb8415b80ae009402c833911b6241c47481b9120606642b0815b06c6243c471875d28420b4c96a415b80b20ce49c788ec80af015c0ad423584665bcc9d3415b804a016419c833f11b623e448381f7032e08cc9de87e10fb622043fb93950e5e23c42d74057804a0cfc02b8a2d12ba08cc0f980b5277a4dec9d54057867e035c02b805906720a3c0ad894f13d61d9435e415b80b20ce419f823330de4ef405a927d263e25020a1c28f00ad04de1068ddc80af2584485802514c228c453380b528890096010833f04c2006c079815b2d3228c4533890b12c207cc19f86790b3a016419c802500ae29640dc89df0e12065c05a93952c1e4eaa02bc90b12c207cc19f80d700b20ce41bb85d50bc60664383856b00ae27f43af891511ca1ffc0ae888d0db20bc449989c280af016419c833f06c6277c05a939524e21fea012ca67121625840f9859d067e035c46b859f06ee179c01280210bc6269409b837904121dbc17689df032e015c05b8a1f028629640d4871703da05740ea87fb052e5dec4e1414384120de44d28a670b3e179c2ea80130b121b5c521922f2831015e0cb81f30b3a0cfc06b805906720ddc07f94410f1a1e3c93e87f5106a1eac9de930129064f04c0b81b7046a015c14c856b0afe050c3bc882929ad0bb60f9833f037229640cc856b016a5dc497e93aa826f2694533890b12c207cc19f86790b3a235c02c833906ee0da44fe81b90ebe245452c9361100e1ffc40087070ad602b405987b10ffa20f493e889f111a1c9c394813724ce4ce49b993010c221a947f2415b851e0bb446d815b11da243c02c83390042083c00980c506d606e448187070ad64d4c9ce42ed916201640108013051e03141b581b90a6a25cc107935305da28d44a7875f12d914d619f80d7128228044fa81f3016a06642b580ff25fa5dc2176c20f26a6016419c833f03fe25cc176819912ca24549cd88070a6a24124b9c33f01ae016419c8a5d12b224263af86bc85db07fc19f86790b3a016419c83770baa178c17689650ebe245438388070ffe53ac93e888d02ba4ef436c82f112662422176c1ff067e035c1bb8211041a083c05a8f5728823d947a382ed0f76) (ReplayFast.packedGroup 6 0x308a700c2cb1cdd28b651689728a8f0ca42a3985c9bef18dc0544df38c02289a30dc61b0df21b9c11543278c820c9a6f4c7152b71378e371822a9bb71dac2cf4dcb92b203322f1c5e30baa198a517c017145d367e920933c864f0c9c1214d778d6e4ae26aec33706d510be217921e9ab738d41f44d57ac0661145c74d4da4de48da67ec76b1fa9339e03483ea913b22741f44c17922a24f2602c5f32e792fa63a4832306012f960dc86f8979b1f6c6cb4b7396e63a9c20096d4975301a41f34b99863e490251aca351fd52dce7c38f9107f63a925b0d36d0b21298628b8a6095f3136c4c24ac9930a137c83448df993e237c5b14ac7958e29e41858ab694d318d438785e894cf168c37685e894cb32c45bb830919ed298e5678ac928d62b2a4b8c9711f0e0fdc7c8497187fa25c2484c90916be35342888d5094c3143457c49099212145c2868d5694bf07f4c234a5d8aca356a52dcd3500f22d8a52cc55b0ade35723fdc7fb0ab6157c57b4a5783fa29c252ac56f25e9294e38985e8855b0ab419b8715095d294649692b8949f3ff48054a4d9e663d042218f36949716d41054a498cb25192523cd53171e0c2c6824a419dbe44841fd91108ddf1bbc37585e8947f1c3451ec1a10aa928ee27b92de9473177c15b463f8c7e1d5a51bd20b0df928d616090c08c8706e417041c18c864ac40dc81c094673e5c7c583f31f5528c631c85e8945f007c0b849bf802a26fa516c32503d928ae27b8756938327040f64a2986c22d9a513c97b0cc5289604f80f2944743d41fe90fa944300e44eb4a1f943e450c1fb913a943f0fc41fe9148943b44f48a783f3228d286e84d90a8942f3cac8b58eff07e63c3250ac767037224ec37c4a13817a02e454449e5816a2f82011c02313ca44ea508cfb71d5a3e32507d21f2eee3bda14dc5ef053528364bd86688ccb2a4455f8aff0cca2c0a505c2150c9a1ae417c897b0bd1282627a80270b19281e0bd8b14940b085432681ed123e24f2500c7490e821be24ecca0113b22f82500c35706aa2ff24fec4ad0b1d27e64fc835706aa30724fccd5506c22f9a4fac3fb2bc127be5fd83551a6d27b616494b093d705c40f649e78c0219a24f2d14908023bb24f1c4df05a654f24f0c8bf13bf4edc2e049dd8c1a275a4dcc9b922a5276e544836115bd27661b08d3893af17c4a6540c992b203224ead4d30dfa180449d49d3824200a24e8c10d020a07b24e7c05b2bf9273630294bc9397272c4e68a6f028a29aa4e6c13d02822a124e5ca79155604ec54649c9855208fc01449c786de571c17049c58342154a4e1c11505d2378a4e0c12502e126fea6482e092a325445f049bd8bfa53a2253d21910825df400484a693775e6428e49b985a63fba46dcfa71117096c8e247998d720aca3a6c74d1f3e093484f474d849e096c7aa454b8a9607920a6c70d0aa900d608b81b1006a1d343cc814c8b9717d431683990a661aa444585cb10521dec46d49b784b226d612b8fb8936326c416482bb1fa526c67f182c1217526be16090e0935b15dc2af8bf6833f068c0cf80288df71bec37082b29357029421d49a9a20a05fc7f949a7ae3a58824d2c51b2ecd268e33a96d6934351b4b524217853e0d8c10b499f83321d6c1b0856b286a4cdc97c499d880e174a4cdc5ff2bc526660768282932b09c4c114993857a238a4c8c06700c607b24c7c4012a79262e02a83fb131526362f79206931705ec017807e9313043c0f64987abaa12ca4c2c985130e407c26c8ff4930f13042618ffe930b5b8c81449838cfe487c912962481cb1c241a680e4830b07d41868184930356ec6b586591b1d1abe300862f279a1abc35881d10cc5167e372963080d3167c03449458b3e25120e8c59f03a110762cf841c92ff167cb13497b8b3e61224bcc59f30b525de2cf982092eb167c91749738b3e59b24b7c59f302925962cf909692c3167cab249598b3e59da35bc59f0d6d253e2cf97729283167cba7493d8b3e425249ac59f2ef51ae62cf86b89253167c494492d8b3e51a248cc59f277d245e2cf92b2922b167c95e490f8b3e484a485c59f242d1d5e2cf875683db167c0f6490996c614245b04907a44a4fda482c59f00d20fa2398d4670e611bde3b485290ded240e35a8e9091ff00c4a7648f996e623de284851716dd23d66bd8d770a222db2478c03128ee4a240188de891db0a1412048eb803e091a2cfc59f2a4a3a1a474c2d50e011d3690c88410e99009601285770abe2f12471c2e92f01235e2ff82c911ad237e1848ce691b75df400484a891af37c4af148b38be200f41da45a19c1617fc9c195e28b3f167c45995088b3f167c2d0837511ae156c2b28c2891af16842cf8375184a15bc61048b38b3e16844598c17183122ce2cf85a12a6122c63398761263249dc34b486d81b219cc9b84853807653b2423c00f108d1fee578856f15f91fde1858cfc8fb74a1c5be85171b251ed60b193ce8f531cc46d18d9f0ad6301a398c7310ae25bea398cc050ab63002397c02519b51cb6a0f86a08a6b1b7c179826509de1ab4b1c949e860b15cc8fe42cd8e9e1d14343868303721bea132c6df2c09085e398966706021d0439641d18d3e22ca0dec65d0cbe17a20dcc6d50da617a20c8c12105b2055a0adc2cd02f64b8209bc2b705660b5ca364025978e15ac669401b8036)))) (q (q (ReplayFast.packedGroup 6 0x3dbc12d90fea22f1dac1c8507da0fa445a917c92f091548b67d583f31f2d30961ba856f18493a362288e8ca0fb0fbc83e52178f9a5b22587cb79016e2c3a909d0d721a20fcc872499f892e267a548c5df152146b66b68d2b06b22fc24dbd1ad07d526d64da825b136d431e86382c11fdd3fde1a58ff6a30f0b44b5651338c1e5502847d08f230e44ca5cbc5090a2e2e5a6e3cdc70a1a2e82900c1611a010b8e1718c18a3ff3eac12d91cea3fb1954a1a51f9983e143458b4f438a56020a798cf4304b63cc28fbd71f2dd947c60a2814116192f36b4b86a08fb71f6c5e6435386a632545df835919790d4e1a98d4506be2f8a1a9c35106a51f6e3ed8d9d0a1a2e026dbcdc1250236da8ecc7610eb637028d6d2a31289461e2279714a30702f412f517f87ae10b42f4516fa44a4b7a8b5c76921b216f2881c1a10aad422e092908a89fb13f427a840e95f306f4564c67d0c3d2616564898509ba2be27f8c7692ff529361648a4c949f440cb4d4a4d949a293c22584511fe12e565ca95e4a2c7560c2ef981aa0f3152c83c4f75825204947ba82b0a2c318ec21d51498b1252ea31fcb6d195204ec5fa463b8c7618fa8a1c45d241544fe29e84b0a27746d42228faea2673e2c224916ca22745dc88991b0a25b5384a6c86870335449e1b083551945445e6898d68a21b0df4373897aa1f743ecc115103a20644341f89116a2070fdc1fe91029e6700fc79945758aea2ff288ac739273906be8a68fa9035e4042889c4451f554426c1287569cd70cac73582b692571b9c495507d9a2641f45c050fba8ae48b2704c2e51c120b825cad0fb172a2e7a87dc50d308143be2b8856f17f93cce01b803b1e653056996836a962313048eb4abf983230542888b10952317443314665af6611ca1a6ca910cca0d3455f50eb925e124233bc1f1027a15f433b50898b1216cc95189149847169c61149c9841e27223dac5110f691af61aa86bc82b7132c0ad48e583ea2392841c57521053d161fd8f44826f1ad409b470f8e1e422286cc0492b89434e0fb9284a19b059c9a450c1807e51da0dec1bd0522006a85ec53d08ba173c21d801f0ba212d285cc08b010e023400d8028922b085448a4eb783e63ada005c399001523962cc88e4a163132c970509f86ae5d8a828c56b20a127ee1aa89faa13b0d34a19492bac8e24aa429c60f10a5426e490861ea12f15e46145095a0ee420c60c4ec59d9652525dbd1051fc6137c89248f78a2a23da3f4cbb70fd25e0248fc3012c8e247a17ecec5041a0bf2847d1af1f5211148ba4af9898a2be48c1426fa4fa20d413793c1046210643224939ac8e24e246fc8df169b423c59f83071699423e185830d191542366428307061a2d123fbc7f717012e465c8830b1a0d422e09481eca1130a9c19850838af615fc6e0507fa7b206fa83ec5131b3914063358500a0d307f45ad4ac9a0d22b2496c8984a0ef169ca309076a0f324b44bb5077afc215bc2b88c0aa0d71d7483585aea0eb3c648ba84012391344e689850f0a362df2689cd1316d141ce78c817b2021299e5338756a0e3058c9bb506f82c606342f2879e8e5b19b439650598ebe1b0cbed467b8cf619f40dc95faa06b508c2598de8922b193448a4ce7928a339a819c45f0fd525360fd894ca0631d043a586a0947f0f6c1ee8a3ea05f06842a84ecd849a3b327adc25704963d6a01ac4c5006940b619693a0a053077c054891ea03f0d3c5dd83571795387ea608e1ea017007c05289ea867b0cf41aa8bd8a0130a7c1975005ae06092cb0350039ede093483c4f81a11209347c04fedb09e1be27accfed04ae092c7ac4fff88160e7270fcdf5049a387a7fec1a113553fe62bb8bf49fef1d7497b4ff59ba649525c5cb8b171a157c5c84feba15209347d549c18d3627027f2c90f02a53f867c5824d21213f5e28b8d6493d7245c4f54fc59a765b3c6cb4fb9849a429a49bc9372d853ede95b944b1f3b005c1f646ed8dda187a7c6cfaf049a42b27bac37b03d93bd612c824f211526b6018948687530ea44d6968717f93ace1278eb2984b156c6124ed59dea3b527b6c24f04b242127b5d079049e43fa7b0c74328553d761b5836f053e0cda7aac03f30593d46127825b1eb93d3e37c94a30dfd3d162f98f449e9b093c12c8ecc9e97243c6fd4f45806257827a1cfad04ae45424dbc9b71efd3cde0cf836a9e6309647be4f2ba33e45e41f991ce82b700bc0ad4ef584963bd2791c2cb2a793c36b7e90b09e0f42ac12591509dff41f412590fe9dfb093c7694d138a22359a5efc25b1f2d2f566898bdf17aa0d2c5f74efb9972548464a49b5936a4572779c2571eed3bb612c825b1edd3bae7b88ee784b6448a517c241145e25ca4a0ca012ef22502771d70904b6093c7a74ee19ad235b45f885771ad24e3c695433b9a260cea5efc33d06ae2f7a689c35506c20d24689434f869e0d6c1ae8bee9dbb18d433442a985520d9a767cb7716b22c2c8128b709d970b241659016951f07e45474ec9aa66498a763c637243d3b1637783009d63012cba44ead8c6a1c5a753c0a32b593a8e0bd8f389d430c7c15885df2aa53a7600f82409d2313ec3ab4e87ac3a2c140a28b1c94a70cdc3878a529c87011cad84e4182f6053a716c17b2029382614f836a9c0f0274322499f8caa267a6e6c65528d5308e6e685770abe) (q (ReplayFast.packedGroup 6 0x172e22385ca90db1d6c4364e33858e38ca735c0a31cd50ab625982ac8ddb1a1c3764ea58ed23a924e9c75f2ed908f6074823c850318f414042118422274a518c20f1461290e00d8291148514d60b285348383083c0e0506f8a2641ba507c3ef141d28260ef8a08a5af07cc9a64eb786ee3ada4a0ce0d12812f963738be4940b083450245cb8986172a505c211141524fe300893e855b04ac1564c25a9aa309496b53df8cde19c4443457b8af6332a9e9d4e508294f264dc882d2185464e4dc95a721853eee73791749f63077c0f391929e7f3cfc7dd84cb1f6126864d086392c654f0e737913ca77f088c14153b7816a2f1a87fd59f03ce5162158d2650ead06ce15990ff056106be0d981aea767546c46c510fa19e443a9d2d02906014e66a9188d8a72b0cb43ab538d82fe060c75d52b583fa4ad2969c21f052523669c688d8935702e454242818502589213dc27b052515764d592d32fdd0e4e1c9855d19953e060238e0302ad3d6e7ad8f80a72730c465c8cbb259e2aa29c6c25704963d5a9c1c8ef22cd4bf611695e894cf4bf489247438e86299a9bfc20115494a1694282cb30bd4a16942985e94d3180c20b493394d20cd2377c6ef12654deeb14822ea6f3104c9bbd4e5045d3f4e245848d0e8a3f4a941d28325be0a0a3aac1eb0eaa487a9bac3fb23354dc61eb86870915408690f848d0d0e0faa5b0d02109ba130c806436996c20da24e7c9cf011d478e497921e84a700ec01b8f38836706cc12951d5a04246e42659010a043405c8df84c523992bee81091e3099647523fdc7fb15f54d8e00895d0a0f313d42799078875b17c41d6536192be12429afc12121713ee67dc8fa8855f0dec1574d0f8342343a9acd53319061402217c02912be10ba9a9c61529b14d460ed9230975316945d4534b80d20f9a863cff32026100475d4fd383b616f20d9c1b3036a3ce215fd0c7059e0afc7e9516f8e724c2257dcaf31602159457d4e918d6e3a42884c5b322111cc68b784128ac74cf491b94e485c71cc42b182e2a69313c4259534789e24b7a197c32f13094cdeb42933707fa100c77c5337a2ee0ffc78d495f81d6257a98fd49d0d954c5e0318490a62747448bd84011e3d4c3e10096d0a617124407597eea43b422c4b746ed87be1bb28edc517166d3a46960853f1d220e1a8c9c0a90cd546268bb91bb098e47428becc1b17ce2a3446e8c0c8ad32f0c6598569199142ce2be856517ed32de2ff85fd0be6464a588d61f0aa10f9e296852907cd1ea66bf8bf50ad635e21c3c6b725750cc61c383308af7333c2af8cc88abb33242ae8cb2870f0e1c2bd84d922f915ee1c38b112311156e2ad856f19ad0e4e90e8cb70ab632e2171c73105c61ea2197d46d2d4a0cba198d0b30726463c25d91da865f0cc419786bb2bb1158e3d485630af6308252eca5d1abd4b5e61485651841425684a97e0a43b15b42b18cd2a35b02dc07e5187a43a23ba533c7490e9e1d4453349ab8c6e26aa7bacf75056545f6261917c93432684a64502b887e5fbc2c6908e9373461c4dc4ee1a70a423a475d1ad1dc1190681592d7203a131c7fd432d8c820cb4475896e9a1f1c342ab433d867a343c5f1462380a6183c31152fda20a131c88d4b8d936e005c00c8b8c8c230804308529793ca4e3c94b4da3a0ee61846d146cf8cb21b3a97cc0552d214bde1b582d51bd14a867378e5c9233093c7e547c592324a8232dc65b0f893d3600895a09d5f58945164ad194262b42752c6e52ba528a65148f4d161128a61aa8a2882b717bc0ad4a1194224bdc75783fd1d494bde1ff84031f213e7621a8f9c95cb2f9c6a7856b1aa92aee5468af10ad62bda3f8cae915c22aec55a8ae30fe22b9297ad1bd09924052974c4752557608cb86497989e625e25a6d6cf1699285e50b824f2b69423637192aa990b32148468b5906123382719c2bf1c654b9e1eb83df0a5d27964f28ac2a5c3487c91780ef07d54b6e1ab93c899ff351467f830b17091fde3fb8d40a5b334e45bb830b19ed4b563af97da9e9b0d5c58d4717865a1c5a76acf4d1da90ebe40683ae950f5a7cb598a86a053079c81452d3814207b2968cf5d02e14b360f98a7ca56b08040fb8a6a9ed739bc8854eff9dfe09647b54b4b860e2d2a774cb7926e62c92311d2b50c453ad677482d31d6938de16f8e3705c923e600683ea91eb23e447a52bf81e6243a249cedf02fa3f8a189c3130926084a95ed2bd017a02e454652bd980202d457047178c821c5a1f2d77707c9497e92f90baa5670e3c1938756847b08f41415079a0f207b2956c6ef06050f96aea83e52af6186418152a38d164a8a955c6e507d5421e8e2824f21493c367868259049e421a951c0f105054a869d885e8a52f2b6c05a8bf8a1270034bd44f6f8c721dac1c8910d212625ba779cb830caa2e124c3c987299137ee6fd9533023e04744e892629ddb3bb47798f6ea5132dd432a8b76a3e756f46a14dd9871e0e341938dd92cba47cc3ab82fb14592e360d480688da3026c066450b8a162e32365c6d10b861b2a93bd47324ee555a943c6550eb625b291ac805114a48d2942c2d121ed242e082890aa50306f4bd6527f952218ba937c09b24cb09d4b375067a0ce1a52930d07b049e448a92fc2c322494976497819aa4b71ce4a8252458dca534a91ac6550d2943fe09483349edf) (ReplayFast.packedGroup 6 0x479c5744825a8be1e8c42b8825180657d45e74825aeea5b82202d4ef10b620942028b691a5633b46b381f919d120965628a9b15c62ad457383711049216e42d87630ebe369242dcd430eb63512202c4051a86314c69e8ce306ee2092202c371080a2e0c5be8b25168e20962cd86df0cea216c9b44405a8be517467d8c3b10d61e443d1882510ae1014b6e54ef9a76359467c8d9915c20e845bd54e78b9a0f0423a54dd954e02d45de54a9a8620b925e6c76d179950ce1318afaa5434aa4c1d8644a437010408597a2a34f14c4bbe51298806481c90d94dca21f018414896a0a16f0aec8744cf39d5233cc7d545758aea15fc2b98bf88aeb15d46c64fbfa16e09347df510b9ee206c47f1509ba482282caea45a38c0201ac30e83eb09ee0fa4a73820d0dea25ec2f486b10d6a168c34588d480cb4cf495180652865372632f909b0379308e6118dc89e53463479483f5234d441e2008f14a19f1d9c30d4e559caa443c89a4e559caa44a4263910a9cab433c26191069c674b3c66549ff88d6598a1bece0d29de193410a95e3045e0234a54868f07de0df488083792946397401f89ff25420ae47198f811caa10fcc1652a19c8a4a82af1c64d042a08bcab2c0472f55170e20185c70b861892246ccd905222ab204fc09f2ac90a06245828109195786138822eabbb3d443a683f30ee9574e63a8dc11b864b3c57b41e383be078c51647e98a661fa2ae8c08d082d57360d084b4ab970ae4a3789b8a43b1dac1bc95fb19fa48721d3c6750caa0e9a7ffc74b1ffe4aa2a9fc6a92a7d571623795bf93ce18ccadec6011dba1072addc9a72b264cdaadcd33d28ae4c5a985d30b29c556d622f9344ab5b007c0078239133156ae3029536ab53235499e4e4185923902ad1c7f902f6568aad2c3ff2a7939862fe80311cc1568e9278080ab4301140308409011d566e30194a0ab231c2cabdc46f27d955de23486668f371e6c0a44989820e2622995c95f265503e60ff80f891f30eec1de85cd11f108861108292a4470a4c13b822e9457488c951868b14564cf2ab4ca5103d95596a1c82810ead533e2fe82cb299e084aa98c7672a61558ea6c941ea5ff07cc05a92fe83530d8c0d4555fb0c6548a834d7b507751d3e3a79068aaaf14b44aa9857127555060fc886c8d031a04b2449e993d2599c38982270e822f924dbc1630a2650ea247c769126a0df4b25848f266a5f0c2a1933d136e27a419182fea517081c945916b2e0954d629686fcaa631be435086e10dc606f2a92c5592ea54d46294928ca0d3149c1ea975926a21242796c0d9252617943c64ef186de3fba3a7c3d50e8a1d3c29395cc876f10ac239940f26e20edc3864a119422095c77845cb8c1e172a158d4390561350631b958c96973cb41278f4096772d2c59d4203840635040fd8b808407080c83455219a822e041868cb8aa130ae49e4531fa63e26f2643c30b061a321a394c75f0e515416245849103ce1572a7dc2d510590b161629590a62f539498b822aa3e7016c0794ecd97f62a245f988dd17c13a7e74f82571d993bce8f986591de553de0ef8082a9e7071c3ec407d80fa486c7274b6f96de2cfc0fd8c9ea9d719d4455516bac9645aa8a6c09b27ed16462c882e3229953a6b97951b126553561f4852707d9532e9558476a97b5cbc30185e32a36294a30ac327063a1d5a067c615019d475678f91d107f646825b0cb6123a95276bf395bea92b472c12d8fa89de7195c6b04cf387f63e5a5b7c1fd04062cca524c29114920a447794b45ae5e0532528c4f514a11c5e35c87170ead05966798b6f02ca2d12a49d209043b183c10e5489ab461892a43c25b20c951fe65c856d271e325211ec261067e0e7411e81b8a05725141f5458d85c651d221dc58d205647d20f2c0a508760792a3ec0932ef9487690e82e0a8ef3f8c88284c9223551d68e48f192e16466aa34c4c32375519eb0082e4a8cb08340358028a8c3467c78e970b239d516e12790aca8a758dcad7892ea8a31814be0493380b224ca7f4d10b07463fa20a8c85702a1513e69b96cf1b1515366c696cf1a7110ee2a6843aa45716ec3ba84011ea1407e16b8a5296e7407c5fc402396e6008a80fd6cf17c12dceada825116e51d0e65092c719b114163a185048e1f48ac387434f869e407aa22ccad192632ac4898bbca30738241b74d879a6a35c462f8bf91b0e460c6c654438b761dd41fa874ca8674cf414192a32d0150b61439822a8571d243a08df2a8433d442dd83fb0e99507e99e822e94730c7c51c9612a3070384472470f8e1e17a2854c65923053d467a894888fbf473c12790a88e3307b48458e6a8d231a4438c47998fbe1e62a0cc7df283207e456552cd83e24b327afc24f1ebd50663ef879916c516c63ae85b0a827073c07c5081849e4202893c43f0b29407e893901ea2670f549174cb79f5e0b4c79c4a57996e44ca3ccc20114ad0abe15787989fef1c247fb51338c8244cc7e3540baac62c22a04c4c5220d3ec67d88082a7ff245411553a58dce4e929fdc60f29194dfe9bf8c9e944b1d5c30f870c8adb15b46658cdb0af232e22b6c56d196615bc65e456d8ada15cc667427d84fa28929f1c93b08f14d363b087b49903045c2628c80a57f08b420b4cd3aa664afc0a9457bafa21bd4379897a8ab715ec2ad8cdb0aca334a5f2c7bb17c9))) (q (ReplayFast.packedGroup 6 0x1ffc93e821500360c341858ca919e2087c96982270dce1d9c62e867b17ca1d5c06b82670e2608cc68a507d93a635fa1fcc40307f13f6e56a80b517e933b60ee95688d83026caf0822f2a7609049e68dbd13d254ec2eb8b530d8233b416e4dfb882a54da6ded53b0bae026c120849924ca0c941b186c1126a61b41d581d903ce37ea360c1dd045624f408680de89271b049c68492984b36ec6e18d53204a306a1bacc25251e0dd4a978dbc9fa339bc8c64dfd89b637f27e7c2bb05923f6c7e783f31fa1408605a8bd6907302d45fd45e58ce64c442f288391142215cafb869692cb07e49c8492f87fa60fa151d5290dce1da4103816b01ce123c8108965266a1d2c34186872b5e44fc0dc82a3125d2ee60fd8bb8a03f4e343604fdf83fa07c46034c31850a30c2746c1dd29a656f423c431984620c6273dce7b1d1305547f74e8183ea2d6a5a3cb37060e2d1a643cc872fd939ee73d8b7b23e22cda73dc13b027a32ca733d2f30e4915560ee84f105dd04be09785552e6d39768bf91e29c9712eca9e4e11a9ca48dc96f4e0da03e0daa2f3c3ef0bcd0a06a2b98230501381623097a09bfb136480b49e98dce27a26fdc1dd045a028cc1181ed022252e443b9645013645342eb8a05127a012406182f702de283c25e92fd25be0a4407a836f13020ae4a304dd587020d3a69ecb4306b22c1a394c56b0e0e200444f86550e512dfe0f981bf0f5a1ebc3d187932826061a492cb7f17062c3453a9287170911ee025804708f51e9e6fd84268ea307e43d3943a8e8f096c8ae464d8802473a2bdc57b03bb193410a822f03ba1d443a38f4e91671fe43e388910592137442dc71d0d950dfebe085d1294d0dee9fc892486cf0e640498e4a862f22ccb55940a83d3117469e41dd9d120c5c0f481dd06fe37f41b3885b1ba90d9e72e8367057237f401c864d0c1e3a34a468e81062e39bc2d083ef07e6383416d8e0506f614ba702c367062e193410a822f1cba0ae46fe8e8d1cde383416d85a107e60fbc3698ea50e8e07747088e670b7a1324a6c94e11cf638741ef437b9c22399c26484f11cf50de62f8940486cf0de418b837b06cd0c5e18b86471c0a37f270fc1fb29d538160558e1e9beb10fc333437d80a600cc2f8860f0802522218bc3170156096c70f4317862e0df46fa82591c09395e9b181529bfb3f7c6fe4147822a051a70fc2571c3e395a819c6b3294d3f7e1be83169f6b18044ea892108393dbe2788e709e7f09641258fcc9bc7378cb7f4eaf8806223a71fc4f11c7d0ebe3b883ae9d3314f474c4e6b8766203c3bb881311221b342e392ae9c7f44fc00f97bc9bf714c425a4afd82c64802131d43304c6137426291d680fb0fec02a807c95772aec549856715f9378e12c90809233246480a42f585ea1f726d2c67504d9015e30680569b4752842e694da9b0311ac0654d3da17a2064007801122c510e62fc8841115a34f2050c0a112be10e21e9c7c10f8e1dcc44883d30b8e48426a2c2d72a0d350e2fc8de7224134f632c8d808d9f0b4c2fa86a9099643b442088ad0d9d34863e3889105a654fa524c43f149124c63dd89308883136c22041eb873638fa04fc1eb013d078e0f081e28dd70d8485442a38dd60a8a196c7410659347e046912c9a3b081c8b54411811a1042494c37d12512a6e2b78a9a8f3350642d3879899f707dc966427d80c609f2676c1291cd533a631c92e281470a4405145358a6a51ea671c6351edd31a649792e098cf5efc9ac497992f235da629d2f706dd30ee22892f48f8b01643e24a5d86f24aca504c5271411296652c8a5c865b1d2c1964b5386fa37ea574c67f0eda122c24891ed03b607ac07585bf0d6e45842798e1c879f461c1e74ae78856066a3dcc87924fa22141bb87b904da05749e34ae387ca50a2498c6e712612ad63b486ff1fe2378a54dc1fd0a2e3f7a459c1f103e607d453847439e7e1d0c80b84c51f691d0e26184dd1e75028e051954b0df9028e143866730465134a8d860308e618e4122800f2a36180cb1293a12e5e199ca2685072a9608c42ac953301465b9c45981ef040a08bcc3189c7042a0d3ca848743153630b46518c9f0cea09a43ad931d0b592a6e9639327186a1ffc33a93ee814718e41229533014610fc9d094c1011a0a344c495b330c605541b7834f137228749e148b38c724b8cb65485b8c7253047574825858e39ba1d3c75b074d1a36319868c86a3615c907418583f60d44b8b81848ef3180c81947559d52093476945dda8b6474a220c44111650f8e018803b1d750f7e9b885cd07820f7c2eb85cd0cc60f7c343921f01d6122c1f1819b26e2489430485dd0bb2175c2e6868f256e4f8c36b82b9287e023c015872704261f0c3bb86211fd51c9e2f985ff22ed0f7e343848b07c6066c9b896a107bd10166d1909487bf4dc42e686870336122c1f1921f03b6539c1df926d0c3a175c0f385dd255a01bc06883df0c321d5491285d926c6101483e868709160f7c90f85d925ce4ae495497c90b2a59ea202c3c526b61da45e685070eae1be42de87030d86156436b8405253e0d8c19c8727104a216c6908c6918162ba43bc8da490b71d6c5738c6718122e0c68f81f9046604f484e482598ca36646cd930d1a391c9e393885710b6517c4128d932bea33e242dcb83164a2e141d38b528e4f1e4446287271816) (q (ReplayFast.packedGroup 6 0xf2a0e9d4cd03a51cd645f8e4683a70a2472f869f0d1e391c01f8e931d1617bc1658535114e183c7348e1b00d6186a0e4d44d014602ac323873d0b3a16640e481d30e6a20dc3338467244a202c57692a51b5d20de144944c90175d74051870b26591ece2fb8e488f4b110c21047a1a67602a23c0ce0325710bd617a88c08e6f23f43ed47259b425b3c779450f8a36143c5c44659acae32ec32c8cdc8e33019c1128718867738dc19d4723a7323cc233dcdef095d16bea2b82928b573bdc2ae950b0779157677b8e652e1d14d66e988be882347d42ae908e835b07fcb9f40fda46a23ca056c0fd18aa06b4639876316520c0454e81f918ea0d5c4798655015a200445586c324b502b60568b2901fa31541858c3d0dce1be437e87690a0e5b3c63841ad81fa315459480ad061a30cc1858c3d18ea1d7c3b3833f0cf624d438186e708f21b0c1808a9d06ae23cc400889f0e4a191c81840fd851e2ebc63a8c730eb60c0454e8b2903f203f463880b50caa4a1c4368c6f18d6557439b80cb0cce30cc0aa95d681fb0c04aba8a9c815b06b463880ad18aa0c0454e8b2901fa317428d84112eae24da208c07903f221f443f87a30f26063410bc1cf12c903f60d68c71015a31541808a9d165207e407e85070a5631b40b184110b56456c43e887b10ae1fb43d58baf027604cc61980b52be6311c29a8217187910463918bae81fb0c0454e8b2903f206b463884110f0216bc43f8793175e02d407e806f0dfa105c88f94d11ee11e065d781ad18e21c8e2bb8c74894304ec7f144118eba31d20d6c0ad18aa06b4c078b2906022a740fc80d918ba01e4837935118d906b60568c5504121dac5948301153a31acc078c5d035a3194aae8c75246222f46378529175e15640cc8c6d136e0a5c3d041ad96520c0454e80ad18aa603c62e8079082214a40d6441186022a740568c55301e31745948079041216fc6398c75082206b663689b70f4a1e4c0d64411815a3154aaa855906022a7459480790eb6194c5d791ad0f2a22a4991875b11921c8c36186f6835b02e407e40ad86022a7459481f908220e0c40188070f461e543fe81ad015a317403c89b718da4a4c07e8c6b0942319405b8bae894355745d787b318ea31bc24a96b8815b0c0454e81ad015a1d3c63580d908222ca40fc8383175e201c3ca9818815b06b41808a9d165207e420883831002227c4038c6d2a4a2ca40b18baf0a5a1ff43d8897d06022a743c08969015a02cc6328c752f6e1d7c2c48c6f03323b6cb5c8707106e2394a1b81330942499c9b286cc8f030c0454e9271175d06b65948c7110162ca41808a9d18e2269462e81f908220e0c403879511021ffc434938f035a31ac94a83d503ce31d4178855f18ca5b1c63741ad8b2e0dc41808a9d165207e406c93d7252605dc3c081ad175d24de1478c728e6f0c0454e929f175e0d8c0f98c75188e02d4943865518de4d5caae857f18c90c061438300860f1cdc5a4830716711cee83e80288e6f0c341858c8886032bec1488c730ec62ca40fd893706024c9c6388801113e1cdc63294bb2292156463791fd18e91cde57d8b2903f60a446399327100a229440188570ed2195c4b396bf18d61cec33680e729021244a948507078a523c636430196522bec1808c652d9e1cdc28d8c5c926f104457d4737852231cc32b8afb165207ec4b396cf115631ac288866d305231b2180c7370602317239bcb2915f6146cb67841186ae31d2180cb2915f60cfc0468411061a0c2c6198c3d0dce24dc1808c7530da0a546238737175d104657d8b290822202e6368511175e202c63a441195f60a446398763165207ec1c58805114a14ac2088c6b0ce6556463a518d86ae22aa80dc65526112bee146828718a909e613c829284c72bec131901b202d461e12d8b4aa2ff408c12d8f3ca2d71034aca46898d120a4a18dc19706351a2634493be874332645558ccd16720e846445019a1fe0a4a57dc26315f6405c26190188efb5c94018877ca2c70f7ca6c98709f6b3d1c228906483bb07747da4fe583ba3f92805c1dd2015242e0ee890aa2c307749a5498983ba26228aec1dd2b8944fe0ee95bea25b0774ade4dd983ba3762515c1dd14550ac60ee82b08c2b077430a510983ba5412815c1dd20553d2e0ee8f4a94a30774528471783ba1c5a38cc1dd0e3128be0ee8a2e99a707746694a2583ba28922aec1dd0ab942a60ee9394975307745d4507983ba41e21c3c1dd070d422e0ee91089d230774748497983ba25e25c6c1dd171903260ee80c8865b07741964d7783ba35da671c1dd19c542060ee9160a0fb07748454a2783ba289a6f9c1dd285518ee0ee863a9b9707746f94a2d83ba28b24e0c1dd138127ae0ee89ea99cf07746734c1783ba372a5c9c1dd182d26460ee8990941b077450649d183ba2742357c1dd0d5d24160ee890480d30774034494583ba25120e8c1dd03a110760ee841c92ff07744bf497b83ba25ea4bbc1dd12ed25d60ee897492e707744b9496f83ba25ba084c1dd021125860ee896092b307744ac46b783ba1ada4a7c1dd129d24f60ee893c95ab0774aed45a583ba1692177c1dd05dd1ae60ee86b8925b0774496491783ba245a487c1dd121d1d5e0ee875683db07740f6450b91ea142c28c85131b65142e2858b9292270664489426783ba34bc56a81f920fa) (ReplayFast.packedGroup 6 0x129c74582b90f825c921e9c3851cd10f2e1e58e131bca05621e5ce8b07fa166c2cb8e7d0976430440988610a390e161c28e5f15f60f2c3b98893070a397ca558e8a87970e1472f873d1d150e161c283b583921814a9b8158870b056402481c90c0a0fbc74583cb299a482c8f4881d1d1e10fc1da8e72868b05640e48e3d05b21c02168c4c92f1d05660ac82d10392553470942d19ca6095c6ff41599bfe056401c85990b2e0d14747845105a23a1426d89691bd50b460ac83451d1e17dc0e482d11cfa1acc6ff859d0b323a2c1c28e6907a63a0c26a83fd104e39ccc0e8e1d0a7a36a41ea8d7887a70d147478e8b070a39a40e482d11cfa37fc0ac84510bee1acc1d2859b0b2e3dbc278812b1c3a219c739847511a636741f785b30b6a339a1c2cdff02b200e41f98384868b3a2c1688e7d02b20e946ff85990b2e17c41a288691d0a136c0d8881117390d160ac85f1039237fc1a28e7311a60fbc1fe83f308023a0c7348de10dea0184278886720550d1623186372b06007cc0e42d19bfe05640e484c92f1e21143bd882910e2204c4678e8f05a2266c2228e730c6e279a168c5990b2e10fcbca8e7308c65e4474241599bfe07240ac83ef1cbe514430283451c263a2ca59920f1bc20b4400883fb1d0639a47b78e7d07a63a14a5a880a87a713142248e7308be202a1a2c1c91cbe18141a2815885a337842018e8a836b592420e415982b237fc0e48e5f1c2606d474281b107a65f2c6ff8e8503620f4c2ce859b05a210e460785272f6d10e66ff8e85036207242cd874f29fe300c73984532f6e3a3cbea91ed0e650b460d881c90c0a16742cd85971822307c1ea8e69162e20640228de118320b440a088230f965c9474543d3839218142ce85990b36165c1e983b92ea630444ae8c21183e10ac51f888887a716742cc859717e62fe4aae8bf6836b06d4234880a836b07243028e130b3a482c0da97cb0022004c0228e831bc205f4bcd8e7d0d6607a473891330b2a54a45878a76836b0724a518de11c265f547458e690be601546f38e4682b337fc0e481591cbe5144abf84071bc23a2c741802d02aa166c2cb82b924aa391c3e4818310c6148a0acce690392397c975843f1d160f2c40f881d0ef621cc41486312f2a3a3c739845d1d0a06d472982db009607242cc859b0c4e06440ac8e7d1c7a044cbc141b58b32165c0da87210b09046e356811b09550f361fe85f107650ed6414842085a316742cd83cc839320ac7498dff07a607241688e7d076a397c26f8836876b3a4c4158dff07a60724024846b077a3a2c1da897d1c250ed62ce84d71d065fcc2038de11cd239b4bcf42d1898e132c72f89ff1c2507261e9882b1bfe07247478e9305a2397c1da8e7d094a210445688431036212c3e586a908d601242cc83bd0f660fbc3678e8b07961c7c7098e691ca61024a7d8de129f238f21dac3d3105637fc1688e5f08d601242ce85990b36165c0f48819077a17541da8dab1b7236cc256932a876b0b4472f83d3105637fc2ce859b076a1bdc6d343b5a47611ac02483bd0e9e19ec95c87810a82049c10385a485a30f4c74981c91d1e17d44158dff0b3200fc1688e7d08720ed440692190f4a39cc232873488730b4473e843f088639cc74c824f1c510b4601f8599094a4bec36784391c260b0c1688e3d11d2394a1e9ce9303923a3c742893707a6397c226858110e6204c4cd43d39d0a24dc0e48e8f1d261c744158dff0b3a166c024897d1c26217c1de82d31d16133c74197f3080e3784734979f00aa0f4a267c4cf0d8e39a42048de090bf10fc230886f1ce51b1e2cd859708061474430885f112e22bc363497d90562d4c6ff49379d2620ac6ff84dd16a6384a1bfc40706fd20ae0e4880b84b63a3a3d9c59d0b36165c7328d911b2e1d3c6c947358a7a3652224c0930b3a1664224978d12f9133e2cd859707ee26ec1e5438590161eca0e4ce9303921cd42678e5f1bfe0fbc2fd88d3070a39ca267c73507de072474984cf081a101c6ff8e8b1bc239a41e58823103a1f2c41486312a1e5e7c7094631887e117cbca8e72899f1cd40e48e931bfe3a0c318843f08be11a41dc8e731d0a5e54267882b0ef621cc252897d1cfa320c70946319d06180c39a8e930ef239cc49b83ef0b36165c28e885d243218c49d68e28926f135ca878e1290b31adc1c392c109e614fc3ab473590b2397c39a8e930bf626dc41384d91d0a24dc7098735136e3a4c2fd8827098e234c4d28e7d15da2a7454894a695f70fcc7454aed8d3e1a747488a9d9d160fcc73449b7839237fa4d2c73510b207247498dff1cbe3a0c2fd84d3104d1cd639a8e72926f216439a81c9126e3a4a4bec5990b2e1124bc84969902606c4bdc49379bfe39cc72f85fb09be209a42cc73503923a4c3018dff1ce62164a5a8e8490b316642cb84492f2a20ac43997c11c261374bc8473583923a4c6ff83852b6a397a1c2ce8b10b23a142318e23070a137c2638e131c2a39f21c2c039070a39a449b87c70e6924de2cd85970ef621842528e7d1c7e3a0c1fe851c90b300e442c88170f961cd2413c4452f2a209ca8648e58bf639aa434cdff1d0a113c72f438587e60e14405d24b0795074e2fe8d2083933a4c0e481d3101520de6f28e129017199c21f846708de11b47148e731cbe3a1431884d9243220344cd473d87e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3004347894905460bcc2f5814306320fac2f391ed2ade092411694311f823ccc3208f010683183c29a4319801a006484993611aee53647614143a43e03bc0a142f3a53a252433485df0c6e31a2151c291151607e45f880790a0e058c7968bff1c6a4a72132c29115160a245d680d727aa08245f1852d2f12156458681f90ed2302c4e983570ffe164c93e826504d61ce43964265846208cc5ec946d1bd20dbc16b86fc831b301c132964b17e22c3460486cf17c606341858bcf2a52300c2898163061a2efc1438bad1292302c1518bff01c219542f2418d9812592c5f88b0d0d9e2f8c0fd96351006201c3d1883d2a52300c0b18513031a01bc143928b175a3f9c5ff4265980e3024545831917e214b458686cf17c61da44a5859f1fe2300c5e7830b2c6a200c42b87ed05e6302c33382650a1a3002132d12f04ca4da4898860d0d5a194432481928633302c1a08b0d0d9e2f8c3b1870d175a0c645e7945d0a32300218ccbe32c761b9cacf8319180605745df8513061a1d42386cb0d00f21b3c5f1876301ae14dea42830b1fe22f3a1a0cb0d00f21b3c5f181fb0ec6141c294945d18062f3c0b18751061a2efc6058319175a19d443585370f26085440282ff264e0a7c19e431997c6087c17f8295053e2f6419e83412e821ffc5ff87f506324a8a367c6cf18151c0639c88aa8d8f4b3c36346cf850a0a3494f8bad15160ce406b86752ab222a44518795113e2c344b28bf10a5a621c37e8559300d1b1e1428bac8d2312ccaea92568cb7424ca184631827a051459a45f7827a05045de45b580760b4c4de94ed0f8e171c44894ae8b5f130c6ef45a58d6a0b64c0f459d995651140cc8bbc8b3724d42ccd3ff045d165e2fe89bd042600c47598ec08b0b17e44de871d0cb516063ab870d2101152eaa2854a8a8b00ec2a2454b92f235dc4bb814d09e6152a2a2c9bd0f921e743e0884105a63894876856b24711296aca80412d42570c441891685f70bec0f6406380c61c62112c047044a05bc920895904210e4e2528961003e0e4c83e4543813650fa291cf291fa1147e4c4822e8a3b442c88f4505a37a448c80a91791c823c721c9c27304810b0e1c982c2899f456412590ae89730a4400d892089575f0c2d744a79212237c18683070a122cea19fc261067e248a252c2752cb9114e79f8fee807b00f43dc4449807a1a42222c03d2789110e01e8eb6887300f4a4c4437807a5102210c03d0f6d075601e81d487a700f439f43cb807a22321c2c04524150d16206972685df0174a1842d19092545a161cefb1972476c6594267a26a0b0c85f42498a7a538c574858a83bb141c37e41c9abbe0dba050c63705a20a44124840b21f6099c31b869d00360a3c05081db041612443b681dd086d0286043863701163ff41b5840b21f6388c0e48de9284604b40508cec84cf092431b82910036151413382ef081643ec147808b06de0dac7ae8a4b066e0a9485c80a12016149c2ca42ef8c6e0b464f386fc84cf150c2c942498ef218dc4f38413045e01ac14490ce83bb22f42db8527206a0daa0e4d10929c50566124929712ae34e456193a90c2221ec0e693f482a3363456d8bf91a6a1d7c08dc6bd039a27ea04bc0971b1a2fe42be8d7a812f43bc7fc8d7e803b0a4400d801d13aa1974065401d84ce046c30087670de625ec334846702b206f4a66829100360b44114915d0c8e24840ee8289051e072430e822d26f261c477b83451e9a39c481780c513b2025c177895903de1c0c21f85070d8602ac36b82b91d9e05443d48e6f21664b646c2801d1b11099e14887670236180400d915d0de625ec334846702b20774144828f289a0724008804704ce4cb409b836b05ba1b5a133c11b0c020a4400d815912420a3c3b386f312f6533433482d1045a06f430e8ef70512119c0ee81c926f22764023802b0022191c8ae9871068a1c0c304843f0a0e1b0c05584b7062e3b3c36b82b902a21ea4a768e6f23023fea0a8cf6b25b2099c395939d118a338469881511a650bbe28386c302ba077c0ec93a305de15446c383a92d1a4f749638d38868b10fc37985070d86006c29486d70f320ae41c2967313b2082c83c83450a090e162948799087e141c4ec820b018a570c04b895919da0d160ae8b111b0e0ea49ee92d91ed50b46148801b0ece046c379897b03ba06f41178dc91ffe5eea0e4c1bd0522006c11395d5045e37247ff916329c1056608d86f30d62074208dca010522074437086e3037a032a084d797248e08ba01ec3851cd23a2c084803d1d060b4472f84011c8e05640e4811b1cfa13c48198f6f0966384c4d895a31cde03d421f8e0282370f2c70983450576382c6fc811a876b0b240bd8117098a52c2168c15903920124093c407273d04267238de1007a3a0c0ac80411d160ed41c281c91cd2102c03083d31c261fe43e0884105a239f42788f6f29c2049c0958109011d0f4eab28158876b07241da8de12946397a1e5c4c92f2623321dace83007b0f2c74583d307960ed426a803d0b36165c1fe94fd07990f4e0bf8e46876b0e147348e5f079605640e4859b0b2e534430280491d0a13441da83ef081237840be851f10ba2064a6691e9243210fc74784211ce50f2e70983cb02b20f4c02381c90b32166c6418e5f29a255fca8992eb08c237847428e731d1e39f40aa843f0972) (ReplayFast.packedGroup 6 0xac129801b02ae0b3424583330572048429683ef07ae199c21f842b08c60dd4737843b806e3e3a1ebc637011a006c116839d03720b7ca9880a08667055412942cd84a6006c34186872bf606e40aa4157903e055a0d1c6fd04a605540d18823011a006cc2b81b9059a24ec1eb822d0c3d068e411808704a600ac21a90b90422047c9e682db25520ccc116843521721a0c45d85df0b9e175c043808d003610ec0d185eb2e8a103c3b386a125020a2405497b31f6e1654b5b82e31eb510ee34188bb086a177c2e7808d00364a343b58285072260dc0ed921f0922397421984090b2a10ec17187db099d1216077848507be0faa411c82301ce094c015810f1fc9208e129802b0036023c9b1806124d2207ea299360903b00dc7d4481b9036382417082e513820a9c1b5481b869e0dbc2f544b98c0a1ad425c48138c1a0de208cd27d0fea0462133c5bf04cd20466bf8d2f17ea40946bc480b803a4f923f1c1ff0f511ee61f4852b07d91ece37389388f531d7c4658e588bd71ea43d985eb081208b4a668f7d07de453c8a390f7208600dc35d96c922a616948f747b38f663df43d485eb22a20234961883a8f6f08b482547b381563cc23d4cfef0bd610241f7914f228e43dc164803b2bcd1e96c1d839c8d2310b491745eb808a5d248a885eb21b21e922f5c7a91fde52cc4dc82e522a61a448af85eb21f91a4638e84dd199d17ae3d48fef007652cc022920f0bd6454c17289b924aa22cc3cb87c122aa08b482486910f02432a3d4c045296646440aa47a5808a5d2479847979c4e26f23c0c7e524120ba4910800704391d0616b95008e2f05fc4f646bb8596579a346d34709e2539470e92248cf742e420946598c2e1a321e6c3fd240e500c1e642b5803e56b415a463f82aa3f8c29b863e8bab26ac0c643a39fd20e8ca04458d8b7e39520d1cbd503461c3c468819f306d070eb018e8883570a1c1428aaf2c7633445a08163194207ec10f8cdd0dce0bfc4fb875f13a606ac0928807195e220403c851323523cb466c8cc30ed21a2c95189350e2e1c544b041ab96820a1465086e712aa336466692db19b903ee0e181cb039a01e407d81ab030d162e3cb89648ad3461c5a5824d1f991546a7a89bc89eb58f42a843c39e324dd48e4415b9ec211e2063d011223e46e478c91c902b64732013c0490786031c8b580268787042c013412b8eae0c8c4b04027804e0124905812a804f012436880cb021604340139389019a149c45e85bd0e82482c8c895b12cca38e49688c16804f0ae406680270e4603d42c6412b819a009c391812b02aa032c07a8b611d8a15a4a3a4171827a2d0a095d4c70ba219ec25a84f51c0604ac4e840cda712009c296858a804f032c02495b1019a012490583c32cc238e408681050522175491d940127122744676822f132200a404e802726da28240b882f705c20db49e4929f069e19648a840cd80925ba406580cd2cca5614082810d013228f481786bb19d91d461fd90128e7f46948ee83fb1e491c8e20393450e7e1c8c8de84071cc91cfe20384f111f11c8e20393891cca0eec2e683bd001a0fac278825b1f491a061df85cd29b116fe16590b681531a0439f801b0ef61a042df873f03b6075cbc487510dfa388c71a870b00361804bd993ad126602a439146818d021cfc3a8929f010e0a4c3c0840f2ea6199cb978463244a3a941f646658cce5cbc54886648f031a0444a97528ea35d4c34088952ea64a343a886670b7e0dac05081db2f8a1a743b68e35081e594c2c9936d09f649623a8c73f00361d443bdc65d13a91d46ba9873f251a11a4207846305265cbc9128ea51c751a0620a8a69082e1a04bc484690b7e076c3b68a0d05121de4be2873d045d1a06946873f05261a0439f8733251a0a4c912951b2e5e3a94941473f811a105cbeb846927d91cf696f84fb1c211cd60248e048e5b294c1b545f58bea1b2c366871d0d5246e2390c0311e391c7e7a69233133116ae1f2806c8a8316ac77b855d077a0eec85e854100221744b11471981ae040498193c08e1b246c48646cf88ea49b40c643d38fc60f4a363c2b90d5d18c614293fe82cf0c7caa98ea10bbe0ad4929801102ce274491945f78d8a405a2f2c57f20fe4cfa2d8cecb1d6914de2fb86311615108646c80a31e610cf60de80a0847f3b740e841a397aa0d3c0d1963f0bd208fc9d84319abaa089c84d42f38b621d7473342a3a172578208cc19704660462145c655031a3a045ad836105164e7439c935c851715f45bd42658dce3a32124d3f508410636145824917c62c340c682a3179e0c2cbb34249851a2c340c68a8b04ca063412486c718110a8e0c685a7161a3f7c14582a3031a09246048761051a0a1454597f717590a8e1458b0d031a2f8cbb396cf061a0ce419e89e9177d0926147818d17c60924b678357181509262838767031a1bfc372824918050a2eb77818c84cb145c60042498a1230020c6cc07031a0a44545826517e20a8c5ff8b0d00f207e4949878d106a03641248c0b05e62f8c1458bad1fce3a9460142f3961a1d7c29b42a384921da44a485bf03b65f1494e863713a909261488a8b161a07e41328bf100f2141c2948c0302c63cb45ff867f0ed24a7412486f32f9a2832124c2650ed22c341488a8b03f22fc403c85070a52300c0b18f2d17fe4a749a2801d0cfe)) (q (ReplayFast.packedGroup 6 0x10ac2318087011642e44658131002a08b4108811f052650bc50095fb066e12440ed911705360eac45e841300de103c28383ef0df2167c36c82670ab61fec2c697ff015a574c57e855f23b207e433a8187259e1e7c21c8d228abf36fcae9855f1b75099e1338fba804b1cbc01288cc9197207c457866708c610ac21f945711960a4a466d2cf1871232e45e83ef06ea3b147dd48c5871a0a4a457d5fb0915190632096c91f8d225e21f80cb211d207e30187332c92122a202d077103e101244ac2850159223649d86fe91130a3c1428d57259e3a1c0564883a67e51e499c487388566012438c57f2a5a0d649ed486f8bae3e72434cb3f160e15dc5a148618c1e1f341bc485fabf654c242ed219088e5df23a3c9d524fd0cc63a38f7e84c70cc475882628537023414d4781857a1e02066c46b01990a661af82988a8b130c2a248558bde393a31dc2711bb1079631d81e49077003c41d473d94761cf2340c4090d01078e0eb81e2905b079c41644498d261122427c63319c50616186818490970fbcadd483f8572464a416c1d914a10a6e021959b045a395c20583ef21260b5416d82b90a5a2804afd882d051e0a141c6866719a610fc245842b08c60dd47b58e6f231e414c86a829b231520b60a9811f04163f946748d5c903b03646d646b786de20741b544f38d3e1a7435b84b509e635da40ec32305c11e0e15782f902551cfe2f983128d0f1a1c8138ffb09824072343d73b09b64612329c7830ff116fe6f9841c89e714fc27981d085db16fc1764631816a2aa2308c0bd0ba915e632985790a77445445542978c224ea40e6829710f50d0e05a931926064f5a161d33f06b24f641a141f786c207dc2bb865520361ce4c2840b3816642c2145cb8505862e0c145828d050a29d4592867501ae505c0c6428b970a0b0c1458b82883f39ec0c643c782321e32161c28f078e0b0c5c08b5b16f61cdc5c2856f06ae4b1a1e3c2c317020f1c28392451a250f1e1618b8116b65b3c1ab8b8485870b0c0b98f6112a90b0e7528b7d16d20b0c5bc83c7052229d45ad82891dd2107c41f42c385865e1a20fc80911e62e12161c01d108a2da41488a7505120a3c5928b5b058601bc4358793170a201447942c3abfe3bdc1269607256e512c00b8d5a84070934b0341738a5a02a20b2c055291500ae2dd8ee302f615a2009c02b02ca004c37e811d8a5a1652015c16500261bf42968723004e047415c83ef080a472440e95e72335004e302884502ca047490580130da6107c022802b001a4baca6382b902e616542c9852d12aa1a1caab9069306a10cc9124173831a0fbcba9851d035e0ce4202901123923c6483995a301ea2e0c5c08a75170a518c98d91cb0ca20c4a08ec165023a10340228a36823b05940b98507023a603c1018cfd051e1814975828d050a54044d89392840705940b98507023a603c1468285051e08bc101800d24d2482c762939284071dac30d9803045505ce08e876b0dfa4aa4c1d983925d6253c42e82b3003218c20aec285045504764228173004e3bac08e817302ca14b497586050fe25484a8089b11ea6325459b8cb302ba1cfc29d818c82e704744e6884530765eb4975816507de0b0c88e91c3201e1fc401d82c91fe248dc59b8cb5197232ecaf394ed040605cc30593ea85870b0c3f88ff1246e1f6a161c11d25d618140b28fe3223612fc5bd849308125ed208ec84b0c4e012c0b286fd1402141c2969455105a240408e8f530fe2497c77d82c30ab20b32425cec5192a2cdc76281650e7e1bf4425802704a5212e1f786fd0e4610343a1cf052bce3c6a39fc165108a01bc24980270a5614b46598cb51972251c19c8f3082cb212cbf9816489db33f4a33416590965f2c0b280272e4e1c8c42283bb077a173c2e8800f002213b439f876b0e8626e41728cbd19722cdc64a92db19651d0e19c87431d8a51fa3a1c2e10e860a7c12394208e870b8415b986328411cfebbc92b90ab913b62838d691aca1cfc65284ed13711cfe6b28d690a0e0b94276c3392ebe1dac6b692e51a55059642597cb0e46141c1d285290ed24ff473286f914021b64373873f0ab215045b481651ace35942768855109e138409e818c8e7f212c29483bd00220eec2e892b92f9639949fe80272e4e094c39188450e8647848ee912b0e7e1aec8d2474384b63dcc7cc8fb31d561d0c79d83fb2a85217624989b1166d212ebe586fc8c6318c411748498d3e1a74144822d0c063b7440c800d0b352116333869f0d3a180c1448819001a0114421c22f0cd238d431a893504551e861b788d88ea31d4480040e38042007c00780e3011a1e8241dc01f0136266241bcf6d1e0d20ae88e84d51fc520a616482c71fdd0f362f883cc8e1f5cbca8d870e904f25c47cd4823a706413240fd083212e42523f8d7ed190e2d1a343cab5045d187e6cf82fe8b03253c31744cf8afa4272255c7691fa910ee2ec83ea87af16fc92f439d807e00dc7c543338dc62b22166d0931389068e03587b88247048c01880371d51055e01f843a82470f5c41181a3081a14b4129802b011a006c2058157066604740908f53059a4934bd692c90b2a47d4091811f003e14ac28381310502063424881db0916515c00d806f045a0eac255839d0722160452983390e92154c1ba89250fe202cc5bf43d79046068c205808d081a) (q (ReplayFast.packedGroup 6 0x306c05a81f323ce03e40e6848f070502ee9988292816301cc57a876b0722306c19c836323ce0f1c69240778ae6480a039c28d046a354c0398dbf1b8602ec40e4073ac9602ec1c18dc304aa0a346a983051b7e54a412a8b8f051a354c6e1875f1afa36d4289816306f6355c12a8b8f051a354c6e1875f1afa36d4289816306f607ec1c588030f464d04039806f00ee02ec1c188010faa201c3d88a450572199ca4e8c1b06ae04c40fd857f0dd602c4099834704621dc43e0859684ab09541468d5284ab0e0411a418f82aa355c7f140bb851a02ec5c78d5303f60c041308c1b1b86274c40387ff11021fd49d38d2504aa608c99685891b7e063c869425581760c0460d8dc31aa62e3c0fd89d30ffe1fd49d38d25034e1c54a368f5d148e4524c21818f9b7e2e3c5ca851b031e35f205dcdbb183606646a9835506022e3c0fd83771b8630944e988830ad602ec40387ff27361ec493e825504ba4ef4099836702be03740ea418f851a063c438847b08ca5f1c4a58235846a291a438c3011aa6063c20c88731b5a038433c855910e2306c6df83552a3e51224a5c5890a7a610c2839832831f0a346a9830110e636b40708679011a252c2c489f91b7e063c4abc215045d252e1468d53060221cc6d680e110e24cb460d8d111b7e3494a2481190ffd11ee438847b129521c629397d688f70a3423d8d53183636fc82788791b86610c3fa887088f72e3c071808d0a0e1b944ae895708f6319a4aec17f02fa3b924abcebf03063f8a4a5c1551aae4042438ca472482582414a94831a492076182838281f3354c61280f92aba2072247c0b710e108d65c78301051a354c0fd830d199a306c2478dad1b86274c11a87ff1a4a49f414f9301042a0bfa247c28d1aa61b9c0b58b8f03f60c0452194531b86274c40387ff11021fd49d38d252c12123c6df8b9521a50cfead7833e865f2f5419789f89293220cb5c85332735251e8e891bb0a8a472249cd177209a3a5c77c4335833e0cd249bcf39049a3f2a499c60f06f120467ed881092630184815492da97a0daa48dc50d201d1b7667d92b5151d184e12b8ea889df1b7430984ee8e6f004c28393e70026141c20b840f010e5a5c39b81732f590e0e1c1892d293a199c891438385222b84496818d257a07cc1478d3b23be0e0c40387952b16246a496c92d1a7624c41478d98926324b469d828d15c2063444a80d70cea505c6cd492d925a2b8414883011b320a2c33a81fb126524b64988d99070224b46b2828b0616366c67c83571366141c2968fc4926306343b181ff2686562405a86bd06aa201c0e687b1036e05ec145492d851624c469d893715c201e44968d990ec64d0c0c64937926234ec14581fb125a366418086751267366ca4e918c926324c41468ae092630a2c14280ad01ae24b46cc89650f2a22a49138d9a925b0a3c69d829115c20a2c0fc8079051202b44358793100a274c6cd4925808a273a446c76b1119150e08585428c17182ca76492397aa17aa181d5d50dce0c0c29781d9122124862be80b52c2d0a5e2bb829685870664161491b851202b222ad589100a229440388330f2a0d5405a97310ec6195c79096f5272e46b434a866f01a6263cb92923f08a9240e1168ef691f3173c2ef8637245d0ceea36855f06750cb61968289119b0cb44678ef707de2334aca944b24ca5eb245cc43f1dc10cb619686cf119e0a4a196cef7045a233413088e9119e269c77b83ef04ea586447c832d0e4e0e7448082130f824824481919d20ae485402794312b2a22e412d8f2a9173548c2df9862865b269cb0c88cd04ea0984393891b1b9e552416487c111724824a4f919d2b0e086417382e924260cb492b841d232e1e5cab7491b919e3bdc1f788ae9207527c83183f3209924064748a32919b23a446646cfac321b3c47cc2b9119e3bdc1f782c911f11b3e1f788cf1dee4d8c3b59619070223a4367822d0e4e0e7410987c70fe60c3c17388b905d2484cb4a95fb055d22e6831904d114e415a367c28f0ed6233c1f78ef726c658641c088e9134e0a14393839d04260c4c3e387f3061e0b9c4808dcf12061bcc36a8a27117204f495586ce91733cac10987c9102a23a4a4e843f08ea22e4c118f8b049a286a486c2b12e19240e3b586f90dc2519a480c8cf1dee0fbc32d48f9915e373a474c3ef119e129477b48d3ab0e14d2467cef70216233c4748f2b2c32233446989a705960b1cab78a1d0de61bd415848e9919e3bdc795810b2c32007c46688d305960b1c15d956f143a240c90948d384b647fc4698f8a919f3bdc08588ce91a7229c7cb48cf8146233650d8fe1049a48b22dbc5890b6d232e8e9825b1ebd22be9b193f0903f1dacbbc479f84822e64a72461183da24b4ae6455f97aa40241a740e382e64fb404680a3051a038cafd8a010b1a0a1c2af8603045e4de497e88e703362b9c1ba846726763d747ad455f811a4fb4308841308da0a4423485e30abe05cc051863186ea3ee2308c2910bc62a44331863724ba0234071858d0bab4b7c11740e38522178c548972f27da023405186011be65ecc93f9649083a0a1cae8841508da0ee4071893126ed163629586fc8abf0a4430194cd0e6611a499d8b4488730484a2a429b9cba43aa133c5d50c2218c208fcccd1c662aaa00ac8af28ae0a0440f801b0cce103c209843f2b02) (ReplayFast.packedGroup 6 0x16c228fc2d50d3610b428f82928b631e04174949b0fde1464188430fa2ee183c127910505961c9c125913d0f2e3fcc16a90d10f02159417487ef112622b418783110c4216bc0fd853a8b2f0a141b5458ba2ee1c9c2e385c30c4a45cc1f785d28b0f44144d4811f22e6042c11684a5209a102c17493828b070b9c174904d29ca08b48b3898b1df1159635587811ba11456055970c88f745aca1f444591da0daa0dacdf30c0206d221dc2c905763f72212c0bf084a00b404985fd04261f0c3bb8855108a11a421f8603088a5f04ba48b612002003400884f108764ae2222c5fd04261f0c3bb88550f8248641f7840711fe466c2e285c7084e1594a674425805a17f410987c30eee180c7f197c1080e44447279120817f211421f8093006a00b42fe82130f861ddc3e388910f8248643018647017e55c42e485c70d4a1a9c21e86210d9610941f7875b0ce65f047078444817f02fc80984238096320a05fc035005a17f410987c71122211423491c90b5e46ea01ac60329423c7c422848f08d200d475d84dd1e3100d6422848f0b6211ec234845f017e108c75d8f19006a3c52211cf131d72151478840bf908a11b424785b10bfa11ec234845f087e141c05f8f131d7206c4ab58ed7049a5a94768932d0c72230c4c340bf9e323aec0498e9b0b6217f410987c910ea1e2c3ce87c1243206c405f956b1db25a9429884230b0e160c38d951c8a272674117448f9dbe11ec30197c1080e0fbc422846908be10fc78f80370bfa0b2c10987c10f8e4864448848f1e163c24781809329da17142e384272ae21594364448f806e1aec78d447b908a11b4754443d8be623fc2e386cc87f70fec3be442d85ca0b841b194c8878f05042fb42bda33243848db91c720be0af44f943a38c722754a8d40cfa79a1d1a04cc5db019d0086010809b01321cb21b3c8372a763cc21aad35b251a075c70643478a2a01ca18dc8f70a150c16b34813d02822f1a180d047208212ec82242a39e1a52e44da42998bbe10b4899425da14a092c8a5425587463f8a11ace2d1e39047e77c817b1fe502ee07d8dc118322bcc6a8807306b24e1c1c18655250e23746dc80bb1b55040686682a281f7225407c8101183208d407d8072820308d403980f907022d7c36e8101023e2254aba8db7259d047e03980f907022d7c36e8235053204063b0838116be04046ed825517e9040655f92cf112902c611a80f907022d7c03981550162047c0808bc3157e5d5c43c927d11123f8c1848bd1050a0974056410181f20e045af86dd046a02c408f8155020204ec6638511111104060398101112903de07b81b682033f8c1c08b5f02021f8412e83010a224b3a180cd010612331a080c0d711021e54bab81830201097667e867511824a6c10a823105fe1ad467e862f1231047e0398c19050a02b407dc67501ae505c6e040b182aa08d407c838116be1b7403980b11832332c09d8fe30612340c6ed95d5050a35ec10a80ad00f25ff2058c23501f20e045af86dd00e6097414280ad0162055407c838116be376c07d813b06b63fba07dc11f0a3632a2058c07301f208d419c838116be1b7407d80b105331d84aba80b52702376c6bf40b1983a4c9432a855920ee02c41ba40fb80e6055407d825d84ba376c5fa425d8ec20e045af8255a3524eec44a40fb867201cc372838116be1dac12a8d4d2d624904283852b07ca0a54bab887d10f221fc3d187f50f2603ec0cb831b0e061ce43ab868b015a035c01e40fb8672323c68a813b00f203ec97f425587022d7c12e80730ec20e045af829904aa02d49c08ddb19e109561c0825516bd0a663b0819706e632240b080b527164e0421b80ad19520364baa8cbe84bb323c66f825582760c247f14235951a03e45798af703ee01ca0c7c419116103e6039818f253e0d8c07c8af7157a22f42ac83a7112903e6039838116be03e40c7929f06c608d4693938b112908d60f8875b016a19549d7889481f3063c94f836300e6307407c8bda831f08d40c7980f17e9063e039838116be063c12a89cb00f207e41429305015908d6039838116be063c12a89cb03f204ec11a4255983a04ec667418f82aa0e045af929f1fc60ce40c78c1d199e2bdc0f883091a0e0a1437380ad12aa035c05a825d1afd063e0aa8fe307022d7c039818f151a2f0c1848bd1050a1b9c056895501ae2fd42c59226831f01cc1c08b5f03e2063c5558235850a02b49e89287016a0e0c664886d2aba32fa0c7c38116be4a7c0aa8fe300e60c2414280ad06da063c55b865504aa08d491380e111522bac3d8955d05322bc212ac66701964af47a0423580e619541c08b5f0eb6489c3ec88a9042a1ec417f95d5053212ccb2d8af0831f01cc14280ad01ae19d4a0b807281f34c3444a40b1a65a4cbc20c88b1181901ce60d807315ea02d411a8769171e02c46a9818f0a5a54d47f886c3148e370c612911d0ebe03e42db817d087a0e0a0c7c0b11aa62e3c60d807315ea35f403c8dc30ebe4d0a058cb8f031e08d40398af504120a1405680d7016201e4c078d7c831f306c666835b046a01cc57a80b503e62e3c6ab818f04aa0c246a98d05050a1b9c056895501ae35f412ec07923ce1e443c787a30f5606fc0db855903965554283818684ab0c345c742359b8636fc60d8073052e2bd207cc07315ea354c47988070f2a)))) (q (q (ReplayFast.packedGroup 6 0x23ac4c08b730a9a513c2ba927b0a7634d221ecba12d9e2d9a216c2e130c63a7451c44259b6e2e5c6e344238b9a4dea187c52717990bae1c3825784ae5334301830f25e1095e30183ef25d61694a8982eb081a1abc37986f50da6289c0de860923de184c12b88ff1f550e1e1c3842306fe0baa211c37f0df90e1e2f583871e6220dc36086fc870f453c2f58eef00620fbc20391472bce3cc441b86c125090dfe8a78407228e18342068eef07de453c47f82b9087247ba187c85f27650bae301951300b20e8c46c405f881208bc02f861d25be489411540fb851a03ea168c3090f690af604a80bf00965d2415e8f30858b08b44c342bd80965d24be085cf106e150c43b822e852b08bc41b85431e6104b641b95971e6102fe04a812d01262d4c05f41eb9d4e5c3205fd7c10b9e012cba49533247a5c32049c095041e0a540aa9785299a5534206848f080e012c15c82d501265e14a669511026207ac7d591c9236202fc211946883d717f401882130f861ddc0f5842510aa46520f5ce4f1f2d024e8d091d121d23ebc8da805500625c9404987c103d6320c8df4295812a083c0aa8b530572101c20683ef049247fc47f956c849347fc3068bdf233d08de2ad8fb8841f04b4116812d041a083c37e82db019d083eaa6820f238647142f68f17223a39fc1f78131238e00c41658e6129da182c3e387c311221ddc2e082370b8e10f436484490e3a213427042378d521954a67405f80be01ac20a412d825a083eaa681dc825b0254096820f16a651447588e50841f178402591c320be44748e3945105b6189c0c891b721c20aec17489f32f0246643f38409241a398c78b412d812a04b416a8438825b0254025812d19061b0c0aa82b9041e447415e822f08125592107c027299a11ac230820f046e448483190e5237646c417484c30fd108de12482372072437c87385cb21b9092681e911b2246172c88c42378bde08dc82e905b09860b442d742378bde1e042b288ad0e3a16bc8de420fa0c2447c8e490e30bfa46e48e591af0c1e1aac1cd89930c5a1efa096c155012a0ae40968001006e3dc47a38f651f560ba491487cf043904b62fe82b904261f0c3bb812d21ca40e47b2898d07de3ac412d90e6825b0ae42fe82130f8204b42f082b91d623bac75885fd04261f043f29209041e418c174899311de46ec1bf919c841f17f410987c10f02521c7a3412da386417c3c0911c823f18143a04095833a45e409680952122047c15c820f227a059c86882bb2209083e1639104823f025484882370d8208dc107811f16a63fca08fc1311df200c43938095212244144e3811f07020c4a11bc0950a864242107c19d22f2096489e419da2ee02548488727041e06745008df30d621804347801d14620e74304862111361f2c3638212841f1a74afd86012c9106768bb9105012a424467486390146083c0ce83ab289a512cc118757073a005c90f893b306a18048b3832d0d7645ea0cec0952122083c0ce917b0c0210741d1419d812a4244138904d04c24414051917705960674bae9523073a22fcb6487c107de4824aca8938833b1b0c37e9105059645dc04a909104e2413430782610e4e56b40ce9175046e0e7445f96c90a6a1f043e3832d0d1e4824448972f127216bca6d9170846f44141658095212209c4826826122ee33a400e972f0cce119c4838237117e5b243e083ef065a4824ac98938846f02548488271209a0984393917700621f3477c83ef2b260cb20cec0952122028c0ce870b0739067688282cb22ee02548488271209a183c1308ce90e4e22fcb6485350f820fbc196868f24125cbc333893908c6241cac9412d84b63e2a04ac24f22f244148bb8727012a45ec37e82cb033a3fcc3fc87970f821f1c8b892090fe604b417386e7062211e408f972f29b608b4411412d825a44148bb819d1fe61fe43e087e50e4e02548bd82cb0f2e45c4125913d24ae4344162831506d904b6096910522ee06747f987f90f8e1fcc04a917b05960b9c188811f045a08da096d1050e4e02548bd82cb033a3fcc3cb917105c21afc09682492ef24ae2124c095033a4414393917b05963fcc3cb9171085a1d9c3b4967d046e08b4127910522ee06747f987f90f861ddc3e487870e4e02548bd82cb0f2e45c43e0803b0dfa141c1258ef9023e262c18991672d9e34242c5892727be22aa11bd10522ee06747f987f90f861ddc04a830f045d06761279179012a092c89e8231033a45c41279179012a08dc8829177046245ec1658727117e1f1c44885af22ea56447f0423796a60e720cec19d0ece0e3c5488c5325810676afd9779070d02561279179049644f404a80db85b61aba04ac24f22f2092c89e8601012a1d048684095a20a45dc7f987f90f8e1fcc3e09209059208c404a83110b0e3f8204acff3022a0a541279179220a45dc3fc87c30eee1f243c387c124321f4c164803b049618043938e5b05d20bac826851f2b1a37ccb2486670c5618dc20e843f0b0645b48b9826107320254a7894d713521c5c11b824d01b60674189973d09a207d4124451f841a1a3c34e869f0b8218844a783ef065a1824bd98503aeee4894ad4430fa2ee41348bd824f22f244144c6832d00c21c9c30786210d1e0fbc18791710596092c89e823115225cbca6d94d907d2140c8b995d52546147c8688781115a) (ReplayFast.packedGroup 6 0x1c0c31a82a902460fac8b184850cd2176490d92ed08c60b8c50086c30192566c14880612f4e3ccc20583eb0c121764144868f0c8e0c0c31782b92e46110c1bf868688870c5c05689f9158e10445f38b5f1a9e3554572819915fa110a208d2d517210b8e9b184b685531bb434f80c90cfe04bc11b82910c6a1d2400d86f90372160211bc40b0eae13dc498412f845e0324097933d09ee19fc11b865f1d1904be34f812e83b70ae41b78155137104be06d812f0cfe055e3a48e8c825f0a2433f93e90b35032692284e501b638d406492df07da018411740c989ca036c71a869d0152032434f812f14d2105c14793ad1dba1de4be281e10f8a4dac5ea8590825f4aa4148801b025e173c4ea412f89ca036c92286810d3e38d414880cb0d3a02a41f780c90d1e4eb4334863710de5f140f081db03ce08b43e2839117aa42e4b5b983105c610448248157228260b48af41238b9a558a064d24509ea139406d8e35014211e4045840901520fbc030829100361a3c1f697c5051e07840ed81e712be1e6406482a9024604bcb5a8737223904be37e86c325520ce432384a719fe1fc43fb82d705b604bc3ed855927b9129e889971b0be6170444d87cb04260ae425342a985420aa4a1744f5845a11e2272d2450d3e11e403092a9205511e614484e5045e4cf423c856289cb105c11780db109111e627d94d2887b0ae4347908d08f2534c20e86d306fe180476e860903790dfe2f98ff481b71a7c1bf80db0c3a25147ff822e81b70dfc06d8413045a0cca1bfc2570cba197c148801b1429095e32e865f0522006c2e240db8cba0a4400d89d5080e217c32f893b0ece036c236869d03a2253c57c831904ae0dfa18cc02511b209c481640db81b6217a14cc3a5017e2d8211bc28929ca1a7434f831881b7180c3a080db004908a67588025804a08a442f8844804b08a417086030cce546c236802511b20716146836e804b199c23487330c06553c11482e108da546c11b85cb0f4223640e288bd1f720a141d4872f10d2308c3fd851b004908de333846d08d2180ca8d954f0e6608a417085cb02e623640e28236845307bc11487331be6199c5488469053257c417ac66708da11a40b986032a3618c214cc22903de0a6493f82dd0672038c33383b908da11a46f986032c9210740b9951b05ea1ccc00d86c30c8e167c7d887590ed60f1420483dd147e3cdca5e967d092610f45ae8a6324ee2d9221ed2d50e7222ac694429983de08a46f9873301c6006c301958d0cce5924a8d88f90532107423683b9274a017a17ac1ef045237cc39980e30036180c323843d24fe199cb24951b05ba107423683b906720bd47d8840909262e8c54088dd170d10f60f782291be61ccc071801b0c06191c33396492a36107423683b905ea167c7d887590ed60f146a58d6124ee2b3a17ac22903de199c399860308d237ccb24841d02e62a44af8842506ea4702179d58729d908a60f780e300361b0c1d286470d3a1a7c4a7843d0a0e528c20394cd0ef244b4357848b08d20ee40de88fd02e6107419982dd0e06085419c8227044608a4147832705e613d4b678d5516ce35645678ceb1a9631640b186df0cf24c0417a90730eaa1f7452c817b10a2139481744f59abe31f46858b011b622e84185891c85e71e6496a82f31aa22d8c5658d4918ae4c043f087b112422faa21ec1ef087a038c00d877a887b0a2434f869d03de180c8348819081200344214355882a1cf411741ef8a060ce41aa8291296a5314361869d0d3e1de42e1850729464e7c00780110de610741588703045e168c245843d051e4e8c27a852906d607bc0ec8be90512176c305851d25b20f0c67980b51575182e5f78bd316360c2cb9145db8c8e4b544a8851d0bb60f0c2be8ae48bb720445ac857d20e510f62e183550d3a1a7c28194a3273e003c37982b1045e168c20e870306725314361828f0a0e0a4432387990bb615345208cf3087a1d5412696f88bb74b541798acb14b61d522e1c3550522006c3bd97ca8a070d5416e869d0d3e16021aac5c3003652d4a62860307824e7c9a2801108be176caa58df324fe2a44b979649083a0d541178503092617dcc1e84ff2e323ee418d8b8a8bef2d14a7b95f089eb13d4bdb85291ce1176e16e927e8b87531430180a307824cec46c828d0b85172e2ed8e790572172c93f45db8b960ae493f90c3074a024c75845cb85721a7434f858107ad171635793e28b870a4449645b1ae56122c91288d48b170af42c545a59d8a162e80891cd2372161e2fe87968b070a44b97866711ce564a0eac19703a90eb62f782d30f2d0e0e04a84c109b237f48df94a72d450df68cb84c7234104fe93685751a56025409f8d630b060a2c6b48fd72d9d04fe695828b03f60a446b59327100a22943ff927d100e20f440187a30ec619cc34c828718b64dcc980860d027e35a4b678517075904fe103813f0a0e4d6a09fc60d051634ac0fd80f52a520df46b3838302c6061c09f83788aeb15d49368eeb065a0a2c2c393373076347c0cd8ae30fee146c46d45878aea025419685070b0e162c3268f1c8b170a4439245879a3e041c08784f9050e5c345168f308aeb15d42c1d52912d515d6103832d309654a48b094e1267515968b7906a847308e4158451f80660eca270c65720cd130e28b8072891f15bc039444993b2)) (q (ReplayFast.packedGroup 6 0x14c90c8787026e3d1c7d197770c5a11f20d7cf39032a3eac2f98f8b29463aa430280251ee21d04164817b02260fecb9e8f97035e101ca5a41959f163eac0ca8237057210e465b41959f5e07447c582ed032908de7d78fab03a23e2c0cac1951e7207be05f81db857a0bac79841d187de0af479c89bd1f160b4c2fe87c7112254fc7d281db03de13c467981d12b363eb20f7c9bd0f8e224416985fd0966526c7b241d183b60fbc15e8f39137a1f047c582d30bfa1f1c448953f1f4a3e5c67983970c1a5fcc12c8f7d03a23e8c22e885b1f510746bf9843f243217f431688870d563d94b52853129ae07447ab41db87de0af479c89bd0f823e2c16985fd0f8e2244a9f8fa509ba3ea40f494b51f463eb41cc862d03b626742788f470966183c9da8f6483b70fbc15e8f391f1613747d494b51f5a26f43e082d30bfa1f1c448953f1f4a07a47d1862d04b23df41cc8f9719e6183444386ab2e1a3d940e8c31f0589065601d81851f5e16d47d38f8b007649543e388910be654fc7d28da30a25057e7b88f8b02ae181401d92550f8217cc037817b1bce30144d683ef19e64e7c1dd80111ede3e941cd84c50ee23ea4069819508d23eb412c92d6822700ec003811702263e940af8ea903a23e9c2788fab19e645947b841d19d523eac92a924f1d5d057e7c5810329663e5c1f795e71f55055e7c5815f02ae3aa4a518fa7031b05fc7b8415fa96217cc7d541579f5652dc7b841138226045c7388fa4826f07a422e8fa52f960e1425f83ef1d523e9c70b87231f2d046600e8666821340cc7d240ef891e4e3a070d3ab0f1e1eac039836112422dd2064c105021a45342d58928814b2d645398b7516d64a2446e40a18c020074aa5972f1c19007634f80a1003a032433f849103ce515c148801b11f261c4052843f0cbe117c196809501c24c5c2ec8e6f057218bc09b40e185fa089c50540a5803a032433f869f0142124407794570522006c47c86690c02186a050c01d0192515c95b80c9003a61c4050843f08be0cb404a8e6f0572095a050c01d01c2032433f849101de0a44c3880a5014208bc11b943081c319fc08440a581920fbc9a2832c8143094c050801d019219fc24880eb30e26094985853d0522006c47c89d5083a211476280950c8254f2050c253003a0324c38867f26160a4400d88f9014a15244ea841d030a23640508ad0814b007406498710cfe4c2c24881e102ae154a00ec0c90522006c052815f0c02275432e97b5003a0294148801b02be18041d1811913aa197407083bf29a61b8434780951fd6170444d87cb2afa0ae4317415f814a1bf206dc86b264223ca052c0e12b36025408c80c905221a3c39380a5003a0e740af865b0d3a1a7c11680db227e21640c292bd14ce46241be88d313ba44eca99938482bf0384acd801d073a029404a811901920a44347869f0d3a0a3c116815f1d8a39bc21f818504ce4af41728a57039213ca0c2cf711f2e3eac35d8fae82bf032489f894f0de62be2052c0e1052202940658041018a036caca40a583a20384acd809502320324148869d051e057c2e685d10c02076c73788b9112e029c052930b2b2a0cf419d936682bf0384147822d03a2566c1ce8727012a046403780c90522006c3f5823f211e1d241d8818d101a482414581ef0116021c51e8e6f0276057c5628d3f06b6066497f415f830a0c340b0815f2242087481e41ef95a234ac7b88fab061a0bca0e8c0e12b360324148801b0cbe197406d95950d3e1a7411697511276289208cc0e101920464acd832c823303244d3860307de0f04070c0e107de032477b94b5019206f4b4781d107de3bdca628cf32ace0af452083c3023247540f7817b006907be09181d0823304640f741bd87f23c141fb8f1a82331a7c34e86b9298a211408c81bc83a30fbcab382bd0ea23aea091c2c9036213743cd89bc8233180c0648741083a0c6419940e184ca036c14789d90552141c091826501b60a3c14483a5057a11b4234845f0cba180c148864705c60c0c0e88ad315862a640fd80e113a6201c3ff8a890ffa04644a48ab9265a2b62181c291003615349d18bfd03b214740d792d90dde0dba0e8c29104ca036c091828f05c60e9415e846d08d207445f089e50a3a3a8c75441d18522099406d8123051e0b8c0fc865d0c06006c323893b03a21c0c82c885e85c72ddc5398b6b16b21d7c06c86bd16150aa6132865d0522006c4ea4265908a048e04a822f0d3e1a74091843f1cde0ae4357813785723b141eb928502421e0a091c01d0192104c39380951c621a7414781230572099415481371ee10aa634e80c90d1e04dc76f91111e8a02e44ee42658d3a448409bc2651909048e0648123233a3eac78d80551cde02e492841238d1e277c70540c98246032409b80db081638d40d1822e846f028446c413782465ddc11781232b2638d442f81232b26186406481d10e060a2414785cd294238d4a7084f109f2175cabc806105225e9c0378237003a5654047936323e6619c09b88d91496151c0f6413782460a3c14880c907ce1e6400e82530d860a241f2864708e65d4420c813705ba0ce4b9182a9087a1a1a154c0ad158e104438c8d46846f1abc09180c9046e08bc205869f128108de09180c9025f18740d14123825e08b4064812f05220184205867f051e1a7c14492b7046e) (q (ReplayFast.packedGroup 6 0x96c8e9805300d60a3c09b841720660c3c00e91bd074a0a24b868f313046078c16d84752366155c9dc83692929014e00e800904b6473c01b82890d1e0924b86805313ad04de00e8136829300741f7832d026f5ebcbbb41098d8600740ad407f803a002403f83ef02120af41169487003a47fc2f9860f00120074773868f0c42226c3e58113023f552480a411384b60022084c07f074a0cb400e83ef309a5eb203fc10905120074004970d1e6247fc7739823045a49d4a4380bf0c1e01fa084c01d1ec21a3c00491ff045a521c3078a21012a5eb43a28f4e80ff007434785f304b6194c80a400980a20074798807f1d52044c7d78051003a00241d28fab206204241f7832d07fa613420e8fa68213014400e8fab00fe3aa4b86822d1e8e183c7d6868f001217fc1d283951eaa549c21f927523ea193c44992b11d32221c18f8fa50d5a3d9203fc06f00a2007434780090bfe0e941ce81092e1a3eacaff86231e8e265403f411382260b2c7b8411382263aa4004811f131e3eaa08fc1131d521b0c028868f021200241d284d329223e9c7b8822f026e39847cb87c30ba61ddc1f785c11f55044e7b881131f4e002416596c11f55044e361811e80a33dc400485ff074a0e740288faf0596084c3e187770f8e1fcc08981091f565b04a5683111f4e3e5c1739377023f3dc408f8faa80a3044c00483a5021205240288fab00120e941ce958d0c66199c116843f0b7e3d1c9fd8fa680a301440da811300120e940848149ae1a608c03fd26d08ea0a2a029d82324e901460048ea91f4e0ffc1d284171f560524089810900fe013c0298051211a1bfc3ac8b2325121f645ba407f80120ffc2ff83a5073a042403f89430f121e1440b889b0f86147c2e082130976195c15c8fa51bda3eb20a4c0091d5217fc1d2839d0212055c7cb411380120e941ce810902263e9c0a58f9707e2053c79c84d52182205c3c481491c2e3aa20a7c00902963e5c2ff83a5073a04240a78ea902af49247d5414f84c2044c0a58f97045a3e9c7a3800907e2527c41087d109ce13a440a8fa521824f2c2698fae8297044c7d380090bfe0e941ce8f7102923aa41ff983f1e72052c26984cd09763ebc7d48fa51c4248947d5841722525ddc7a3414b9ee200247d38ea907fe60fc79c81092b4a23c479182bb1e8e3ebc7b2821f220105267b881131f4e00247d5892f1e72010c0a4822d1e8d0526004892f1e720ff41d2839d2d920b1c15d8f7d29f63d9209bc3f502c9044e13080090bfe0e941ce810902263e5c7d594ad2492224c7549209045a527c7a3411384c20a1c0898f7100120e94aff822f2bc201ac30e821f0f724894b868009074a18dc33185d10c023ebc79184d929221a347d44113801217fc084822d00c25e9c7b88fab1e8e3ce416495490c1e053c3e08fa5241213c410c82e9026d04267b881131f4e05247d581090012055c0a587f9030a55f20abc00902ae168446b818585720aec79c88471eca010c934821082af00241d28157003a0a240afd2ab24d9055e21f80730cae15ec7d6414b80123dc47d587c30eee52b47cb87c10fca08b47a3814b008640cc7d2819102aa3d9415c88e28297002479c84db09921bd47d48fa529b613c4433894482933eac08481131f4e3dc408fc0091f5e17ec01f82cb117e229c3e087c71f2e2244205811f0ba613c47a38781026f12cc7b2410982263e9c00483a51d5200cc7b8817b1e723eacaff8109026e5534bd28faf030a0f5c4728e6f292210fc71f94a71c4649d209bc00900663ea409b954d1f5d04de16584d911c904267d58ea91ee200247be82c7131e229c7cb81371f52136426081091f5d04de7d58009074a57fc7548f711efa0b1cabe87c30eee170434788a71f2e263c412843f026e52442bd8f30826f10fca538e3f0bbe17443309274823f3ebc00483a51f4a52446ef41139ee2060c754817f1e7200241d2839d008608b47d58f4707fa0f34b6484bb057248147d24009822e3e9c09b8f39031a047c7d681371e72044c7d789bd0f921e7465b81171f4e135c0a581151eca00243e3889110c61f0490c81d31f4a3e2c365871d1f5207a47d184b32d4a139c29885212efa169c893411f826e3ce408b8fa702263ebc4de87c90f3a32dc26b814b001205243e388910f8248642fe8f8b0076191c00e8f7106261b2c36681f50ebe0d642e48733281a3e8c6fa8426822704dc79c8fab02be047c0898156823f04dc79c82c1059e3d9408f8f7c82af06547d68f8b026e3ce401d81171f4e49540ab87c10f9212fc26892190f0e52cc9cf97cb1f4a3ea47548011087e1174201888f307a3e8c00291a6832b04dc79c81171f4e3e2ca5a8f711f520b24268811302ad057e7d585f31f16181409b8f390076045c7d383ef02be007401280e31ee205fc164831329da214c08983810c123d1c0ab84bf25a61d044d08fa482bf0fbc0af411f823e3e2a0afcfad1f563cc42f98f8b0c0a04dc79c803b022e3e9c3a08f65022a0b040ab925509a21f043e187e50eee18942e08f710b8e1a4c0bf8313053a5bdcb9e4137817e076c7c541179f1607bc7c58f39032a528c7d58ea90be6045c7cb8cf300aa379c7b841179ee23ce40ca8f8b024e00447b78fa5022e1c8c21f8407035e3eb47d585f329463aa401d82c90ff205ec1da94b702be1f043e48fa9000a) (ReplayFast.packedGroup 6 0x39ba033c095006e019c097818d01c606120c6c28d031a3b7c0518ed30eaa09340aa810d2b22202c75d891106ca0b24996859c831b00dc0c2cf1d0cae3b7c737815505923aea097c28d00ce023414382910216014419c803704b604bc0c28b351926387c617418581123b14a7d83d6825f0224116810b05221eec17f89f72a0640a46a0970c81df028cb91406780ce01b6085842080cf3bbc76f809505220b1c737843f0cce096478e403780ce0a4401b810b08420144116828700da5c348ff8ee7290e17ccc11860f08ea18841d2889b017e1f2c064c25b023d01b6148803702161084046808501120a34051972306de178cb978f371312028450086fd1eba566cad9832d19e9019e01b808d05224ff433380370216108419c808d051a018e143970d304604fa01bc06301c600dc283984b05221bf4033849328a24cdc0364063806e141c1438063084220dc1b38105013652e48a680c9082e10541aa8049045e539403589c9123d03261488063106e0a1c2108105229a12649378367006e141cc25828d045e0854bbb8067037a124c6308d371b1635cc06481fb0eca09bc67a944680db130c6c5406380c600dc28386fd00ce553424940678a0e612c1488b75068e2e7a031c339006e141cc258291051a105c1d2809309262d945cf80ef174500de07a803700ce4984b8681650fbe018c1f785c111321e1c040817b16a62462031c291006e019cb8687df02ca20dc031828d00da100404a90d9004e347423088fb06d64cb4611406d85225c34082810d24c22dd40bd8f4b1231019e11796d300c600dc148828d01c6019c19c806d00a25c8c99d812f04062dd469b944f19ea0c343b4910d044e2f94657412f8522180c39995771f722d14a5d8c2280db0ce40718291051a0314086810510165644488944f141e0cb42d195fa80cf038c01b8291051a0a1c21080c5200a31845ba8d3700ce421487b823319ea0c3468c89e9195d019e14880e313dd018e01b8291051a612c8439719214a038c062824b266e513a01bc28701ea028c01b810524de026c24c914d00c610741178f17238a470c7a282592332452c3cf92de80c71bf41488287006e54ec2eb8105229a0434146822f034604bc033806300da28b416f834f169e43da097c291050e52e4082810d051a03d430d89290ed23b14c31848d19423754b67403785220a1cc1180a300a23b9c01b888b030a3944afd819b045e04bc8ff85f3049214d20c2c2910146014444582871e620c9c01b956d2d8603d420e822f23fe18f42f989f5064e0914b0980171ea659aca72841d2331059677e8f1c82b7042c467970d3046347a0abc09b0f3e453497e414f82161292062c0e32989024604880c48297006c0209233066905267b4825b21e5014e02994a32bb9051e18f83928227142c18d850f11e901fe195897280a73d449a783f70e9900be21682e4805b615426384df20190086010801d23fe008400e802f0fbd008600e80532e1a008403f80ab00a60074148883701963d3421f802d12320b6c8f5402d803a00b412780950226135426490a521463dbc9308901059239ba089c8d724c1008603f8053003a20dc01094d105221cd4818804902260074a68837511f5008630294d1003a0a443b688bd0d4259d433e84b90041044e00d80df147901fe029802d052201fc39a824f003a20dc1d2802d05221a3c05f8d81022501fe03f8053005a00741488095049e1774065843f1c0241ea089cfcb215a429c850862d088e161203fc3ef00a601fc1d282bd052200b400e8d811232177493088b311f501fe47483ef221e00b4127960680a700740178113005900be93797ac805b007402980950296448c01681491e3a00c40179015057a02fc1c38407058e579c8cf402f803a052478e802d0296014c04a85f3028e01fc832402d803a448c0a58053012a17cc34783ef057a405401d802d1e3a528c11691d306824192016c053012a00b400e805307de0af480a814b0be604240179064829700747b094d28293007402985f30d1e08b489190650c1e188444d87cb023e02fc14a4053803a1a3c0a48053238a0ff4c1f90150b82226c3e58137aa72382a029c14b00a60a4409b822f00c2102cb504137803a04dc200822d1e3904de0a4814b007e0074347813713c2474a0a5c01d233e0e9402980ab120200fc148868f1c8a277209bc01d00a60a4409b840b02963b2480a414b803a014c1d28291026214147a68f6e829300748914147803a17cc0a391d30292467c02a8de72245052620395ab0059051e00e868f137a278c3e180950eee39d48cf83ad133a46f2084c06f07de573c20085d3012a46f406695ab239615148e9402f803a00bc347860f00fe0fbc20080952b56474c169837e80ff183c00e868f0ca6448a016c01d0012096c891801d23fe007403f956d074a3cc405f800904b640540bd82c9005a1a3c2f987f907f61f243e1919f0f3a1ddcbbf91c5021202d44f88147237a4d2487341098012096c00e83a51e6202fc80a82c900fe55b40bd83fb233e1a3c2f987f90f861ddcbbf91c5080e1f243c382892e1a608c70c9487283e5ddc3cf84351305014e004825b021201fc00e91cf202a3c74200805302920b248914149a02a0e94004953d1cde30ec26a843f24ea47d471f91c4821304241d2807f003a0024818822f0292))))) (q (q (q (ReplayFast.packedGroup 6 0x390a03ec0f5202601f4800408d821a022403d828700c60a3401780850826244403f80670306060414880c10891021608681051e960214071808900fe01ec143806300ce05ec0828095005e41cc04c844d1cde20a40ab8918810b0a1ca72807b00c6043403f8089005e4cf44888225012e41ca031c10d020a0fbc46780632b5203040618084810301fc03d8095011200bc0bd88d709be132478f8f150d66155441684f103c22ea203fc07b012a022414880f50e4e0234033808100fe1e1421f8a490f86199c09b811e811b00bc117828d050e01ec393829107de233c03195a9011a0144514824d2e06571cb034063919e018ca72408d821a041404a843f0182030c03f83ef119e1874ad494650252281203fc0f52b6e019a03dc08d011200bc143822f00f601fc80f4085a0fa519203fc07f013200bc0428049020a043401380cd018241cc062817b1e36019c1f788b32b563c7a062c91904b254eca5c8fef0bae0c945024085820e026203fc02f0146031449b817b0ea901ee143808d052201fc03d8051010a5c34abb8fb901922c12042c29100f6014403f802f045e0854146808d006e5c3432388d9067255dc7dc8085161203260d88936810b19d43b194f3115501ee03f802f045e0a1c0468089010a561403d4085818a00bc48c81650fbe032404284030212421a064c0ef006d01ee062807f005e08bc10a808d011200dc33a80c90ffe49f413680dd005e0f8c07a891902ca1f7c03d87850f861fe2064c0370cea0314024807f051a00bc117808d0112039c93e88a10191039e01b8675021a041410a802f07c603d4980826d038e037441b81650fbe268c19c807b0be64c9c3c28b5d16a21f0c0cd96930ea6047ca32865701820a2a064c0372ab22c6c14680e7006d01fe017822f042a0a34143808d011200dc11880a3019219d4134927d0ffe22840858049020a043404d953b2972175c50281df00fe0c944d882dd160e5624599410b805e0f8c14880511d2a00dc33a8107239e5afc164873e820f0a4412d805081cf56245b340c9805e08bc051828d050e023404482911642039cb61933b00a210848ff956d064e0ce405180c908065b3c5968769040e0c7449a8b92819317cc07a80810f0a1f0c06440ef8caa2cc2073c02f045e0a1c0468049020a043404d953b2972175c50281df00fe0c944d882dd163902660178234811b02345a98008811b02ac1d280bf084102260178edf011a02241f78287224208bcb6997051482100cad4861d00d65ddc88e80e701de04340248ad50e7502362f991208113022487b82590496448c051907a811307140178edf01de022481e912116a60a1c0868105006203d415c82132e161f2488887870102124c0468095018a36f4930408d9fc60e944f1898f224a1554a3b4089805e255a042c0f52b46019a031c02f07de233c1f280e7010a0444102933b0dce591c03182910cce187c1738287011254cc0aa82d527ee157cb814089805e3c9cb8290c7059255243e387f3062205ec044819b132a00aa044c02f01ce044410288cf07de120ca29927306a615d2042c28d005e5c1446783ef00c60434373964707ca039c7a590c70522199c30f82f712b20b241738f272a921f1c3f9831102f6021404c945324e60d4c1b7841e810b0fbc46783e5005e039c99b86e700c64cf4752861f05ee27440868f4b050e45340cd81e50b2a1bd48c1832f2e05018e017822e806b1da47f6402f811a01bc1488089051a018c0858067005e028c04286fd006a233cb9785e329b205d4ac94085805e02340449749005e180403780670216018c14888cf29be00bc04682912c92160a017c08d00c6042c017815b00db52cc23a402f811a0214085822d050e043c083803700c60a340448a010dfa141c036982308ea11dc1d2920f0a5e156415e85cf0ba257547628eeb048600bc5b78f7511be4a44a61887f067222945a68ca3244e30b2036c10b2e19018e031808d00de019c9fe88ce80c701b414886670216018c0468179010a16548fa418587fa02520bcc723077e181437e406386720234146801300c5056ea16970c810b06147528207122202341438085119e4d4c2c1815a810b041c146808501123a94103935b1fca05e20c2c06f00cd05e6a51881a82eb233c03088d91e6e2624999866a80cf05e40468067051a0a1c116810b074a0af402280ef02ea32141a894a32b3600bcb864175811a57543738f4f0ed252cc046817482f3019c14683a5006e0a4476f81850c8e038c05180c5057a3b4c0288ebb050e52d478c81b116162eac5f0825102f253aa0c2cedf00ce3c7478d8185031a3c7c0d18ebb116616d478c80cd1e2d068e1d280bf032b0964777418d80ce0a1c0c280491e363c741178b530bda3b7c0338ebb07c60b24aa487c70f861fcc3bb8195031a3c5c02b83111e0a0b9ca72418d831a019a0cacedf1d760b24249818d824e579c7824185852239dc0284067851a019c0c68287030a3b7c9bc8c84830b019c0c6818481df0a440778050831b01b4148808d0216014404a8287051a0634077c0ef1dcd063664282b90329019e033818d00da0254148808d0216014415c8287051a0656737803708a2113c05e81952dca2f820cac339032a314429d8c62832b0ce4a758be0831b019c0c2c095006e0a44097843f0cae199c78e412f8572) (ReplayFast.packedGroup 6 0x5c14989907505960e0c2d0435f803a06d200ac01506be56321c9d243039a0f221c2c01d0cc65924763437fab1e11ca122c76b0dfd0836372820c808f011cbb38c9880530f7412289fd00510df63588713033508de86c86c302623b141d294c523961bf42c585fd239226f40138da30f8211848cd91af072e1834316822d110e08dc35590e2846f009c4c396a508c24cb2091c003128e17cc0018b611d8a16941be803b24aa1f1c44887c9102a17cc2c385f5223646f411b8009173a048c04a817f2b3646da11bc041298a08dc04a84412355000e5b08ec5202e4044809900d0bde16bc45688b510821f2c92a957d0006094c04a84a92b0a14cc803437da37e473464081b1029e00221b4d1e52046214c836409181220b3c16490fc812320a47f14033806602420a5c03302950d9e01986888037006c2fb40a180360282052c03301490d96019847a825b00cc09640cf8036033a1afc01b11f10d7601997a686ab00cc32d40f9806603e21a9c01b111902ee01980ba869b00ccae0434780662492058c03301610d0600d8664867b006c308433b806622ba19ac033118900560198014859b006c16643338066276a197c01b0d210cae00d870e863b00ccb06431b80661c7a18cc01b0a950566019815885df00cc177431780660e820a8c03302a109e60198278862700cc80c431180363832187c01b0c850a6e00d829a860f00cc18b419f8036067a181c03325a50c060198ecc85fb00cca1842f7806652a2179c03329b90bb6019922285d700ccad0422180660882174c01b2aad0b9e00d83b685c700cc8f942d580663e02162c03319f50aa6019937e84f700cc13d429d803628f214ac01b22050a4e00d89c484fb00cc13e429180662982146c03326c50a26019917c850f006c217426f8036343a136c033142509a60198ad084cf00cc7a6426580664ad212bc03313c909460198a8681bf00cc06f424980660d32122c01b0a01090e00d8f36829b006c0a6423f803626fa11bc0332f4508d601989ca8373006c0dc423380660eaa113c03312fd089600d893e8343006c0d0421d80365eca10cc01b127508460199744841b006cb16420b8066570a103c0332b290816019926283fb00cc91941f5803619aa065c033019503ce01980f283df00cc14941e98066082a0f2c03314f1076e0198a7e83ab00cc54b41d380662aaa0e8c0331561071e0198aa4838b00cc55341c180662ab20dec03314dd023e019808e8053006c01441af80662b020d1c0331571066e00d85e8832300cc541418d80662a520c0c033154505e60198a9e82eb00cc5774165806629da0afc0331501056e0198ac282af00cc56f413f80662aca09bc03315b104a60198ad2823f00cc54c411d80662b6a088c03315ad043e0198a8c821b00cc57b410b80662bfa084c0331599041e0198aae820b00cc57940f5806629b2077c0331551039e0198a8481c700cc53e40e1806629aa06ec033151103360198b02819300cc55040c5806629c2061c033152503060198b00814700cc53d401b8066006a04cc54110ce1572046c1c1244902268868be4810b4b7cbbb83db29a901661b981d4805f5f2c08e802e809f10ec51a402f805e44fc0139494805f5f2cba984048003141c00080850bd600bc8a7804f07de287c1fe8a2305de0aec378808c809f17ac04c804f21f243d481d84bb2182203c3bb839e809f0ae402185eb0576013c01f93f32192022481b404f8c0200742f980592082431490391012a2a224c1739209043a013c0cf94e8813317ac8a29157209600fc044c4bb07990006042822d229e17ac0c2800121f2392c87a40018be6022482092072d92224c0009209043a0b9c174808da2024312044c03f1bae5b241804085a29e17aca5282b9010a451401f83fd2d921eda042d4a50572010c8a785eb045a06440c285f30bd6020487a9041218a481c17496c911260004a494081803a37d4737407f8caa019a03ec0d91ae901ee0fc8b5880cf008401bcbfb00f6363c5ba806700e604f40f880371a6e4a7c1b18d19099e08cc1428c60806f363c0398bfb0afa1d7c01b811b15b901ee6c78b7500ce01cc657835d00f634dc4a68ea51b0501ee6c78b7517f607c4146828515ba318441c80e080cf362c0398b750a2e2fec03392dd1a6d019e6c58d8f0ed62dd40398bfb027a15c40fe8a9b10f61eac8b48d1900ce32bc1b196bd15ba0d84490406797f62dd4039835f00c60a3441c8adc80c715f4b0b4051871e5d7a023c30716be33941848c98806700bc148807b012a00cc028804700c6019c051824d2c0e39ba033c033050e01ec974807b0066018c0238287051a0254210970d0672608c09f83ef1cdd018e019828700f6057c1488df4808f0a3404482b900c60224165829100660144023825b23a6028c7c64047806655342104033811200bc023803305720b244858eba806700cc023806707de00bc086810500fe01ec04a85a10a323d2c78b8ebb01020cb2019c02f008e00ccabd8f1d0cae00da023c0332af60a1c03f808902f62d4c02398231231011e044807f02f600cc5a9957b051a01ecb3f80470572018e1b78828808f022403f817b16a601ec04a802f218e39ba019c02f045e0434082828700fe01ec04a808901ea0834393806300ce05ec0198085011a01f4023890f0052013c4c8959d087e)) (q (ReplayFast.packedGroup 6 0x74b9796490cc618dc239940f01be0fb2085c01d15221ccc301954f2be1042697e84130cf6022c04382a1047e0a4a00fc011003a2a4400f86350c6e57c200fc0f3003a007c00d86630c0608bc99e8119087e0254367812e803f006c0088119087e007400f80f3045e4cf406086630c060cb4066c12f0129030631b8c14803f006c008801d15225cbc079801d03de08bcaf0830328da38dc6f9821d0a9e53249e582dc8023030400e8a910226042c95d84b30032007c008972f018637b4117892b05ba042411540c1803a2a44089810b257612cc06080c385c20482060c119003a2a44089810b257611a42378f3300360fbc2598559087e191c3618ded01860b7419c836b019a03ec060872b118e229404a86952ab219c41bc41138256069408990b9003504ae0d3807d0312046400e8a912572118c2ab8df302e9044e0d38119003a2a44095846f08d20694a918112834f062408c801d15224ae4231835f2bf62804be98175008d062608c801d15224ae4b97846908c6054c8498043031214bc1af8413140257ecbe983ec8313046400e8a91025654cca918153008611bc2348113882e044cb8c417582160464231936d003a2a4417082e5056e0dac1c78089803a5cbc044410b82320074b97846300320044137860114020a52084c1192662011c2cb80c3823200745488463034e04ac9b697cf06c60a9495d80a105c1030608c846f018630a40d980c08187046421280cd08c6156432382650ec25b442d6887910f649f43d581090186057c0ba813d266206ec0c081cd032e19d413581af046204ac156936c821349e49678c1326622ed2066c11908de033400e811900e62e5423185590c8e06d40c4810b0492076c96397cf14be04241b18106836b007408c8073172a118c2ac8647184e2c6413292c71fee297c5f68bdd17920d8cbe74189858a007408c8073172a11bc23484630ab214c421f8647016a06d43d687af0f561ec43d187d710f6232412f95f90e562e7c6e286c5027a058c0c481871cc201e43e08e6f2432535c7c441b5816a0b1400e811900e62e542318559262a24840df8b9f16ae355c96397cf06c62d92066c01d185603340d9c0b5001104ae38a81a725720e842a9412180fa03cc023801d0cce0054203815508160f6421f83ef2bf628040929331244a118c7628120824b08cc2cd41218ab63eea079c07d010300740da8119087e007403e8a912e5e011c079955d0a52055404684af0ef2119c2318123012a002445e89850706020417940f3803608bc0238119003a57ecb9780f301e2616409086030709048600e807d008e0464b9780f304e203c400d95fb087e2a4490f91fb012a119c1c183a91f7103ce00d95fb003a07bc67e881f2b7208ba046d5fb028502066978b6d061a18fa034c06929a9012e1c681e8808f02343018095008e012c04040b1812a00b4a9e404b8c0617442e6804b07de0cb41f2889c808f0234025952b1d8a1744ad3812127e2012c023952b1d8a048400e822f06060be410f838f0cb204aa046c01d008e012c548808d071e198c058910d056502c6023804b011a0e3400f801901e641f2046c36f008f0714942804b00fa141c00e972f152206cc3018095011a05ccafd8a010a5612cc02386e7126a33f40b5823306061ee415a959f024a19ea023d5a7005a02c40238cca811b06cc3018095003a2a44b9781c5250a012c04692572b4e0acc016801907d20cb4654408d8366180c0e2928507ca02320d9c01d1522012cb2486632a9e546c0d9910d0dce43fc119408d865a12ac04641c5aa56012a0cec5b308e60462025c1c5033a012c03e8507003a1da417b88bd0b7a07647a982cd062e32a2166c19d0ed20bdc2de8155004a07647a988bd0d5e1bdc02582cd176d0bde0ce87690d5e071402594b5023211bc4a0832d05e60022166cc85065a5ddca70822e81e70a1407941c582aa26c20cec6af033a012c00d822e833b012cbbb83d704520cb4046c07d0a0e00743238037038a32b49878ca6809705cc046807d0a560464357801d25fa28041eb860308da009423486270096546c7dc82cd0ab5023635783ef033a023404a83d71cdd06762f0807c819f4b7c20a408d887e046203ec0cf0df9014600e8a908037006c00e8a910c5e023200dc01d2e5e2a440ce8119011a1804aa582d72b1a0874b24801b0b624a8c19781ef071e613c6e5401b833a023416d805105ae170c00e972f0d860ce403786472b26212c01b801b05ee01f40ab81f701b90bde6b88d8d0ce61d6c94c947080fb08044a9856500f9006e00e972f152208746f9860100a2156400d83a8833b0074548808d0c021b5c046860106aa007454882dd033a07840f394e9051a08b44fb82b6833b0d5416e801d011a1804b2486632a3608b414181ef051a213a046c6fd00a30d7c00e972f00a208ccbaf405180a20d5408c84632b360eaa028c08d06be0674028836e833b0d7cacd801d2e5e2a440ce83a329b6048a0cec35f045a0bf4177819d13ee20fa046c01d036a0ae4146822d2b3600740ce82fd05ee5cbc54884ed03de0e8cac9808d25450676acd8119087e01840ce83ad865a39ba1d5c3a3244a564a1d1c119087e0cb40ce8ec51cdd047e6318c5f023e55d45d543a18232118cae4439ba3465d5a1cbcccf00e62f0c665957503a50e5600e83028707) (q (ReplayFast.packedGroup 6 0x447412d80090076135c268912529a2447a01dc25b00123f8c890803b224a16d409183ef0e3a08da01dc25b00123f8c01d91210bda02a402b821304b2498415c89b102ce17aa02bc7c30eee448402b8103222105be05f825921ed048e3618fe31d8a4c7a08bc1232fe6118408b4123a94644940d08fe30bf2048c6d197f32242446488889bd073218b430687c1110e486435590bb2d4a08b42988987031205bc9964123881a048c86c811784b6045a091c1a1081a528c09141a585a63f8a0d1cedf0152448a0d0c40d06a90626225947c82eb1a0c32241738a325f7a080cbbb0202071c0108ca119460364339941682df11ac0044101992e04040b7874f0a5a326c5998c992ac2055448d416f82da0aa464f8101004232843458b3302de22ec9989457193632741e281630a2257b443e885709d6125c64c416f966604041f78ca3192a071c0108ca10552327c03b85730c5201d4270867129d904060798ca300423284078c36f069e19548a840a78d1603c410f9459244a0844053810082db00840f74169817210fc0acc0cb0011007e00f877482a30bb41b3414dabc207ba097d845060a08d49678e8682570104ac781fd1c0d049605a8761072503ee8fc85090a2e2c4a042c28f01f501de3ae8076802b007400a407b83fe01ea035c06b0109048600e9576823b0074a8d410f803a5922086c2d72a55042e030835c821300746f94105803a552a076c01d2e5d03ae946800c81d305cc00640a98c060034acd80a9078102661f78098819f0d6439440c186220dba058d5cb1cf1024e00e834080bf0b4c2a8402d86b21792014d0210345007e2b484df1195006e054800d801a017c014400d8052007c0068119003a0d7c00d846d0c0611a4be0951b0cc60b947dc8375103e030200dc02906be006c283800d0232007432380931dee0f1427880b100e647640168c19021e4b3c93b80ad181a4cc42c7837520e900b600e801b00520d7c049800d1dee13c40588073005a04340fb8104816302549899189098e441a016c0950052003400d80931dee13c41af801d2e5e191c05a81f30012202c06f8b5307d200b4912807323b24ebc0564093812e007401b80290a0e0464323809308c611bc00480b12a3219d4339811f244a35d4094829717e502c65fc80b50239024e04b801f0572046421f8fba80530074006802903ce024cb9780b10cc618dc0ec81df0232033c2348229029a0e14b52890509fd033e00e8093001a00a4b97801b02de05b4117822b050a02c4049801b0052079c00e8647266e0e1404b89d9060205640a840b1b0ae007a049c00d0052007c15c811907de024c2368b53019e180427e80b0819f0464049846d001a00a495f801d03ce546cb248283019d024e00e800d0126033e6ed81ee812704640068029012607d41dc801d03ce05a4067951b0cc64afc34240cfa17229a2049c029003e615c0f381df003a546c6fb866281073e5412690988053020c08c80290126320cbce83b9082d024ec19800c80530034c19801d01062a4400f800d0052376c2c680cf01260282067c01d0106003406784fb14d2546c00f9649062641544d082dc805300340418ddb019e020c204800d09f60f741ea801d152204640f781e9045a022c19e827b01d203b418d8029095a5d42067c0831e860032041c00d01061bf400686e50036007c36986ff0ed608bc03597770c3a0e5411580c3843a4892049d5d906d502261f7811280bf14ac006401f801a011c00e80f307aa0052006c01d001a007cb24954f00be107403e405f801a048200fc00d0c020482008c363071e0e345c6400d803a2a4400f8011003a12bc02f80fb0b1e02245a9800c81130d7c172829913090036006805f06be007450080110b1e57ec08c90932a660224acd840b002a5d42044c01f050a049202fc6fd003a0034b978011003e0464ac6821d3072163c044809300be21bc1bf4093803a0bd42074089845e0a149e9400d802212bc00f811900360224300876b0b1e0d7c1a992a9307218dc117828527fe003406f974a811314bc00f8011003a03ec2c78262803f00740f7801f0036578415c8119087e019404483ad01290226008811908da11a4318401f8232007c11680890186033c1af92fd074a0ee404991908187007400f8277152200441f782b9023210fc14d92250c06118c1ba8fba8113007400f82771522004425783ef05720464044829b0c0618040584089803a007c110830304ee08b454880cf06be030c17281e91381007e00f86fd045e566c1f782b90232021e21f8112803f0074548833f0c0237ccac6841d2a361a1495181e1003a1804a8d8119003a5cbcb29846d01422362008c0110232007c043810b011203ac084842b08624bf411782df26be0b92084c01d15222804af840eb80220074b978a911be60874af84089803a5cbc5488119008e4cc40f79411072204840eb8224810f007c008811901d6021c20585d5265e0db408c8011003e042c998941101124de2043c011003e042c209801f003a005402381190022042cb978a910116021c0d082250256506c14990b902124aecc3182ac82570074b9780111522007c04580870342089450041139cde0252075c10b081e042c00e972f02261d2caa78a691c7647ec17380eb2b1d044e085801d2e5e044c5348e3b0116021c215829c8227) (ReplayFast.packedGroup 6 0x34008929f01020ae400b8119065a10fc4ec93c2802f03cc07680170022003494f8601023a05b4028810f018605ba00bc011001a0b94085822f0a524cf2008c00d0c8e0ce401380eb071e0e3445e85592b220484028811901da002404a843f08c6162407480f305720d8c75680192b66004400b84f7244a0f843ab8615091239bc0f6985d011e080a00cc32d00ce00dc014875b292e231c45286970cda19cc245812903322fca00bd4d500d2005c00c81a8804f03a401a835f01e60ae408c843f004e05b400180951cde003419686f700c900d6006807d0dfa4d6c019c1d70141009e0b695e1001a05b4082820706aa00d4aaf9457008d001e03097e4800b533401994a32b56001439083a507c602fc02f40058066528ca668005000e065478e4007800a03fc01995ab07de012409394cd000e40548e7919f224645440bd82cf07f5001e07b8fef228e4be487b400581fe00ccad583ef0092049ca51802708c2533400291b3200e3c3c88c92f92329001607f80330c0a1d0402489b12b560fbc09394a30e8600cc302874101fe56ac1f78049024e009c23594cd1362001400381332bce400408a90d6800b533402a919f2336467480091110bf25aecaa1817b1bce5cf43e08567000a217202ad4cd00aa579c099d1cf1a86404a07fc0332b560fbc0248127074a533405f838701ef09648e7919f2246183416394ec80bf09641c340338066533402481fd0bb900ce5a9802708d60124a66803303fa23ea019c049299a00cc0fe89188067009c230843f08d60124a6684dd05a626f43e087c72432224407b807300661b2ca6691cf004e11848d9843f009202ac1b281fd1e3a144c855919f28c253c4aa083fa8067137403989bd00661f0490c824f00be192c35181fd04ce1e9c85040f789ba0b4c4de87c7112215142fa91bc815f37c4c17407f80ea02d458d8655045101d60af865503b5016603f8036807b4edc0e0403796ee00f46c6815700ce00dc02c8075253e0ce41b18bfd1962299405a813b061203fc1428c6302aa035c0578da50fc21ec4c0481be815f1b9c0b58ea5253e1dbc10a83cf05fe0c8c8158f35029e08ba03ac059006e055c0338d3925b20c34658829f17fa0bfcac48215043e1ffc631927d2ec1016601b815703f2019c68d8bfd00ea34e496c8d0d2652200c40387ff0f4649f46bf8197027a36140b1850d00b25b7203ac03d1b1a4a7c1b68285015e318a01bc0370a0e00f46c6928d17fa01d415c815700ce34e447088070f6200dc28381f9143202d407b81cd01a603540db817d034e04e4099803b08aa0eba07bc0670ec61af40ab407586de5cd487b403782ae07e4033803700ea346c07b8d390ec623840c59071100636143d18bb91afe33dc0a09609196103de01b8edf00ea346c01e8d8d253e0d8c19d8bfd094232c203ac315006e055c0338edf00ea34e43b1814c80eb081c142814f18c6090405780f31dc500de01b80751a7218fc057c03d1b1a055c06b8067253e0d8c0c44075806e0e04130816c806f055c03381a11a72238440187ed10ae1d8c631807100ea00f46c68a19006e44741bd85291b0a35fc09a80f709de02bc10d40f79b0a51ec67b821f207902be05780d3035900f60c38b7702ae019c0e78c63007a060c967403d848a055c0e78c6301ae019c33a818716ee08042d381fb01ee1b940e5816102ee33dc01e95ec848b073c631818716ee055c033817d259d03de07b8b7700ce1d842d381fb279e1b942838244839f0a1407b418796ee019c0ab82012ae657b41cd887d039e1e8c0c38d7f027a2ff207bc0670ec2055c69c80f726862ff207bcd3901ee0a520dbcbfd13b206da0cbc15700ce5754b1d82152ec2318a07bcb770b4e060c4ec854c80b31ec40cb80f700b10a56ab9976683f736146c6934d00cd05360fd838b10061e8c4ad9484804300840a6415180420542149c021072d04be010812e814f008405340a58042029207cc02101f101ce01080728177008405d428f80420cd2144c02106550a0e0108d56838700840e141ab804206aa13cc02104f109f6010830284430084110427b80422602137c021169d09ae010959884c700845ca41db8042076a12fc021179109360108c3684930084597423f80422e7a11bc02118ed041e0108106846700845a0423180423362114c0211631032601080c8844b0084626421d80423372109c02118f508460108bb283eb00845cd41ef80422d920f3c021197507860108ba283b3008463f41c7804233520e2d451083506ee415803a836b0c940f641b184fa264417d93fe834f04c488e882b02fa00ea0d1cf0d08a605fc77f4199a50e35ba07fc0d90ce607e407f886d0f1a1e3c65888350f5611fc20c8bfd06b604ec0c481b7037e06642ac932d1b1106861428c62831307e45fe8d1b016a0dcc9be819718c610dc01bc16302c23614b1d8cf6803b0034255972313b2007401b92d90c8e029409f815b1a5a01ec12b886c827f0c2c09f88dd19dd031e00186fd001a007419681ef0a520192001c6fd0232003400e877908d222f40f792250c06043c006811908d222f4be08103015203b400e86470ed20c645b080c7000627e40d8828882df5ddcb3882828247003408c846f06be5eda08bc35f0035040ea6680088077025476f803b0345015e37e91432f6d00ee08b816f1fc6)))) (q (q (ReplayFast.packedGroup 6 0x1d8c08d406380d200c410e825f06b201c4403806d0f62079c05b806300e501c610e825f06b21d7cba1803080db00f4005825f043a01b40e385892ea501b640387b106b215ac1418eda80d32d0c119803d001614b43b4803103fe2c1c69e933f270e201c14587b10ffa5d4c2db855916722cf429d92710e0e1f8c76d94070ca202ca01ec38101e600f40788069007a1d8c0188b4300f24d0c5e54069806200f40ff8381196201a46528ca92e6a15e2034c069194e2cd40058cb12aba32ac5de82c3195101a6658803d006203f459a8997196200f401888f301b219cc3b181ff06e2201c3ff88050f2a20f44529293090251cc038860d0ca219240c986250e0a224c1e587730db60f4201ec03100ce08cc03c821d070200f413781ab01b6093201ec067046601cc28c803100f208743af814c8063002c00f8251046a0554778402f801a3cc2005c00b00d20874119825f06c2070a005c06d03a2002c0179656801700f403681d10402002c01892cf2da230e4662856d2662156a018c06d168600f428b8cce801701b40058031005e32f2018c06d03a1002e036803d03a21d849779891260e02e4901887910f61ce433986710cde0f244328831039a034c06a803108ae116c20085f1001614e42148077105d002e1cc80810852002c90c877f101a1ef424f83b28103128c40683b3093a126c95340778f965c92036c03d0ec21954044806d040202042b692ef31224c1c43d93bb0ce220c461880b900ee116c20088fe810300f4044810106ae0bc4a3f406d837a00f404480ef010215cc32a85a92a32221433a806c811300f40fb802f01cd020628b81d280db20240c68389010100be01e802f179601b42b7829280db2f2c3b0820125de4c949dd806d069d00be01e80b52aea022466b89130ac20404aad802e8113023401e9575016a1d84215808919224cb42ac839302e20a4a044c03d2aea0d240449278811b00f4aba80b50ec2331406c83c9011315c46674069807a0ce4034808903ee07441b692790ab215b42b08cd7265e4cb4662841906850226034803d020e0a5c10e406984be2f2c0448069067200f432a946b01ce4c942ac8bc506da4cbc2b64089807a0804073406981ce00f4100806904be2f0433980890ab2406c5e54089807a097c5e5836d0caa063c9964069807a0804034406d850a2e92034c33904be2f146e68bca807b01b41188cdb0caa1d6c0e08bc7007a07cc9d7806881030a14080406d967e040403688df0102141c0e0823111c2200444f86fd0d86427c66d4081838208c4080806d11be2384400889f0ec6322c0b081f906f6336c05d865506ae14ec26e909e80db09f40408ddd00d9020608082310ec60704656807926862f1a036c101038201b43c9880511e6336a036c101002e237c0e081f910d64a4c61a80a71981005e00b8ede80d30a1461a405f870205b2017c2851871007e3b7929f04123a9445e8285251a603c07c802f0b12007c234846b00be01a422e8081068e01b4146820705c60f0467e89eb0b9e07aa040c22f267a508419381e30502245449e826b126901a62ac803700d20164033808116162eac1e383a7177a0d8c5eb408180ce0204088899f026d0206033875b016a25b47a0813d16e101a6379939f001e243200fc8bd005e1624c0782851d4a017c00f9591029e099ca0f84b1119a019602c8504803f00bc9468285003e0d7c974401f80be00bc07c980f0ede0a1410488bd253e007c07980ed08c60d8c170921d2bf6023418e8cfd12dd007e23a9823003d00be946980f050a017c032802f2fe60ef41dd8cfd0845017ec07876f050a4a7c1aa815500be08ba032d80f251a0a1445e8ea500ca0204466827b00d10206103984f26a65364a70908b07bd01a60658119301e0a1446682691f263e7c7bb8fbd1e820b244534065917a032cc078ea5045e4cf404c82690011017e16d90930c35014671894430e9a3d4440987748077081c1174039807e00e4b64822d1f8660fc82f4039a02613548e14029802a1bf200bc3ef002e01bc01d90c1101e1ddc00a801b005244dc116839f207d00a6037803b07de005c0148fe304b2096ca9e824f05720b0400490bb21ee059c83d4029802e01bc01d83ef2a7254f200bc06f00760e9400a911d003606ec2698017227232346f2825b1ef1005e03780150376006c1f7801705b60ae4037803b1dda39bc21f9662802f01bc00a815503750056014843f081610341f7801700a211d400a803880a3005c014843f07de0144074805f1cde3bb415c81551051017e206809480a3005c014840d07de014202acee3059215a2028c43f012a39bc15c80112e1a05540284017802e0274ac74051a87a26c200bcb53011600a421f840d07de014423781fd002d0146014843f081610341f79655001a3f4c01cc0cd008d00d60068463117900a608c840d012a00d4004803908160fbc2ff80290762203c3bb825b239e52b48cf4029881a00a201ac035081a0464014c40b005100d6206811900820fbc368803505720b5400b4035881a022200bc095002e4982014c43f0052032cb864029887e43ec936809b248d006604a8009073a47fc4999486802f39bc1648918802303a401495910022005c3008018802f005c37e4029802e5edc0064027802e0034a5a97b6802f004400b94cd0c06006608e88d8802f) (q (ReplayFast.packedGroup 6 0x1454013802500e20084015c1171f19009e034802500e200bc01080350d6a00ac028822d0c0a4a340a8819b00f2009c8fb4079821a4a82028c02500e200bc2d38021006a3ccc028810d05ae3b8c7a887750ad24d3c00583fd09aa05fc526852480a30094038802f004200d494f971f02da09f411692251422019c12b89d9200604fc052402b80e200ac0284071805e09c40388077a53e05b2028c02f004200d41af926d045a3a9499e805080d30094034807100423e32015c021005601a400188cb00e3019418f863b2a0500ae01780210c0a1d041af801f0ed21bcc8fb827904fa42a2012c073004a0ae4357822d00420094027802f00fe00ac026c2710067007c0b6402580e6023c010800b045a0094026806500e200cc075822104860282038c08f001601940128073045a0d7c0108033806a49b4019406584e205b41b1863a80673c9c0108569245602bc3ba4025811e002c012803302da0d8c31d8514806700cc0178025004208b401a827100560194912806a80cb00842dd8f5107f61d32019c025006605b4138851480674a34017c02f00ca09c40b6863b06c60c7c005803324ca211c4d84033806600bc032827102da53941c78327126900be010802e806700340108f3100660196006804980425c32019c27105020c9c0f1816d051e09ac1c781b114b900860658033050a01f403b80810066018c024838f071a01ec01a82671a8a01e41b6802100ea037c31d8b53011a5f7446a822b142e01c4032408d810201dc010858f0066018c1b6807504ce0e3c1c6807b0c762d4c0248e71011a187450b8064811b01dc040803300c6099c6a2838f071a01ec31d802116a6012401a852f061e4bf4388817480fb01dc01980630092020401a807906da0ae4010807501be10fc844815d2fba179c089407b801a4f8408c40338022032c03b808102da09dc0198271045a09e402480ab006a01f41b58de9141e05b419c808d00ce05b49128059006e01ec09b905102b501ee033807b10da0662046c06717c20374b98922517e501f603b807d06d5022612782bb05923f2203ec16d04e201dc04080331bd208b40108049006a11c439885270b1d00ce16b836e8043008402492be8043020403b8033045a0224138802100c652e2019c00d023211bc075807d006616e2044c22d010200d4950808930ae06e41a98150811301dc1b782853072018c5a9800b045a012404094bf29ca013c50b805880ef02340319547010202345a9808f045a012494f800d1e4e378c03b843f1daa022445b881701220ae4501409180c6099ca83408f85ba0afc0054077811a08b494f800d16a6114c77f80771da9023604081230119022676a8de308023bd48a7824b21690126a668049011202360b68271106d02260248b53000a0204a6894cd00c60a14a5c82a303463af422984d12ffd012604080050092022411698390c0a0014a728dfa81130a14024c08102da088c138804904161814060408181022d4c034408196a601cc040836f06d60a9c35b8089000a1bf2044c16d04e2088c13c803500221914303819a81030e3c14280df0c3501e623888bd001901ce1708e79001500d6039899500f20204006846708c61de404988bd0dfa01a413c8221045a01340e4828700d6104c01a408180e60204230809500e6020423289950112023426d88fa811b01e44ca8918811301e44ca891900e610fc46b899524c102064ca970c80f32654008970d013a081201ac467006a118c3bc8093065a007203bc17b006101ce065899502325c32038c61d0c2e176421f84b51ce2600c20e852b057214fc0068a1700b2025c291406588260192018c0310515018e031836304ce037c005876b23d601c4954807300ee0cdcc1c96950df501de2a186c1016101ce3b581df033e0c841428f5300821662038c0630ed6037c03a807103be0ca419082851ea61662038c06300ea0d8c005826723d601c4039876b19fa2804afd82af066d01d600a814e80e7018c002850706c6099c8f5828500e61d2c38a83230ed6007c005808512ee163c1ba812f04aa0aec7ec407380c60e34142822f042a1b0c1b1800b04ce47ac03880050a0e007c00680df01960cdc20e82ab044e07b40688489090e02142098471065a49ac29b855900ce047c24a84e31b4901c63748543013602c4117827f083901b61c6895880c72d4c142929f04ce01a43b5839103ae12f4031800b2d2a60e4036964509321072036d46d0b1e0dd4048406380d2037c36a806d0d8251b494f858f00c501b6116814b2fca3ffc1be406993720b940054063801a114c75e8eff140e3b5201ec02d03c208a405a8063007a07d4812801f03dd00f603181e104520d8401680b5007a00c4145858924e2201c47988bd03dd018e0f08229005a0a5c11f403d83c201cc2be8228806305a4016c03102be076c062802d01460384067933e8063057c03a81db0eb603841b0802d014615aca1a88c7114a00c2016c03d005a162445e81db007a00b4aae81650ce603840af836100ea031418388aa805b00f400f815f01c20a2c2bf8075017a07941b081db018a05b418389d312ce00b4403880102ca20cc44f922528e2106426f8458807b038407181db03ee057a018d227050a03d2005c0310202007c005403180c600441c0803101e22f2a018c00b007a5d4c2ac80630062) (ReplayFast.packedGroup 6 0x4cb2c806c8013001400780b5000605b4045983b06360022009c54316a6068a008c011007a19d401680d7301e376c009801917421d6c32a9415162d00666ed803d005a00449678425005a00f419c8381284e2d7a009d80f0702006400980fb16bd00663b5800f0dfe1b6401e802d001a004405a8019174219541b080211f06018c5aa4019805a0044967957508490046019816d0032007c0088363001600740ec8bb50ec200140078b311bb660e409d8c7905a230fa00ec01d00320ce400f8b0504924dbc016401d8022006403183630672007c00280ad0016050428b8a5f02aa096c0078f3c80330074018813102da007c0138265005615dc0028ddb015a00642c78361004a003c28b91588063007c01380ad04ca00ac0189575006900c601e83612bd500ae1088655000a003c37e80ad0d8615bc2b24027803e07643b08181176a2cc405a80ad0ae204f41c9401f80be315c00f802706c22ec2013c02700be315c00881790426003432a80631f0602d45d84027815a017c62b801102f2084c19c8363176231f400580b50afa051436281bf26aa51c200ec16d00230044013801d005a09245968b310402195405687090696295200ec011166200b41248031160a007494380b5165621b4aae8b26802300ac008801f803e31f2008c02b004e07640088349176900460028ddb005631e428880ad00222ed2015c0270056001400786fd0d865094056402b804e007c0158bb10caa1d6c33b80ac8057084c0028ddb001e1bf411b86c30a2203941084027989e07540138c4b052e2e9a013c01f189e2e9c62081d5267e200c40387a30f2a00ac6218b1f004e02b2015c1d5044a31049c38c450ed207fc29685b7189200ac0564035819207dc0c8402ba67e201c3fe87b106b215f438387a91db6132ca034027827a07e410b8172804b169c016803d162a0492008c7610ae24b2c93c801110f606bc09e9550804319d41bb875b0e120f4ca0e401d83e607c40164019a8da608cbe74013960a08a401692cf162d004601e857124f200b2007c0150045001e0088fdd04b63cba002c003000a001c0b6800f0ed20dbc1b5822f003a004c11d831f0b9a0d541874013847208ec10c400f80260044001800f003208bc0a794b3030a47fa00cc1dd001f00140098003045e053c146820700420064007831f048e175c2ef82b72baa1b9c0b59563069a0cb200cc00702da09cc001822f000a0bbc02581b506d5003e0018007001e00141178207029e0084a1c816d04ea0ae4130801104a601cc20e911d22fe006412d90f1138641b200ccf6713863d22007c00702da001400880030016003c117814f040e008413a9439003201cc20e89af22fd006600395030009003e001833b045d001e007800716a60082007c019000e2d4c002838d0ed6004c001802505b6002c0a3800f25521bfc11780270dca24c2013c011149e209c15d825b029243c41fb90da801f0b6c37982b1013e003c4ba402580321dac00980110df257ec40f86070dc21b8c962972d06590066003876b003e0712003c023000a0e34003876b0026004400180451e9e0d34175814f040e1ecc370805d00b6245c1428a2d0d36014c0394007803a00640058023000e00141c6876b0026051c01282070561007600e8022804b1bccc278fcf149d0066002836300460044001803b029e1114b864007800a0e343b580131402207c37c8cfd0dc201cc34d8ce70659001600980190046009400280070659009600c80232aca023c020801300061bf4c1d86b5004a05b441d87b3051a5f94159806106a2269a012c76b00c660e4146896e80430044b86401980223cc2009c013003e00640118011004238bc79840218032008c0b6826100b210fc4ec80110006453c82585eb0be621848a240198046006400ec011029e5c3200cc01300460064373814f02da098402c8011000647fc89185f320ca321415c921680331da4001803b0561004e012803700b21b0c011806f004e019c008802b00420a1408f801d244e018c4518013113e51c42ac94ca80270044001801300310086033967d004200be38092d4805700dc03389d906c20ccc1428bf91756080498240218042019a012c0230dfa01d4015835504a601d4008800300b2009415c82e5138e3d44b64870c8057008c37e8075004e019c0088003050a1dac08f802b038a0062015c01100b20094172836300550096005833b004900ae00e8036804f10fc1368158804b3b2c0d291388047000c117402197c207dc69a401d80ce4c3468b81f717ad000e00880030d860124038805100e5000e00e80212e1a008c00180350206489401281172eee240c0018025006a008c91281172eee011c08c8103057210fc00e80211cde3e447c3960b1ef60b6c79995e6804b00d4011802f0232489402382b9087e000c081801d00421bf4041806b1f423efc1f98e6e804700cc0174003805e00840128003003a232c8fb82db003e0dba00ec04d005d000e0128027005e03cc001827100ca01da001c025004e00bc0798021006a08b400182db05b21804a288109253e3a7c144810f02da4894bbb80231a1a400c20e80a503063d62001c025004e008401786fd006a000c0ce801f140205b40638a2b0039009e01080510056009a028c02f04e205b494f806502a9009e01088cb2a9a47da012c02500e2))) (q (ReplayFast.packedGroup 4 0x5437e8003001601bc00b801b0116001c1b78063307207f4a5f8089009d001e00280150006002c037801705920aec00d805528de001a001c003002600241a283a50152010c00897268013001400a800d00060022006c0030026010c006800f074a0d1415e8011841e04b2007c22d00260ae40078b5307de003404a803f1cde3ed4b6497f0801f0d5400940038026010c00c801500064a340b6800f2db254d417482db11a2248a001c019002a004c00e828500222d4c00d86fd00060b6c4da401d8032004c007816d002a08b4021815303d2243c37e827305b6007412e400f801e006600982fd00c210fc15c82bd074a0eb2009c005002a006494682850022000c00c8285000a005411680290026181400d83ef057260ec95483531bb660e41b482590bd60e341b1812b145e4d3a00cc013000a08b4014816d0032007620480450d86005400d983b25521e9411e81b9041a007402b864504760dac491401dacfa1094131890906ae19540174019800a004c204816d04c208b40378017002a466482f91c3201e527c2f98e2b2a91004e002801500de005c1f782b9012a00e4a9e400f87de0ae40434003810a376c148800301f500261748ea53076175cba996530b2610cc0a14003800608bc0048005001a003cc1c8ddb050a00440d982672b1e) (q (ReplayFast.packedGroup 1 0x258a000c00500de005c001800b000e20a4163822d05760b2c00a801b0662003400093f30011003600a801b1c9a3e12004c25b1ec5001e0018155000a) (ReplayFast.packedGroup 0 0x118003001600140378017000e20a40008543058e0aec00a801b27e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35570 : (runProg 6 (evenMask 217) (s35570,get4 s35570 0) p35570).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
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
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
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
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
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
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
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
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6141 := (m.poolC false [9, 39] [30] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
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
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h18 h22 h40 h76 h78 h82 h84 h86 h88 h92 h104 h106 h116 h124 h126
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s35570 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3615,(R (R Z7138 u40 40) u104 104),(R u1 Z3 1)⟩,⟨(R u15 Z767 15),(R Z4550 u126 126),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1834,(R (R Z5158 u78 78) u106 106),Z1834,Z1834⟩,⟨(R u113 Z2572 113),Z6078,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3762,Z7434,(R Z166 u20 20)⟩,⟨Z1171,(R (R Z4750 u76 76) u126 126),Z1171,Z1171⟩,⟨(R Z2002 u40 40),Z5509,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2841 127),(R (R Z6634 u40 40) u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4028,(R Z7642 u92 92),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1390 u92 92),(R Z4900 u126 126),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2238,(R Z5632 u106 106),Z2238,Z2238⟩,⟨(R u124 (R (R Z3123 u92 92) u116 116) 124),Z6847,(R u124 (R (R Z3123 u92 92) u116 116) 124),(R u124 (R (R Z3123 u92 92) u116 116) 124)⟩⟩,⟨⟨Z582,Z4348,(R Z7756 u116 116),Z582⟩,⟨Z1606,(R Z5025 u76 76),Z1606,Z1606⟩,⟨Z2369,Z5775,Z2369,Z2369⟩,⟨Z3327,Z6988,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,Z7163,(R u65 Z29 65)⟩,⟨(R u84 Z949 84),Z4612,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1892,(R Z5183 u78 78),Z1892,Z1892⟩,⟨(R (R Z2669 u20 20) u60 60),Z6310,(R (R Z2669 u20 20) u60 60),(R (R Z2669 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3826,(R (R Z7461 u40 40) u104 104),(R u65 Z233 65)⟩,⟨Z1264,Z4810,Z1264,Z1264⟩,⟨Z2095,Z5539,Z2095,Z2095⟩,⟨(R (R Z2906 u104 104) u116 116),Z6718,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4096 u76 76) u106 106),(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),(R u65 Z440 65)⟩,⟨Z1479,(R Z4955 u76 76),Z1479,Z1479⟩,⟨(R Z2265 u60 60),(R Z5679 u126 126),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3197,Z6869,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z657 79),Z4404,(R (R Z7781 u40 40) u104 104),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5053 u76 76) u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5811,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3433,Z7008,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3697,Z7343,(R u65 Z62 65)⟩,⟨(R Z1070 u86 86),(R Z4660 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1929,Z5443,Z1929,Z1929⟩,⟨(R u113 Z2744 113),Z6442,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z277,Z3874,(R Z7576 u92 92),Z277⟩,⟨(R u18 Z1296 18),(R Z4848 u126 126),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2141,Z5562,Z2141,Z2141⟩,⟨Z2961,Z6746,Z2961,Z2961⟩⟩,⟨⟨Z475,(R Z4146 u78 78),Z7693,Z475⟩,⟨Z1504,(R Z4976 u76 76),Z1504,Z1504⟩,⟨Z2328,Z5721,Z2328,Z2328⟩,⟨(R u127 Z3248 127),Z6899,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z697,Z4456,(R (R Z7823 u40 40) u104 104),Z697⟩,⟨(R Z1762 u106 106),(R Z5107 u78 78),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2509 49),(R (R Z5849 u106 106) u126 126),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3488,Z7058,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3729,(R (R Z7379 u40 40) u104 104),(R u65 Z118 65)⟩,⟨Z1129,Z4710,Z1129,Z1129⟩,⟨Z1957,Z5470,Z1957,Z1957⟩,⟨(R Z2800 u126 126),(R Z6558 u116 116),(R Z2800 u126 126),(R Z2800 u126 126)⟩⟩,⟨⟨(R u15 Z320 15),Z3992,(R (R Z7613 u40 40) u104 104),(R u15 Z320 15)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z4869 u106 106),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2158,Z5598,Z2158,Z2158⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6823 u92 92),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4178 u78 78),Z7728,(R u15 Z518 15)⟩,⟨(R u22 Z1520 22),(R Z5006 u76 76),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2352,(R Z5751 u126 126),Z2352,Z2352⟩,⟨(R u63 Z3272 63),(R Z6959 u92 92),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4504,Z7842,(R u79 Z748 79)⟩,⟨Z1809,(R Z5138 u78 78),Z1809,Z1809⟩,⟨(R u113 Z2535 113),(R (R Z6003 u40 40) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3542,(R Z7108 u92 92),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3619,Z7147,(R u1 Z12 1)⟩,⟨(R u79 Z794 79),Z4558,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1848,(R Z5162 u78 78),Z1848,Z1848⟩,⟨Z2594,Z6110,Z2594,Z2594⟩⟩,⟨⟨(R u84 Z179 84),Z3767,Z7440,(R u84 Z179 84)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4758 u78 78),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2022,(R Z5514 u106 106),Z2022,Z2022⟩,⟨(R u127 Z2850 127),(R (R (R Z6642 u40 40) u104 104) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z390,Z4036,(R Z7647 u92 92),Z390⟩,⟨Z1397,(R (R Z4910 u76 76) u78 78),Z1397,Z1397⟩,⟨Z2243,Z5647,Z2243,Z2243⟩,⟨(R u63 Z3128 63),Z6852,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z588,Z4356,Z7762,Z588⟩,⟨(R Z1630 u24 24),(R (R Z5036 u76 76) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2376,(R Z5782 u126 126),Z2376,Z2376⟩,⟨Z3359,Z6993,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3665,Z7169,(R u65 Z34 65)⟩,⟨(R u84 Z953 84),Z4630,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1897,(R (R Z5189 u78 78) u126 126),Z1897,Z1897⟩,⟨(R (R Z2673 u20 20) u60 60),(R (R Z6323 u40 40) u104 104),(R (R Z2673 u20 20) u60 60),(R (R Z2673 u20 20) u60 60)⟩⟩,⟨⟨Z244,Z3831,(R (R (R Z7471 u40 40) u104 104) u116 116),Z244⟩,⟨Z1273,Z4817,Z1273,Z1273⟩,⟨Z2108,(R Z5544 u106 106),Z2108,Z2108⟩,⟨(R u49 Z2920 49),(R (R Z6724 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4108 u76 76),(R Z7674 u92 92),(R u65 Z449 65)⟩,⟨Z1483,(R (R Z4959 u76 76) u106 106),Z1483,Z1483⟩,⟨(R u124 Z2274 124),Z5699,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3201,Z6879,Z3201,Z3201⟩⟩,⟨⟨(R Z669 u78 78),(R Z4418 u126 126),(R Z7794 u116 116),(R Z669 u78 78)⟩,⟨Z1726,(R Z5091 u78 78),Z1726,Z1726⟩,⟨(R Z2475 u40 40),(R Z5818 u106 106),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3451,(R (R Z7018 u40 40) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3704,Z7349,(R u65 Z68 65)⟩,⟨Z1075,(R (R Z4670 u106 106) u126 126),Z1075,Z1075⟩,⟨Z1933,Z5449,Z1933,Z1933⟩,⟨Z2755,(R (R Z6482 u92 92) u116 116),Z2755,Z2755⟩⟩,⟨⟨(R Z296 u86 86),Z3878,Z7582,(R Z296 u86 86)⟩,⟨(R u18 Z1302 18),Z4854,(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2145,(R Z5567 u106 106),Z2145,Z2145⟩,⟨(R Z2987 u60 60),Z6780,(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨Z482,(R Z4154 u78 78),(R Z7702 u116 116),Z482⟩,⟨(R u22 Z1508 22),(R (R Z4984 u76 76) u106 106),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨Z2338,Z5728,Z2338,Z2338⟩,⟨(R u127 Z3253 127),Z6927,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4468 u126 126),(R (R (R Z7827 u40 40) u104 104) u116 116),(R u15 Z730 15)⟩,⟨Z1782,(R Z5112 u78 78),Z1782,Z1782⟩,⟨(R u49 Z2518 49),Z5863,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3495,Z7069,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3738,Z7387,(R u65 Z129 65)⟩,⟨(R Z1151 u24 24),(R Z4728 u126 126),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z1967,(R Z5480 u126 126),Z1967,Z1967⟩,⟨(R (R Z2804 u86 86) u126 126),(R (R Z6575 u40 40) u104 104),(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩⟩,⟨⟨(R u79 Z340 79),Z4002,(R (R Z7617 u40 40) u104 104),(R u79 Z340 79)⟩,⟨Z1343,(R Z4875 u126 126),Z1343,Z1343⟩,⟨Z2191,Z5605,Z2191,Z2191⟩,⟨(R u127 Z3056 127),(R Z6828 u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4316,Z7736,(R u79 Z551 79)⟩,⟨(R (R Z1549 u78 78) u126 126),(R Z5012 u76 76),(R (R Z1549 u78 78) u126 126),(R (R Z1549 u78 78) u126 126)⟩,⟨Z2357,Z5757,Z2357,Z2357⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z6968 u116 116),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4520,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1814,(R Z5142 u78 78),Z1814,Z1814⟩,⟨(R u113 Z2540 113),Z6022,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3560,(R Z7114 u92 92),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R (R Z7154 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4572,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1866 u104 104),(R Z5168 u78 78),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2609 49),(R (R Z6142 u40 40) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z194,Z3774,(R (R Z7446 u40 40) u104 104),Z194⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4765 u78 78),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2028 u104 104),(R Z5531 u126 126),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2860,(R (R Z6650 u40 40) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R Z401 u104 104),(R Z4048 u126 126),(R (R (R Z7653 u40 40) u92 92) u104 104),(R Z401 u104 104)⟩,⟨(R (R Z1418 u20 20) u60 60),(R (R (R Z4914 u76 76) u78 78) u106 106),(R (R Z1418 u20 20) u60 60),(R (R Z1418 u20 20) u60 60)⟩,⟨Z2249,Z5660,Z2249,Z2249⟩,⟨(R u127 Z3164 127),Z6857,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z618,(R Z4368 u126 126),(R Z7766 u116 116),Z618⟩,⟨(R Z1655 u92 92),(R (R (R Z5041 u76 76) u106 106) u126 126),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R (R Z2398 u78 78) u126 126),(R Z5789 u106 106),(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨Z3394,(R Z6998 u116 116),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3672,Z7297,(R u18 (R u1 Z38 1) 18)⟩,⟨Z1023,Z4638,Z1023,Z1023⟩,⟨Z1906,Z5422,Z1906,Z1906⟩,⟨(R u49 Z2719 49),Z6346,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z256,Z3847,Z7481,Z256⟩,⟨Z1283,(R Z4825 u126 126),Z1283,Z1283⟩,⟨(R Z2131 u106 106),(R Z5550 u126 126),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2943 113),Z6729,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z459,(R Z4130 u78 78),(R Z7680 u92 92),Z459⟩,⟨Z1495,(R (R Z4965 u76 76) u126 126),Z1495,Z1495⟩,⟨Z2295,Z5711,Z2295,Z2295⟩,⟨(R u63 Z3233 63),(R Z6889 u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z689,Z4426,(R (R (R Z7800 u40 40) u104 104) u116 116),Z689⟩,⟨Z1735,(R Z5098 u78 78),Z1735,Z1735⟩,⟨(R Z2479 u40 40),(R Z5834 u126 126),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3456,Z7023,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3710,Z7357,(R u1 Z89 1)⟩,⟨(R u22 Z1084 22),Z4684,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1943,Z5454,Z1943,Z1943⟩,⟨Z2764,(R (R Z6506 u40 40) u104 104),Z2764,Z2764⟩⟩,⟨⟨Z300,Z3885,(R (R Z7590 u40 40) u104 104),Z300⟩,⟨(R u18 Z1306 18),Z4859,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2149,Z5574,Z2149,Z2149⟩,⟨(R Z2991 u60 60),Z6785,(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z4160 u78 78),(R (R Z7716 u40 40) u104 104),(R (R Z506 u76 76) u78 78)⟩,⟨Z1512,(R Z4991 u76 76),Z1512,Z1512⟩,⟨Z2343,(R Z5734 u106 106),Z2343,Z2343⟩,⟨(R u127 Z3259 127),Z6935,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4482,(R (R (R Z7831 u40 40) u104 104) u116 116),(R u15 Z738 15)⟩,⟨Z1789,(R (R Z5120 u78 78) u106 106),Z1789,Z1789⟩,⟨(R u113 Z2527 113),Z5954,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3505,Z7098,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z146,Z3745,Z7412,Z146⟩,⟨(R u88 Z1156 88),(R Z4740 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z1971 u104 104),(R Z5490 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u63 Z2811 63),Z6598,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4010,Z7625,(R u79 Z346 79)⟩,⟨Z1361,(R Z4884 u106 106),Z1361,Z1361⟩,⟨Z2217,(R Z5610 u106 106),Z2217,Z2217⟩,⟨(R u127 Z3063 127),Z6834,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4324,(R (R Z7748 u40 40) u104 104),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5016 u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2361,Z5764,Z2361,Z2361⟩,⟨Z3317,(R (R (R Z6975 u40 40) u92 92) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z759 15),(R Z4528 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1820,(R Z5148 u78 78),Z1820,Z1820⟩,⟨(R u49 Z2544 49),Z6050,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3582,Z7129,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,Z7158,(R u65 Z25 65)⟩,⟨(R (R Z939 u17 17) u20 20),(R Z4587 u126 126),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨Z1871,(R (R Z5174 u78 78) u106 106),Z1871,Z1871⟩,⟨(R u113 Z2634 113),(R (R Z6266 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3799,Z7452,(R u65 Z225 65)⟩,⟨Z1241,Z4803,Z1241,Z1241⟩,⟨Z2087,(R Z5535 u106 106),Z2087,Z2087⟩,⟨(R (R Z2884 u24 24) u40 40),Z6710,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4064 u76 76),(R (R (R Z7660 u40 40) u92 92) u104 104),(R u1 Z423 1)⟩,⟨Z1469,(R (R Z4918 u76 76) u78 78),Z1469,Z1469⟩,⟨Z2257,Z5669,Z2257,Z2257⟩,⟨Z3182,(R (R Z6865 u40 40) u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z622 15),Z4384,(R (R Z7777 u40 40) u104 104),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5047 u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5799 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3412,Z7003,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3683,(R (R Z7325 u40 40) u104 104),(R u1 Z42 1)⟩,⟨Z1063,(R Z4652 u106 106),Z1063,Z1063⟩,⟨Z1920,(R Z5430 u126 126),Z1920,Z1920⟩,⟨(R u113 Z2733 113),Z6414,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3861,(R Z7567 u92 92),(R u22 Z263 22)⟩,⟨Z1288,Z4839,Z1288,Z1288⟩,⟨Z2137,Z5555,Z2137,Z2137⟩,⟨(R u113 Z2953 113),Z6740,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z470,(R Z4138 u78 78),(R Z7687 u92 92),Z470⟩,⟨Z1500,(R (R Z4972 u76 76) u106 106),Z1500,Z1500⟩,⟨Z2318,(R Z5716 u126 126),Z2318,Z2318⟩,⟨(R u63 Z3238 63),(R (R Z6894 u40 40) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z693,(R Z4444 u106 106),(R (R Z7819 u40 40) u104 104),Z693⟩,⟨Z1751,(R Z5103 u78 78),Z1751,Z1751⟩,⟨(R Z2502 u104 104),(R Z5843 u106 106),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3463,Z7029,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3721,Z7365,(R u1 Z104 1)⟩,⟨(R u22 (R u18 Z1094 18) 22),Z4698,(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨Z1949,(R Z5463 u126 126),Z1949,Z1949⟩,⟨(R u22 Z2773 22),Z6534,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u15 Z309 15),(R Z3976 u76 76),Z7600,(R u15 Z309 15)⟩,⟨Z1324,Z4863,Z1324,Z1324⟩,⟨Z2153,Z5581,Z2153,Z2153⟩,⟨Z3018,(R (R Z6811 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z4170 u78 78),Z7723,(R (R Z510 u78 78) u106 106)⟩,⟨Z1516,(R Z5002 u76 76),Z1516,Z1516⟩,⟨Z2348,(R Z5742 u126 126),Z2348,Z2348⟩,⟨Z3264,Z6941,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z743 79),Z4494,(R Z7837 u116 116),(R u79 Z743 79)⟩,⟨Z1798,(R Z5129 u78 78),Z1798,Z1798⟩,⟨(R u113 Z2531 113),Z5990,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3536,Z7103,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z159,Z3758,(R Z7423 u92 92),Z159⟩,⟨(R u88 Z1162 88),(R (R Z4744 u76 76) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1975,(R Z5498 u126 126),Z1975,Z1975⟩,⟨(R u63 Z2826 63),Z6626,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4018,(R Z7637 u92 92),(R Z374 u24 24)⟩,⟨Z1382,Z4890,Z1382,Z1382⟩,⟨Z2224,(R Z5618 u106 106),Z2224,Z2224⟩,⟨(R u124 (R (R Z3119 u92 92) u116 116) 124),(R (R Z6841 u40 40) u104 104),(R u124 (R (R Z3119 u92 92) u116 116) 124),(R u124 (R (R Z3119 u92 92) u116 116) 124)⟩⟩,⟨⟨Z577,Z4340,(R (R Z7752 u40 40) u104 104),Z577⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5021 u76 76),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2365,(R Z5769 u106 106),Z2365,Z2365⟩,⟨Z3321,(R Z6981 u92 92),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z763 15),Z4538,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1827,(R Z5153 u78 78),Z1827,Z1827⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6066,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3594,Z7133,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3616,Z7139,(R u1 Z5 1)⟩,⟨(R u15 Z768 15),(R Z4552 u126 126),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1838,(R Z5159 u78 78),Z1838,Z1838⟩,⟨(R u113 Z2573 113),(R Z6090 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3763,Z7436,(R Z167 u20 20)⟩,⟨Z1181,(R Z4753 u78 78),Z1181,Z1181⟩,⟨Z2015,Z5510,Z2015,Z2015⟩,⟨(R u127 Z2846 127),(R (R Z6635 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4030,(R Z7643 u92 92),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1392 u92 92),(R Z4902 u126 126),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2240,(R Z5634 u106 106),Z2240,Z2240⟩,⟨Z3124,Z6848,Z3124,Z3124⟩⟩,⟨⟨Z585,Z4350,Z7758,Z585⟩,⟨(R Z1627 u24 24),(R Z5026 u76 76),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2370,Z5776,Z2370,Z2370⟩,⟨Z3351,Z6990,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,Z7165,(R u65 Z30 65)⟩,⟨(R u84 Z950 84),(R Z4620 u126 126),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1893,(R Z5184 u78 78),Z1893,Z1893⟩,⟨(R Z2670 u20 20),Z6314,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u65 Z237 65),Z3827,(R (R Z7468 u40 40) u104 104),(R u65 Z237 65)⟩,⟨Z1265,(R Z4812 u126 126),Z1265,Z1265⟩,⟨Z2102,(R Z5541 u126 126),Z2102,Z2102⟩,⟨Z2912,Z6720,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z441 65),(R Z4098 u76 76),(R (R (R Z7671 u40 40) u92 92) u104 104),(R u65 Z441 65)⟩,⟨Z1480,(R Z4956 u76 76),Z1480,Z1480⟩,⟨(R Z2267 u60 60),(R Z5689 u106 106),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3198,Z6870,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z658 79),Z4408,Z7782,(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5055 u76 76) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5813 u126 126),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3434,(R (R Z7009 u40 40) u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3699,(R (R Z7346 u40 40) u104 104),(R u65 Z63 65)⟩,⟨(R Z1071 u86 86),(R Z4662 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1930,Z5444,Z1930,Z1930⟩,⟨(R u113 Z2745 113),(R Z6450 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z286,Z3875,(R Z7577 u92 92),Z286⟩,⟨(R u18 Z1297 18),Z4849,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2142,Z5563,Z2142,Z2142⟩,⟨Z2965,Z6747,Z2965,Z2965⟩⟩,⟨⟨Z476,(R Z4148 u78 78),(R Z7694 u116 116),Z476⟩,⟨(R u22 Z1505 22),(R (R Z4978 u76 76) u126 126),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2329,Z5722,Z2329,Z2329⟩,⟨(R u127 Z3249 127),Z6917,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4458,(R (R (R Z7824 u40 40) u104 104) u116 116),(R u15 Z726 15)⟩,⟨(R Z1763 u106 106),(R (R Z5108 u78 78) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2511 49),(R (R Z5851 u106 106) u126 126),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3489,(R (R Z7061 u40 40) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3730,(R (R (R Z7380 u40 40) u104 104) u116 116),(R u65 Z126 65)⟩,⟨Z1141,Z4712,Z1141,Z1141⟩,⟨Z1958,(R Z5472 u126 126),Z1958,Z1958⟩,⟨(R (R Z2801 u86 86) u126 126),Z6562,(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩⟩,⟨⟨(R u79 Z328 79),Z3994,(R (R Z7614 u40 40) u104 104),(R u79 Z328 79)⟩,⟨(R Z1339 u82 82),Z4870,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2159,Z5599,Z2159,Z2159⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z6824 u92 92),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4180 u78 78),Z7729,(R u15 Z519 15)⟩,⟨Z1527,(R Z5008 u76 76),Z1527,Z1527⟩,⟨Z2353,Z5753,Z2353,Z2353⟩,⟨(R u63 Z3273 63),Z6960,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4510 u126 126),Z7845,(R u79 Z749 79)⟩,⟨Z1810,(R Z5139 u78 78),Z1810,Z1810⟩,⟨(R u113 Z2536 113),Z6006,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3543,(R (R (R Z7111 u40 40) u92 92) u104 104),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3620,Z7150,(R (R u1 Z18 1) u17 17)⟩,⟨(R (R Z810 u76 76) u78 78),Z4560,(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1853,(R (R Z5164 u78 78) u126 126),Z1853,Z1853⟩,⟨(R u49 Z2596 49),Z6118,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u84 Z183 84),Z3769,(R Z7441 u116 116),(R u84 Z183 84)⟩,⟨(R u88 Z1217 88),(R Z4759 u78 78),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2024 u104 104),Z5517,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2852 127),(R (R (R Z6643 u40 40) u104 104) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4038,(R Z7648 u92 92),(R u88 Z391 88)⟩,⟨Z1400,(R (R Z4911 u76 76) u78 78),Z1400,Z1400⟩,⟨Z2244,(R Z5649 u126 126),Z2244,Z2244⟩,⟨(R u63 Z3140 63),(R Z6853 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z589,Z4358,(R Z7763 u116 116),Z589⟩,⟨(R Z1631 u24 24),(R (R Z5037 u76 76) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2395 u106 106) u126 126),Z5783,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3378,(R (R Z6994 u40 40) u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z35,Z3666,(R Z7171 u116 116),Z35⟩,⟨Z969,Z4632,Z969,Z969⟩,⟨Z1899,(R (R Z5191 u78 78) u126 126),Z1899,Z1899⟩,⟨Z2700,Z6326,Z2700,Z2700⟩⟩,⟨⟨Z247,Z3832,(R (R Z7472 u40 40) u104 104),Z247⟩,⟨Z1274,(R Z4819 u106 106),Z1274,Z1274⟩,⟨Z2109,Z5546,Z2109,Z2109⟩,⟨(R u49 Z2921 49),Z6725,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4112 u76 76),(R Z7676 u92 92),(R u65 Z450 65)⟩,⟨Z1490,(R Z4961 u76 76),Z1490,Z1490⟩,⟨(R u124 Z2276 124),Z5708,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3202,(R Z6881 u116 116),Z3202,Z3202⟩⟩,⟨⟨Z676,(R Z4420 u126 126),(R (R Z7797 u40 40) u104 104),Z676⟩,⟨Z1727,(R Z5092 u78 78),Z1727,Z1727⟩,⟨(R Z2476 u40 40),(R Z5819 u106 106),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3452,(R (R (R Z7019 u40 40) u104 104) u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3706,Z7351,(R u65 Z70 65)⟩,⟨(R u22 (R u18 Z1081 18) 22),(R (R Z4672 u106 106) u126 126),(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨Z1934,Z5450,Z1934,Z1934⟩,⟨(R u22 Z2757 22),(R Z6486 u92 92),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3879,Z7584,(R (R Z297 u78 78) u86 86)⟩,⟨(R u18 Z1303 18),Z4855,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2146,(R Z5568 u106 106),Z2146,Z2146⟩,⟨(R Z2988 u60 60),(R Z6781 u92 92),(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨Z483,(R Z4155 u78 78),(R (R Z7713 u40 40) u104 104),Z483⟩,⟨(R u22 Z1509 22),(R Z4985 u76 76),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2340,(R Z5731 u126 126),Z2340,Z2340⟩,⟨(R u127 Z3254 127),Z6930,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4470,(R (R Z7828 u40 40) u104 104),(R u15 Z731 15)⟩,⟨Z1786,(R (R Z5114 u78 78) u126 126),Z1786,Z1786⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z5865 u126 126),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3496,(R (R Z7075 u40 40) u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3739,(R Z7389 u116 116),(R u65 Z130 65)⟩,⟨(R Z1153 u24 24),(R (R Z4733 u76 76) u78 78),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1968,(R Z5481 u106 106),Z1968,Z1968⟩,⟨(R (R Z2805 u86 86) u126 126),Z6578,(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩⟩,⟨⟨(R u79 Z341 79),Z4004,Z7618,(R u79 Z341 79)⟩,⟨Z1344,(R Z4876 u106 106),Z1344,Z1344⟩,⟨Z2211,(R Z5607 u126 126),Z2211,Z2211⟩,⟨(R u127 Z3057 127),Z6829,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4318,Z7739,(R u79 Z555 79)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u126 126),(R Z5013 u76 76),(R (R (R Z1550 u78 78) u86 86) u126 126),(R (R (R Z1550 u78 78) u86 86) u126 126)⟩,⟨Z2358,Z5758,Z2358,Z2358⟩,⟨(R u127 (R u124 Z3297 124) 127),Z6969,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4522,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1815,(R Z5144 u78 78),Z1815,Z1815⟩,⟨Z2541,Z6026,Z2541,Z2541⟩,⟨Z3561,(R Z7116 u92 92),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,(R (R (R Z7155 u40 40) u104 104) u116 116),(R u65 Z22 65)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u20 20),Z4576,(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5171 u78 78) u126 126),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u49 Z2610 49),(R (R Z6143 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3793,Z7448,(R u1 Z201 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z4767 u78 78) u126 126),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2029,Z5532,Z2029,Z2029⟩,⟨Z2870,(R (R Z6651 u40 40) u104 104),Z2870,Z2870⟩⟩,⟨⟨Z406,(R (R Z4050 u76 76) u78 78),(R Z7654 u92 92),Z406⟩,⟨(R (R Z1420 u20 20) u60 60),(R (R Z4915 u76 76) u78 78),(R (R Z1420 u20 20) u60 60),(R (R Z1420 u20 20) u60 60)⟩,⟨Z2251,(R Z5662 u126 126),Z2251,Z2251⟩,⟨(R u127 Z3165 127),Z6859,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4372,(R Z7767 u116 116),(R u15 Z619 15)⟩,⟨Z1659,(R Z5043 u76 76),Z1659,Z1659⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),(R Z5796 u106 106),(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨Z3395,Z6999,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3677,Z7298,(R u1 Z39 1)⟩,⟨(R u22 Z1025 22),Z4640,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1911,(R Z5424 u106 106),Z1911,Z1911⟩,⟨(R u113 Z2727 113),(R Z6402 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z258,Z3848,Z7484,Z258⟩,⟨Z1285,Z4828,Z1285,Z1285⟩,⟨(R Z2133 u106 106),(R Z5552 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2946 113),Z6733,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z460,(R Z4132 u78 78),(R Z7681 u92 92),Z460⟩,⟨Z1496,(R Z4968 u76 76),Z1496,Z1496⟩,⟨Z2300,Z5712,Z2300,Z2300⟩,⟨(R u63 Z3234 63),Z6891,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z690,Z4428,(R (R Z7801 u40 40) u104 104),Z690⟩,⟨Z1736,(R Z5099 u78 78),Z1736,Z1736⟩,⟨Z2492,(R Z5839 u106 106),Z2492,Z2492⟩,⟨Z3458,(R Z7024 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,Z7358,(R u1 Z91 1)⟩,⟨(R u22 Z1085 22),(R Z4692 u126 126),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z1944,Z5455,Z1944,Z1944⟩,⟨Z2767,(R (R Z6507 u40 40) u104 104),Z2767,Z2767⟩⟩,⟨⟨(R u15 Z302 15),Z3886,Z7592,(R u15 Z302 15)⟩,⟨(R u18 Z1308 18),Z4860,(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2150,Z5577,Z2150,Z2150⟩,⟨(R u124 Z2995 124),(R (R Z6786 u40 40) u104 104),(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R Z4162 u78 78) u106 106),(R (R Z7717 u40 40) u104 104),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1513,(R Z4993 u76 76),Z1513,Z1513⟩,⟨Z2344,(R Z5735 u106 106),Z2344,Z2344⟩,⟨(R u127 Z3260 127),Z6936,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4484,(R (R Z7832 u40 40) u104 104),(R u15 Z739 15)⟩,⟨Z1791,(R (R Z5126 u78 78) u126 126),Z1791,Z1791⟩,⟨(R u113 Z2528 113),Z5958,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3517,(R (R Z7100 u40 40) u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z150,Z3746,Z7413,Z150⟩,⟨(R u88 Z1158 88),(R Z4741 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z1972 u104 104),(R Z5491 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z2814 63),(R (R Z6603 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z349,Z4012,(R Z7630 u116 116),Z349⟩,⟨Z1364,(R Z4885 u106 106),Z1364,Z1364⟩,⟨Z2218,Z5611,Z2218,Z2218⟩,⟨(R u124 Z3100 124),(R Z6836 u116 116),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z568,Z4326,(R (R Z7749 u40 40) u104 104),Z568⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5017 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2362,Z5765,Z2362,Z2362⟩,⟨Z3318,(R Z6976 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z760 15),Z4532,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1821,(R Z5149 u78 78),Z1821,Z1821⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6054 u92 92),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3585,(R (R Z7130 u40 40) u104 104),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,Z7159,(R u65 Z26 65)⟩,⟨(R (R Z940 u17 17) u20 20),(R Z4588 u126 126),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z1873,(R (R Z5175 u78 78) u106 106),Z1873,Z1873⟩,⟨(R u113 Z2635 113),(R (R Z6267 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3800,(R (R Z7454 u40 40) u104 104),(R u65 Z226 65)⟩,⟨(R Z1259 u17 17),Z4804,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2089,Z5536,Z2089,Z2089⟩,⟨(R (R Z2885 u24 24) u40 40),Z6713,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4080 u76 76),(R (R (R Z7667 u40 40) u92 92) u104 104),(R u1 Z426 1)⟩,⟨Z1470,(R (R (R Z4920 u76 76) u78 78) u126 126),Z1470,Z1470⟩,⟨Z2260,(R Z5671 u126 126),Z2260,Z2260⟩,⟨Z3189,(R (R (R Z6866 u40 40) u104 104) u116 116),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z632 15),Z4392,(R (R Z7778 u40 40) u104 104),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5048 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5801 u106 106) u126 126),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3417,Z7004,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3684,(R Z7332 u92 92),(R u18 (R u1 Z43 1) 18)⟩,⟨Z1064,(R Z4654 u106 106),Z1064,Z1064⟩,⟨Z1922,Z5434,Z1922,Z1922⟩,⟨(R u113 Z2738 113),(R (R Z6422 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u22 Z264 22),Z3866,(R (R (R Z7571 u40 40) u92 92) u104 104),(R u22 Z264 22)⟩,⟨(R u18 Z1290 18),Z4840,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2138,Z5556,Z2138,Z2138⟩,⟨(R u113 Z2955 113),(R (R Z6741 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z471,(R Z4140 u78 78),Z7688,Z471⟩,⟨Z1501,(R Z4973 u76 76),Z1501,Z1501⟩,⟨Z2319,(R Z5718 u106 106),Z2319,Z2319⟩,⟨(R u63 Z3241 63),Z6895,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z694,Z4448,(R (R (R Z7820 u40 40) u104 104) u116 116),Z694⟩,⟨(R Z1759 u106 106),(R Z5104 u78 78),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2503,(R Z5844 u106 106),Z2503,Z2503⟩,⟨Z3464,Z7033,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,(R (R Z7370 u40 40) u104 104),(R u65 Z115 65)⟩,⟨(R u22 (R u18 Z1095 18) 22),Z4700,(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨(R Z1950 u40 40),Z5464,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2774,(R (R Z6541 u40 40) u104 104),Z2774,Z2774⟩⟩,⟨⟨(R u15 Z315 15),(R Z3978 u78 78),Z7603,(R u15 Z315 15)⟩,⟨Z1333,Z4864,Z1333,Z1333⟩,⟨Z2154,(R Z5583 u126 126),Z2154,Z2154⟩,⟨(R u63 Z3030 63),Z6813,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R Z4172 u78 78),(R Z7724 u116 116),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u22 Z1517 22),(R Z5003 u76 76),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2349,Z5743,Z2349,Z2349⟩,⟨(R u63 Z3266 63),Z6942,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4498,Z7839,(R u79 Z744 79)⟩,⟨Z1799,(R (R Z5131 u78 78) u106 106),Z1799,Z1799⟩,⟨(R u113 Z2532 113),Z5994,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3538,(R Z7104 u116 116),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3759,(R (R (R Z7427 u40 40) u92 92) u104 104),(R Z162 u20 20)⟩,⟨(R u88 Z1165 88),(R Z4746 u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z1976 u104 104),Z5503,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 Z2834 127),(R (R Z6630 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4020,(R Z7638 u92 92),(R Z375 u40 40)⟩,⟨Z1387,Z4894,Z1387,Z1387⟩,⟨Z2229,Z5619,Z2229,Z2229⟩,⟨(R u124 (R Z3120 u92 92) 124),Z6842,(R u124 (R Z3120 u92 92) 124),(R u124 (R Z3120 u92 92) 124)⟩⟩,⟨⟨Z579,(R Z4342 u106 106),(R (R Z7753 u40 40) u104 104),Z579⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5022 u76 76) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2366,(R Z5770 u106 106),Z2366,Z2366⟩,⟨Z3324,Z6982,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z764 15),Z4540,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1828,(R Z5154 u78 78),Z1828,Z1828⟩,⟨(R u49 Z2549 49),Z6070,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3595,(R Z7134 u116 116),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3617,Z7141,(R u1 Z8 1)⟩,⟨(R u79 Z792 79),Z4554,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1840 u40 40),(R Z5160 u78 78),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u113 Z2575 113),Z6094,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3764,(R (R Z7437 u40 40) u104 104),(R u84 Z173 84)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z4754 u78 78),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2016,Z5511,Z2016,Z2016⟩,⟨(R u127 Z2847 127),(R (R Z6639 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4032,(R (R (R Z7645 u40 40) u92 92) u104 104),(R u88 Z382 88)⟩,⟨Z1393,(R (R Z4906 u76 76) u78 78),Z1393,Z1393⟩,⟨Z2241,(R Z5635 u106 106),Z2241,Z2241⟩,⟨(R u63 Z3125 63),(R (R Z6849 u40 40) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z586,Z4352,Z7759,Z586⟩,⟨(R Z1628 u24 24),(R (R Z5028 u76 76) u126 126),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2372,(R Z5778 u126 126),Z2372,Z2372⟩,⟨Z3352,Z6991,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3654,Z7166,(R u65 Z31 65)⟩,⟨(R u84 Z951 84),(R Z4624 u106 106),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1894,(R (R Z5186 u78 78) u126 126),Z1894,Z1894⟩,⟨(R (R Z2671 u20 20) u60 60),Z6318,(R (R Z2671 u20 20) u60 60),(R (R Z2671 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z238 65),Z3829,(R (R Z7469 u40 40) u104 104),(R u65 Z238 65)⟩,⟨Z1267,Z4815,Z1267,Z1267⟩,⟨Z2104,Z5542,Z2104,Z2104⟩,⟨(R u49 Z2914 49),Z6721,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4100 u76 76),(R (R (R Z7672 u40 40) u92 92) u104 104),(R u65 Z446 65)⟩,⟨Z1481,(R Z4957 u76 76),Z1481,Z1481⟩,⟨(R Z2268 u60 60),(R Z5690 u106 106),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3199,Z6872,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z659 79),Z4410,Z7785,(R u79 Z659 79)⟩,⟨Z1712,(R Z5088 u78 78),Z1712,Z1712⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5815 u126 126),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3436,(R (R Z7016 u40 40) u104 104),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3701,Z7347,(R u65 Z65 65)⟩,⟨(R Z1072 u86 86),(R Z4663 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1931,Z5445,Z1931,Z1931⟩,⟨Z2750,(R (R (R Z6466 u40 40) u92 92) u104 104),Z2750,Z2750⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3876,Z7578,(R (R Z294 u78 78) u86 86)⟩,⟨Z1298,Z4850,Z1298,Z1298⟩,⟨Z2143,(R Z5565 u126 126),Z2143,Z2143⟩,⟨Z2984,Z6764,Z2984,Z2984⟩⟩,⟨⟨Z478,(R Z4150 u78 78),Z7695,Z478⟩,⟨Z1506,(R Z4981 u76 76),Z1506,Z1506⟩,⟨Z2330,(R Z5724 u126 126),Z2330,Z2330⟩,⟨(R u127 Z3250 127),Z6921,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4460,(R (R Z7825 u40 40) u104 104),(R u15 Z727 15)⟩,⟨Z1765,(R Z5110 u78 78),Z1765,Z1765⟩,⟨(R u49 Z2514 49),Z5857,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3491,Z7062,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3733,(R (R Z7381 u40 40) u104 104),(R u65 Z127 65)⟩,⟨Z1142,(R Z4720 u126 126),Z1142,Z1142⟩,⟨Z1959,(R Z5474 u106 106),Z1959,Z1959⟩,⟨(R Z2802 u86 86),Z6566,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u79 Z331 79),Z3996,(R (R (R Z7615 u40 40) u104 104) u116 116),(R u79 Z331 79)⟩,⟨(R (R Z1340 u82 82) u92 92),Z4871,(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2160,(R Z5601 u106 106),Z2160,Z2160⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z6825 u92 92),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4186 u78 78) u126 126),(R Z7730 u116 116),(R u15 Z531 15)⟩,⟨(R (R Z1547 u78 78) u86 86),(R Z5009 u76 76),(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨Z2354,(R Z5754 u106 106),Z2354,Z2354⟩,⟨(R u63 Z3274 63),(R (R Z6964 u40 40) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4514,(R Z7846 u116 116),(R u79 Z750 79)⟩,⟨Z1812,(R Z5140 u78 78),Z1812,Z1812⟩,⟨(R u113 Z2537 113),Z6010,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3553,(R Z7112 u92 92),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R (R Z7152 u40 40) u104 104),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4564 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1859,(R (R Z5165 u78 78) u106 106),Z1859,Z1859⟩,⟨(R u49 Z2597 49),Z6134,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u84 Z186 84),Z3771,Z7442,(R u84 Z186 84)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z4761 u78 78) u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2025 u104 104),Z5518,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2855,(R (R Z6646 u40 40) u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u88 Z393 88),Z4040,(R (R Z7649 u92 92) u116 116),(R u88 Z393 88)⟩,⟨Z1406,(R (R Z4912 u76 76) u78 78),Z1406,Z1406⟩,⟨Z2246,Z5653,Z2246,Z2246⟩,⟨(R u127 Z3162 127),Z6854,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z590,Z4360,Z7764,Z590⟩,⟨(R u88 Z1646 88),(R (R Z5038 u76 76) u106 106),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R (R Z2396 u78 78) u106 106),(R Z5785 u126 126),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨Z3392,Z6996,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3668,Z7172,(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4634,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1900,Z5420,Z1900,Z1900⟩,⟨(R u49 Z2706 49),(R Z6338 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z249,Z3842,(R (R Z7473 u40 40) u104 104),Z249⟩,⟨Z1280,Z4822,Z1280,Z1280⟩,⟨Z2122,Z5547,Z2122,Z2122⟩,⟨(R u49 Z2932 49),Z6726,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4118 u76 76) u126 126),(R Z7677 u92 92),(R u65 Z452 65)⟩,⟨Z1491,(R Z4962 u76 76),Z1491,Z1491⟩,⟨(R u124 Z2285 124),Z5709,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3203,Z6886,Z3203,Z3203⟩⟩,⟨⟨Z680,Z4422,(R (R Z7798 u40 40) u104 104),Z680⟩,⟨Z1733,(R Z5093 u78 78),Z1733,Z1733⟩,⟨Z2477,(R Z5820 u106 106),Z2477,Z2477⟩,⟨Z3454,(R (R Z7020 u40 40) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3707,(R (R Z7355 u40 40) u104 104),(R Z87 u82 82)⟩,⟨(R u22 (R u18 Z1082 18) 22),Z4676,(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨Z1941,Z5451,Z1941,Z1941⟩,⟨Z2761,(R Z6490 u92 92),Z2761,Z2761⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3880,Z7586,(R (R Z298 u78 78) u86 86)⟩,⟨Z1304,Z4856,Z1304,Z1304⟩,⟨Z2147,(R Z5569 u106 106),Z2147,Z2147⟩,⟨(R Z2989 u60 60),Z6782,(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨Z484,(R Z4156 u78 78),(R (R Z7714 u40 40) u104 104),Z484⟩,⟨Z1510,(R Z4987 u76 76),Z1510,Z1510⟩,⟨Z2341,(R Z5732 u106 106),Z2341,Z2341⟩,⟨(R u127 Z3256 127),Z6933,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4472,(R (R Z7829 u40 40) u104 104),(R u15 Z732 15)⟩,⟨Z1787,(R Z5116 u78 78),Z1787,Z1787⟩,⟨(R u113 Z2525 113),(R Z5867 u126 126),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3498,Z7080,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z139,Z3741,Z7390,Z139⟩,⟨(R Z1154 u24 24),(R Z4736 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1969,(R Z5488 u106 106),Z1969,Z1969⟩,⟨Z2806,(R Z6590 u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z343 79),Z4006,Z7622,(R u79 Z343 79)⟩,⟨Z1355,Z4878,Z1355,Z1355⟩,⟨Z2212,Z5608,Z2212,Z2212⟩,⟨(R u127 Z3061 127),Z6830,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4320,(R (R Z7741 u40 40) u104 104),(R u79 Z556 79)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u126 126),(R (R Z5014 u76 76) u106 106),(R (R (R Z1551 u78 78) u86 86) u126 126),(R (R (R Z1551 u78 78) u86 86) u126 126)⟩,⟨Z2359,(R Z5760 u126 126),Z2359,Z2359⟩,⟨(R u127 Z3298 127),Z6970,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4524,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1817,(R Z5145 u78 78),Z1817,Z1817⟩,⟨(R u49 Z2542 49),Z6030,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3575,(R Z7117 u92 92),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R (R Z7156 u40 40) u104 104),(R u65 Z23 65)⟩,⟨Z917,Z4578,Z917,Z917⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5172 u78 78) u106 106),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u113 Z2632 113),(R Z6158 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3794,(R Z7450 u116 116),(R u1 Z213 1)⟩,⟨Z1235,Z4799,Z1235,Z1235⟩,⟨Z2083,Z5533,Z2083,Z2083⟩,⟨(R (R Z2882 u24 24) u40 40),Z6666,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4052 u76 76) u78 78),(R Z7655 u92 92),(R u1 Z414 1)⟩,⟨Z1447,(R (R Z4916 u76 76) u78 78),Z1447,Z1447⟩,⟨Z2253,(R Z5665 u106 106),Z2253,Z2253⟩,⟨(R u127 Z3166 127),(R (R Z6863 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4374,(R (R Z7769 u40 40) u104 104),(R u15 Z620 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5044 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),(R Z5797 u106 106),(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨Z3397,Z7000,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3680,Z7305,(R u1 Z40 1)⟩,⟨Z1037,(R Z4646 u126 126),Z1037,Z1037⟩,⟨Z1913,Z5427,Z1913,Z1913⟩,⟨(R u113 Z2731 113),Z6406,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3849,(R Z7486 u116 116),(R u22 Z261 22)⟩,⟨Z1286,Z4829,Z1286,Z1286⟩,⟨(R Z2134 u106 106),Z5553,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2947 113),(R Z6736 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z463,(R Z4134 u78 78),(R Z7684 u92 92),Z463⟩,⟨Z1497,(R Z4969 u76 76),Z1497,Z1497⟩,⟨Z2304,Z5713,Z2304,Z2304⟩,⟨(R u63 Z3235 63),Z6892,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z691,Z4432,(R (R Z7802 u40 40) u104 104),Z691⟩,⟨Z1737,(R (R Z5101 u78 78) u126 126),Z1737,Z1737⟩,⟨Z2493,(R Z5840 u106 106),Z2493,Z2493⟩,⟨Z3460,Z7026,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3718,Z7361,(R u1 Z92 1)⟩,⟨(R u22 Z1086 22),Z4694,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z1947 u40 40),(R Z5457 u106 106),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u22 Z2768 22),(R Z6522 u116 116),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u15 Z305 15),(R Z3903 u78 78),Z7593,(R u15 Z305 15)⟩,⟨Z1320,(R Z4861 u106 106),Z1320,Z1320⟩,⟨Z2151,Z5578,Z2151,Z2151⟩,⟨(R u124 Z3006 124),Z6791,(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R (R Z4164 u78 78) u106 106),Z7719,(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u22 Z1514 22),(R Z4998 u76 76),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2345,(R (R Z5737 u106 106) u126 126),Z2345,Z2345⟩,⟨(R u127 Z3261 127),Z6937,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4486 u106 106),Z7833,(R u15 Z741 15)⟩,⟨Z1796,(R Z5127 u78 78),Z1796,Z1796⟩,⟨(R u113 Z2529 113),Z5970,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3528,Z7101,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z152,Z3747,Z7414,Z152⟩,⟨(R u88 Z1159 88),(R Z4742 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z1973 u104 104),(R (R Z5493 u106 106) u126 126),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u63 Z2815 63),(R Z6618 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z353,Z4014,(R Z7633 u92 92),Z353⟩,⟨Z1366,(R Z4886 u106 106),Z1366,Z1366⟩,⟨Z2219,Z5614,Z2219,Z2219⟩,⟨(R u124 Z3109 124),Z6837,(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨Z573,Z4328,(R (R Z7750 u40 40) u104 104),Z573⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5018 u76 76),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2363,(R Z5767 u126 126),Z2363,Z2363⟩,⟨Z3319,(R Z6977 u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z761 15),Z4534,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1822,(R (R Z5150 u78 78) u106 106),Z1822,Z1822⟩,⟨(R u49 Z2546 49),Z6058,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3589,Z7131,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3645,(R Z7160 u116 116),(R u65 Z27 65)⟩,⟨(R (R Z941 u17 17) u20 20),Z4608,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z1885,(R (R (R Z5177 u78 78) u106 106) u126 126),Z1885,Z1885⟩,⟨(R u113 Z2636 113),Z6298,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3813,(R Z7458 u116 116),(R u65 Z227 65)⟩,⟨(R Z1260 u17 17),(R Z4806 u106 106),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2090,Z5537,Z2090,Z2090⟩,⟨(R u88 Z2889 88),Z6715,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4084 u76 76),(R (R (R Z7668 u40 40) u92 92) u104 104),(R u65 Z434 65)⟩,⟨Z1471,(R Z4952 u76 76),Z1471,Z1471⟩,⟨(R Z2263 u60 60),(R Z5673 u106 106),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3194,(R (R Z6867 u40 40) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z634 15),Z4400,(R (R (R Z7779 u40 40) u104 104) u116 116),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5050 u76 76) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5803,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3418,(R Z7006 u116 116),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3686,(R (R (R Z7336 u40 40) u92 92) u104 104),(R u1 Z44 1)⟩,⟨Z1065,(R Z4656 u106 106),Z1065,Z1065⟩,⟨Z1923,(R Z5436 u106 106),Z1923,Z1923⟩,⟨(R u113 Z2739 113),(R (R Z6423 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3868,(R Z7573 u92 92),(R u22 Z267 22)⟩,⟨Z1292,(R Z4842 u106 106),Z1292,Z1292⟩,⟨Z2139,(R Z5558 u126 126),Z2139,Z2139⟩,⟨(R u113 Z2956 113),Z6742,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z472,(R Z4142 u78 78),(R (R Z7690 u40 40) u104 104),Z472⟩,⟨(R u22 Z1502 22),(R Z4974 u76 76),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2326,Z5719,Z2326,Z2326⟩,⟨(R u63 Z3244 63),Z6896,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z695,Z4450,(R (R Z7821 u40 40) u104 104),Z695⟩,⟨(R Z1760 u106 106),(R Z5105 u78 78),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2504 u104 104),(R (R Z5846 u106 106) u126 126),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3465,(R Z7034 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3725,(R (R Z7377 u40 40) u104 104),(R u65 Z116 65)⟩,⟨(R u22 Z1096 22),(R Z4706 u126 126),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1955,(R Z5466 u106 106),Z1955,Z1955⟩,⟨Z2782,(R (R Z6542 u40 40) u104 104),Z2782,Z2782⟩⟩,⟨⟨(R u15 Z317 15),(R Z3980 u78 78),(R (R Z7605 u40 40) u104 104),(R u15 Z317 15)⟩,⟨(R (R Z1335 u82 82) u92 92),Z4865,(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2155,(R Z5585 u126 126),Z2155,Z2155⟩,⟨(R u63 Z3035 63),(R Z6819 u92 92),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z512,(R Z4174 u78 78),Z7725,Z512⟩,⟨(R u22 Z1518 22),(R Z5004 u76 76),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2350,(R Z5746 u126 126),Z2350,Z2350⟩,⟨(R u63 Z3267 63),(R Z6943 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4500,(R Z7840 u116 116),(R u79 Z745 79)⟩,⟨Z1800,(R Z5135 u78 78),Z1800,Z1800⟩,⟨(R u113 Z2533 113),Z5998,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3539,Z7105,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3760,(R Z7432 u92 92),(R Z164 u20 20)⟩,⟨Z1167,(R Z4747 u76 76),Z1167,Z1167⟩,⟨Z1977,(R Z5505 u126 126),Z1977,Z1977⟩,⟨(R u127 Z2837 127),(R (R Z6631 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4022 u106 106),(R Z7639 u92 92),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1388 u92 92),(R Z4897 u126 126),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2230,Z5621,Z2230,Z2230⟩,⟨(R u124 (R (R Z3121 u92 92) u116 116) 124),Z6844,(R u124 (R (R Z3121 u92 92) u116 116) 124),(R u124 (R (R Z3121 u92 92) u116 116) 124)⟩⟩,⟨⟨Z580,(R Z4343 u106 106),Z7754,Z580⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5023 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2367,(R Z5771 u106 106),Z2367,Z2367⟩,⟨Z3325,(R (R Z6985 u40 40) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z765 15),Z4542,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1832,(R (R Z5156 u78 78) u126 126),Z1832,Z1832⟩,⟨(R u49 (R u18 Z2550 18) 49),(R (R Z6074 u40 40) u104 104),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3613,Z7135,Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3618,(R (R Z7145 u40 40) u104 104),(R u1 Z9 1)⟩,⟨(R u79 Z793 79),Z4556,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1846,(R Z5161 u78 78),Z1846,Z1846⟩,⟨(R (R Z2593 u82 82) u116 116),Z6098,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩⟩,⟨⟨(R u84 Z177 84),Z3765,Z7439,(R u84 Z177 84)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4757 u78 78),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2019,Z5512,Z2019,Z2019⟩,⟨(R u127 Z2849 127),(R (R Z6640 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4034,(R Z7646 u92 92),(R u88 Z385 88)⟩,⟨Z1395,(R (R Z4907 u76 76) u78 78),Z1395,Z1395⟩,⟨Z2242,(R (R Z5637 u106 106) u126 126),Z2242,Z2242⟩,⟨(R u63 Z3127 63),Z6850,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z587,Z4354,Z7761,Z587⟩,⟨Z1629,(R (R Z5035 u76 76) u126 126),Z1629,Z1629⟩,⟨Z2373,Z5779,Z2373,Z2373⟩,⟨Z3357,Z6992,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3661,(R Z7167 u116 116),(R u65 Z32 65)⟩,⟨(R u84 Z952 84),Z4628,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1896,(R Z5187 u78 78),Z1896,Z1896⟩,⟨(R (R Z2672 u20 20) u60 60),(R (R Z6322 u40 40) u104 104),(R (R Z2672 u20 20) u60 60),(R (R Z2672 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z239 65),Z3830,(R (R Z7470 u40 40) u104 104),(R u65 Z239 65)⟩,⟨Z1268,Z4816,Z1268,Z1268⟩,⟨Z2105,Z5543,Z2105,Z2105⟩,⟨(R u49 Z2917 49),Z6722,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4107 u76 76),(R Z7673 u92 92),(R u65 Z447 65)⟩,⟨Z1482,(R Z4958 u76 76),Z1482,Z1482⟩,⟨Z2273,(R (R Z5692 u106 106) u126 126),Z2273,Z2273⟩,⟨Z3200,Z6873,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z660 79),Z4412,Z7792,(R u79 Z660 79)⟩,⟨Z1723,(R Z5090 u78 78),Z1723,Z1723⟩,⟨Z2454,(R Z5817 u106 106),Z2454,Z2454⟩,⟨Z3437,(R (R Z7017 u40 40) u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3703,Z7348,(R u65 Z66 65)⟩,⟨(R Z1074 u86 86),(R Z4664 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1932,(R Z5447 u106 106),Z1932,Z1932⟩,⟨Z2753,(R (R (R Z6467 u40 40) u92 92) u104 104),Z2753,Z2753⟩⟩,⟨⟨(R Z295 u78 78),Z3877,(R (R Z7581 u40 40) u104 104),(R Z295 u78 78)⟩,⟨(R u18 Z1299 18),(R Z4852 u106 106),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2144,(R Z5566 u106 106),Z2144,Z2144⟩,⟨(R Z2986 u60 60),Z6773,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨Z480,(R Z4152 u78 78),(R (R Z7698 u40 40) u104 104),Z480⟩,⟨Z1507,(R Z4982 u76 76),Z1507,Z1507⟩,⟨Z2331,(R Z5725 u106 106),Z2331,Z2331⟩,⟨(R u127 Z3252 127),(R (R Z6925 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4466 u126 126),(R (R Z7826 u40 40) u104 104),(R u15 Z728 15)⟩,⟨Z1770,(R Z5111 u78 78),Z1770,Z1770⟩,⟨(R u49 Z2515 49),(R Z5859 u126 126),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3493,Z7067,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3735,Z7383,(R u65 Z128 65)⟩,⟨(R Z1150 u24 24),(R Z4726 u126 126),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1960,Z5478,Z1960,Z1960⟩,⟨(R (R Z2803 u86 86) u126 126),(R (R Z6574 u40 40) u104 104),(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩⟩,⟨⟨(R u79 Z335 79),Z4000,(R (R Z7616 u40 40) u104 104),(R u79 Z335 79)⟩,⟨Z1341,Z4873,Z1341,Z1341⟩,⟨Z2189,Z5604,Z2189,Z2189⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z6827 u92 92),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4188 u78 78) u126 126),(R (R Z7734 u40 40) u104 104),(R u79 Z550 79)⟩,⟨(R (R Z1548 u86 86) u126 126),(R (R Z5011 u76 76) u126 126),(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨Z2355,Z5755,Z2355,Z2355⟩,⟨(R u127 (R u124 Z3295 124) 127),Z6966,(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4516,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1813,(R (R Z5141 u78 78) u106 106),Z1813,Z1813⟩,⟨(R u113 Z2538 113),(R Z6018 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3555,(R Z7113 u92 92),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,(R (R Z7153 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4568,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5166 u78 78),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u49 Z2598 49),(R (R Z6141 u40 40) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z189 u76 76),Z3773,Z7444,(R Z189 u76 76)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z4764 u78 78),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2027 u104 104),(R Z5525 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2859,(R (R Z6647 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u88 Z396 88),(R Z4046 u126 126),(R Z7651 u92 92),(R u88 Z396 88)⟩,⟨(R (R Z1416 u20 20) u60 60),(R (R Z4913 u76 76) u78 78),(R (R Z1416 u20 20) u60 60),(R (R Z1416 u20 20) u60 60)⟩,⟨Z2247,Z5654,Z2247,Z2247⟩,⟨(R u127 Z3163 127),(R (R Z6856 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z591,(R Z4366 u126 126),Z7765,Z591⟩,⟨(R u88 Z1647 88),(R (R Z5039 u76 76) u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),(R Z5787 u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨Z3393,Z6997,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3670,Z7296,(R u1 Z37 1)⟩,⟨(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),Z4636,(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116)⟩,⟨Z1901,Z5421,Z1901,Z1901⟩,⟨(R u49 Z2707 49),Z6342,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u22 Z250 22),Z3843,Z7479,(R u22 Z250 22)⟩,⟨Z1282,Z4823,Z1282,Z1282⟩,⟨(R Z2130 u106 106),Z5548,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2940 113),(R Z6728 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z455,(R (R Z4120 u76 76) u126 126),(R (R Z7679 u92 92) u116 116),Z455⟩,⟨Z1494,(R Z4963 u76 76),Z1494,Z1494⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z5710 u106 106),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3232 63),Z6888,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z688,Z4424,(R (R Z7799 u40 40) u104 104),Z688⟩,⟨Z1734,(R (R Z5095 u78 78) u106 106),Z1734,Z1734⟩,⟨(R Z2478 u40 40),Z5829,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3455,(R (R Z7021 u40 40) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z88,Z3708,Z7356,Z88⟩,⟨(R u22 (R u18 Z1083 18) 22),Z4680,(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨Z1942,(R Z5453 u126 126),Z1942,Z1942⟩,⟨(R u22 Z2763 22),Z6494,(R u22 Z2763 22),(R u22 Z2763 22)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3881,Z7587,(R (R Z299 u78 78) u86 86)⟩,⟨(R u18 Z1305 18),(R Z4858 u126 126),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2148,(R (R Z5571 u106 106) u126 126),Z2148,Z2148⟩,⟨Z2990,Z6783,Z2990,Z2990⟩⟩,⟨⟨Z485,(R Z4158 u78 78),(R (R (R Z7715 u40 40) u104 104) u116 116),Z485⟩,⟨(R u22 Z1511 22),(R Z4988 u76 76),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2342,(R Z5733 u106 106),Z2342,Z2342⟩,⟨(R u127 Z3257 127),(R Z6934 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4476,(R (R (R Z7830 u40 40) u104 104) u116 116),(R u15 Z735 15)⟩,⟨Z1788,(R Z5118 u78 78),Z1788,Z1788⟩,⟨(R u113 Z2526 113),(R Z5870 u126 126),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3500,Z7097,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z141,Z3742,(R Z7411 u92 92),Z141⟩,⟨Z1155,(R Z4737 u76 76),Z1155,Z1155⟩,⟨Z1970,(R Z5489 u106 106),Z1970,Z1970⟩,⟨(R u63 Z2808 63),Z6594,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4008,(R Z7624 u116 116),(R u79 Z344 79)⟩,⟨Z1356,(R Z4882 u126 126),Z1356,Z1356⟩,⟨Z2214,Z5609,Z2214,Z2214⟩,⟨(R u127 Z3062 127),(R (R Z6832 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4322,Z7743,(R u79 Z557 79)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u126 126),(R Z5015 u76 76),(R (R (R Z1552 u78 78) u86 86) u126 126),(R (R (R Z1552 u78 78) u86 86) u126 126)⟩,⟨Z2360,Z5763,Z2360,Z2360⟩,⟨(R u127 Z3300 127),(R Z6971 u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z758,(R Z4526 u106 106),Z758,Z758⟩,⟨Z1818,(R (R Z5147 u78 78) u126 126),Z1818,Z1818⟩,⟨(R u49 Z2543 49),Z6042,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3581,(R (R Z7121 u40 40) u104 104),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R (R Z7157 u40 40) u104 104),(R u65 Z24 65)⟩,⟨Z934,Z4580,Z934,Z934⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z5173 u78 78) u106 106),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u113 Z2633 113),Z6162,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3797,Z7451,(R u65 Z221 65)⟩,⟨Z1236,Z4801,Z1236,Z1236⟩,⟨Z2084,Z5534,Z2084,Z2084⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6702 u116 116),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4062 u76 76),(R (R Z7657 u92 92) u116 116),(R u1 Z415 1)⟩,⟨Z1452,(R (R Z4917 u76 76) u78 78),Z1452,Z1452⟩,⟨Z2255,Z5668,Z2255,Z2255⟩,⟨(R Z3175 u126 126),(R (R Z6864 u40 40) u104 104),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u15 Z621 15),Z4383,(R (R Z7776 u40 40) u104 104),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5046 u76 76) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5798 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3399,(R (R Z7002 u40 40) u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3682,Z7321,(R u18 (R u1 Z41 1) 18)⟩,⟨(R Z1049 u17 17),(R Z4648 u126 126),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z1918,Z5428,Z1918,Z1918⟩,⟨(R u113 Z2732 113),Z6410,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z262,Z3854,(R Z7487 u116 116),Z262⟩,⟨Z1287,(R Z4831 u106 106),Z1287,Z1287⟩,⟨Z2135,Z5554,Z2135,Z2135⟩,⟨(R u113 Z2952 113),Z6738,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z465,(R Z4136 u78 78),(R (R Z7685 u92 92) u116 116),Z465⟩,⟨Z1499,(R Z4970 u76 76),Z1499,Z1499⟩,⟨Z2315,Z5714,Z2315,Z2315⟩,⟨(R u63 Z3237 63),Z6893,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z692,Z4440,(R (R Z7818 u40 40) u104 104),Z692⟩,⟨Z1750,(R Z5102 u78 78),Z1750,Z1750⟩,⟨(R Z2501 u104 104),(R (R Z5842 u106 106) u126 126),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3462,(R Z7028 u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3719,(R (R Z7363 u40 40) u104 104),(R u1 Z102 1)⟩,⟨(R u22 (R u18 Z1093 18) 22),Z4696,(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨(R Z1948 u40 40),Z5460,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u22 Z2769 22),Z6526,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u15 Z308 15),Z3963,(R (R Z7598 u40 40) u104 104),(R u15 Z308 15)⟩,⟨Z1321,Z4862,Z1321,Z1321⟩,⟨Z2152,(R Z5580 u126 126),Z2152,Z2152⟩,⟨(R (R Z3016 u106 106) u126 126),Z6810,(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4168 u78 78),Z7721,(R (R Z509 u76 76) u106 106)⟩,⟨(R u22 Z1515 22),(R Z4999 u76 76),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨Z2347,Z5739,Z2347,Z2347⟩,⟨(R u127 Z3263 127),(R (R Z6939 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4492,Z7836,(R u79 Z742 79)⟩,⟨Z1797,(R Z5128 u78 78),Z1797,Z1797⟩,⟨(R u113 Z2530 113),Z5978,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3531,Z7102,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z156,Z3756,Z7422,Z156⟩,⟨(R u88 Z1161 88),(R Z4743 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z1974 u104 104),Z5496,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 Z2821 63),Z6622,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z354,Z4016,(R (R (R Z7636 u40 40) u92 92) u104 104),Z354⟩,⟨Z1381,(R (R Z4888 u106 106) u126 126),Z1381,Z1381⟩,⟨Z2223,(R Z5616 u126 126),Z2223,Z2223⟩,⟨(R u124 (R Z3118 u116 116) 124),Z6839,(R u124 (R Z3118 u116 116) 124),(R u124 (R Z3118 u116 116) 124)⟩⟩,⟨⟨Z574,Z4332,(R (R (R Z7751 u40 40) u104 104) u116 116),Z574⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5020 u76 76) u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2364,(R Z5768 u106 106),Z2364,Z2364⟩,⟨Z3320,(R Z6980 u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z762 15),Z4536,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1826,(R Z5152 u78 78),Z1826,Z1826⟩,⟨(R u49 Z2547 49),Z6062,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3591,Z7132,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3647,Z7162,(R u65 Z28 65)⟩,⟨(R u84 Z948 84),Z4610,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1886,(R Z5179 u78 78),Z1886,Z1886⟩,⟨(R Z2645 u116 116),Z6306,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u65 Z232 65),Z3823,Z7459,(R u65 Z232 65)⟩,⟨Z1262,Z4809,Z1262,Z1262⟩,⟨Z2093,Z5538,Z2093,Z2093⟩,⟨(R u88 Z2900 88),Z6716,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4092 u76 76),(R (R (R Z7669 u40 40) u92 92) u104 104),(R u65 Z437 65)⟩,⟨Z1478,(R Z4954 u76 76),Z1478,Z1478⟩,⟨Z2264,Z5677,Z2264,Z2264⟩,⟨Z3195,(R (R Z6868 u40 40) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z656 79),Z4402,(R (R Z7780 u40 40) u104 104),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5051 u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5807,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3432,Z7007,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3688,(R Z7341 u92 92),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1069,(R Z4658 u106 106),Z1069,Z1069⟩,⟨Z1924,(R Z5442 u126 126),Z1924,Z1924⟩,⟨(R u113 Z2743 113),Z6426,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z269,Z3873,(R Z7574 u92 92),Z269⟩,⟨(R u18 Z1293 18),Z4846,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2140,(R Z5559 u106 106),Z2140,Z2140⟩,⟨(R u113 Z2958 113),Z6744,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z474,(R Z4144 u78 78),Z7692,Z474⟩,⟨Z1503,(R Z4975 u76 76),Z1503,Z1503⟩,⟨Z2327,Z5720,Z2327,Z2327⟩,⟨(R u63 Z3247 63),Z6897,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z696,Z4452,(R (R Z7822 u40 40) u104 104),Z696⟩,⟨Z1761,(R Z5106 u78 78),Z1761,Z1761⟩,⟨(R Z2505 u104 104),(R Z5847 u106 106),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3467,(R Z7035 u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3726,(R (R Z7378 u40 40) u104 104),(R u65 Z117 65)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z4708 u126 126),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z1956,Z5469,Z1956,Z1956⟩,⟨Z2791,(R (R Z6543 u40 40) u104 104),Z2791,Z2791⟩⟩,⟨⟨(R u15 Z318 15),Z3990,(R (R Z7612 u40 40) u104 104),(R u15 Z318 15)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z4867 u126 126),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2156,(R Z5591 u106 106),Z2156,Z2156⟩,⟨(R u63 Z3037 63),(R (R (R Z6822 u40 40) u92 92) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4176 u78 78),(R Z7727 u116 116),(R u15 Z517 15)⟩,⟨Z1519,(R (R Z5005 u76 76) u106 106),Z1519,Z1519⟩,⟨Z2351,(R Z5749 u126 126),Z2351,Z2351⟩,⟨(R u63 Z3268 63),Z6945,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4502,(R Z7841 u116 116),(R u79 Z747 79)⟩,⟨Z1808,(R (R Z5137 u78 78) u126 126),Z1808,Z1808⟩,⟨(R u113 Z2534 113),(R (R Z6002 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3540,Z7106,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3761,(R Z7433 u92 92),(R Z165 u20 20)⟩,⟨Z1168,(R Z4748 u76 76),Z1168,Z1168⟩,⟨(R Z2001 u40 40),(R Z5507 u126 126),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2840 127),(R (R Z6633 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4024 u106 106),(R Z7641 u92 92),(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1389 u92 92),Z4898,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2236,(R Z5624 u126 126),Z2236,Z2236⟩,⟨(R u124 (R (R Z3122 u92 92) u116 116) 124),Z6846,(R u124 (R (R Z3122 u92 92) u116 116) 124),(R u124 (R (R Z3122 u92 92) u116 116) 124)⟩⟩,⟨⟨Z581,(R Z4344 u106 106),Z7755,Z581⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5024 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2368,(R (R Z5773 u106 106) u126 126),Z2368,Z2368⟩,⟨Z3326,Z6987,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z766 15),Z4544,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1833,(R Z5157 u78 78),Z1833,Z1833⟩,⟨(R u49 (R u18 Z2551 18) 49),(R (R Z6075 u40 40) u104 104),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3614,Z7136,Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35570 ok35570)
