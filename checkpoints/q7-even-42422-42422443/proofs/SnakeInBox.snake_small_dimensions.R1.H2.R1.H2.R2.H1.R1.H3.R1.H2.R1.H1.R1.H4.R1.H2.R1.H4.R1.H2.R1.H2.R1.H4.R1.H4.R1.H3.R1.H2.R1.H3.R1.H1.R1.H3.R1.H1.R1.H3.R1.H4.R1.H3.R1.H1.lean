import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s28695 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473791) (lf 90117) (lf 90117)) (node (lf 7046897701) (lf 7895990175650529263644) (lf 7046897701) (lf 7046897701)) (node (lf 131405532684431) (lf 1004411579963850794) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727329415253) (lf 7969822193439333613606) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 11476885643) (lf 1080962877555081268) (lf 11476885643) (lf 11476885643)) (node (lf 33538930286643) (lf 918844286823890990) (lf 33538930286643) (lf 33538930286643)) (node (lf 5973385289) (lf 828739301008506892) (lf 5973385289) (lf 5973385289)) (node (lf 114852675792889672121417788) (lf 8117540267814424346674) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 46731190542357) (lf 6641530507245635469328) (lf 46731190542357) (lf 46731190542357)) (node (lf 67623924949035) (lf 9298239977124063477814) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925349) (lf 7231925398996240449556) (lf 1925349) (lf 1925349)) (node (lf 3522833) (lf 134153572876356) (lf 3522833) (lf 3522833))) (node (node (lf 121506572181645) (lf 112161863352344) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821732469624815622) (lf 1135020364117213262) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1639371844329750628) (lf 882806686598234148) (lf 1639371844329750628) (lf 1639371844329750628)) (lf 3342663))) (node (node (node (lf 1335435) (lf 112161125957648) (lf 1335435) (lf 1335435)) (node (lf 15906201741) (lf 7084387479601361141788) (lf 15906201741) (lf 15906201741)) (node (lf 981902380672499858) (lf 14966784056) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986667575) (lf 8707745999584586399782) (lf 7986667575) (lf 7986667575))) (node (node (lf 13758505101) (lf 1080966176089964602) (lf 13758505101) (lf 13758505101)) (node (lf 33538661720085) (lf 7379535397975390371892) (lf 33538661720085) (lf 33538661720085)) (node (lf 138003542139083) (lf 7231925394598193938444) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056879) (lf 8707755016679445807160) (lf 1056879) (lf 1056879))) (node (node (lf 3691192343) (lf 6715425569931664982032) (lf 3691192343) (lf 3691192343)) (node (lf 68723570860085) (lf 1135009369000935482) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852597349) (lf 945837291111677972) (lf 7852597349) (lf 7852597349)) (node (lf 3490079) (lf 972886378143219782) (lf 3490079) (lf 3490079))) (node (node (lf 1319055) (lf 864791188308672536) (lf 1319055) (lf 1319055)) (node (lf 48933166964805) (lf 14966423564) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676941) (lf 909834881834975268) (lf 15906676941) (lf 15906676941)) (lf 3408215))) (node (node (node (lf 13221601413) (lf 131952334995480) (lf 13221601413) (lf 13221601413)) (node (lf 96218744414351) (lf 900805693018800156) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133264076821) (lf 1004421477313478724) (lf 51133264076821) (lf 51133264076821)) (node (lf 17248755897) (lf 990883184466690086) (lf 17248755897) (lf 17248755897))) (node (node (lf 13892706443) (lf 981890277923381312) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407855638) (lf 9298059832039456702516) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605909) (lf 120955675049996) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023615) (lf 9003074058645175894072) (lf 2023615) (lf 2023615))) (node (node (lf 10330573028832560988180) (lf 7379562399781945344016) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1581121) (lf 9298086860234290741312) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 7969939277134040809492) (lf 7047274567) (lf 7047274567)) (node (lf 3506479) (lf 16375513192) (lf 3506479) (lf 3506479))) (node (node (lf 270361) (lf 963875879145439256) (lf 270361) (lf 270361)) (node (lf 129206509478091) (lf 122606955348004) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943791) (lf 16375513124) (lf 16040943791) (lf 16040943791)) (lf 3539297))) (node (node (node (lf 109960827551876) (lf 1134996726765027356) (lf 109960827551876) (lf 109960827551876)) (node (lf 92487031301390908245950482) (lf 7084360467899201519662) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311441748167) (lf 14967079004) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315707) (lf 7231952437086679138354) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570207763) (lf 1135039058432458864) (lf 5570207763) (lf 5570207763)) (node (lf 31339772813337) (lf 918836590779252790) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827035) (lf 945837291111481364) (lf 1827035) (lf 1827035)) (node (lf 3162371) (lf 115455700910140) (lf 3162371) (lf 3162371))) (node (node (lf 8043618171440365453450) (lf 8855401004873196158992) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1728707) (lf 1080973869248577608) (lf 1728707) (lf 1728707)) (node (lf 7315742795) (lf 11140382756) (lf 7315742795) (lf 7315742795)) (lf 3375425)) (node (node (lf 3557072901) (lf 117653516222488) (lf 3557072901) (lf 3557072901)) (node (lf 130305886871693) (lf 134155384815652) (lf 130305886871693) (lf 130305886871693)) (node (lf 8255348851) (lf 7453250308979743342630) (lf 8255348851) (lf 8255348851)) (lf 3178869)))) (node (node (node (node (lf 155659) (lf 89620667195420) (lf 155659) (lf 155659)) (node (lf 58827831894059) (lf 7379508363183486566428) (lf 58827831894059) (lf 58827831894059)) (node (lf 1071978770998018190) (lf 1004411580500721714) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13724904574675183108148) (lf 909818389160493094) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1155085) (lf 878307492667850806) (lf 1155085) (lf 1155085)) (node (lf 33538661834789) (lf 1135019267961356334) (lf 33538661834789) (lf 33538661834789)) (node (lf 12691760790363645214744) (lf 6272640659568023879692) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 139105067180253) (lf 990893079265771576) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 83418980732527781374738436) (lf 702640712344371216) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 138001260109995) (lf 864793388674187322) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925351) (lf 801722104512135188) (lf 1925351) (lf 1925351)) (node (lf 3326229) (lf 9002956971651933814852) (lf 3326229) (lf 3326229))) (node (node (lf 990879889489084556) (lf 1080959575597105176) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 113812943986823) (lf 1080983764853276756) (lf 113812943986823) (lf 113812943986823)) (node (lf 132507057873101) (lf 972878680487821348) (lf 132507057873101) (lf 132507057873101)) (lf 3195211))) (node (node (node (lf 7158066364012550996100) (lf 107214061027352) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 25841409253391) (lf 7896044218846057807900) (lf 25841409253391) (lf 25841409253391)) (node (lf 51133264076883) (lf 122608700391484) (lf 51133264076883) (lf 51133264076883)) (node (lf 2023607) (lf 8707773021182350671910) (lf 2023607) (lf 2023607))) (node (node (lf 1171471) (lf 112163071459363) (lf 1171471) (lf 1171471)) (node (lf 101716973740181) (lf 9297996781644673400884) (lf 101716973740181) (lf 101716973740181)) (node (lf 120410684874907) (lf 8707691942095406694412) (lf 120410684874907) (lf 120410684874907)) (node (lf 14093889000144529899582) (lf 120958627840056) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 12282159251) (lf 7600869285471334072336) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311901) (lf 7896107289032050409536) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693637) (lf 107762072190996) (lf 7315693637) (lf 7315693637)) (node (lf 3260709) (lf 972888577166475338) (lf 3260709) (lf 3260709))) (node (node (lf 1269903) (lf 963870381587218456) (lf 1269903) (lf 1269903)) (node (lf 1477229061188665412) (lf 122604942589964) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 7584211051) (lf 990899676335603748) (lf 7584211051) (lf 7584211051)) (lf 3391835))) (node (node (node (lf 1171591) (lf 783715955829489692) (lf 1171591) (lf 1171591)) (node (lf 1433745) (lf 927853683893977116) (lf 1433745) (lf 1433745)) (node (lf 64327672045637) (lf 14966898758) (lf 64327672045637) (lf 64327672045637)) (node (lf 135256306548920) (lf 101166478721066) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 7600842263877932630150) (lf 1135012670153392192) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135802102669491) (lf 981896881033134132) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241820701) (lf 9002956940865608237068) (lf 6241820701) (lf 6241820701)) (node (lf 2105473) (lf 972885277557686332) (lf 2105473) (lf 2105473))) (node (node (lf 3959660571) (lf 7896071233846752313360) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705601568) (lf 1135012667535818816) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040911015) (lf 8117540251321749930004) (lf 16040911015) (lf 16040911015)) (node (lf 3277107) (lf 990907373722501202) (lf 3277107) (lf 3277107))) (node (node (lf 10805813393) (lf 112163608395800) (lf 10805813393) (lf 10805813393)) (node (lf 129206375243915) (lf 105015708942372) (lf 129206375243915) (lf 129206375243915)) (node (lf 8855513644349823500462) (lf 990910671452045348) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3342691))) (node (node (node (lf 13422952580) (lf 864786796906020910) (lf 13422952580) (lf 13422952580)) (node (lf 133602945179827) (lf 9297969756748374245422) (lf 133602945179827) (lf 133602945179827)) (node (lf 118211661586583) (lf 16376389748) (lf 118211661586583) (lf 118211661586583)) (node (lf 9298289549712696230074) (lf 11945869362) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12013707411) (lf 819734300642705424) (lf 12013707411) (lf 12013707411)) (node (lf 4362543157) (lf 864791189650931766) (lf 4362543157) (lf 4362543157)) (node (lf 193520221224992) (lf 1098959680723779604) (lf 193520221224992) (lf 193520221224992)) (node (lf 3285391) (lf 120953259130940) (lf 3285391) (lf 3285391))) (node (node (lf 51131384569877) (lf 819740897712504856) (lf 51131384569877) (lf 51131384569877)) (node (lf 11953940559313576148996) (lf 9298239987019668127816) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846266603) (lf 1098969576328445988) (lf 16846266603) (lf 16846266603)) (lf 3506497)) (node (node (lf 3691372583) (lf 981902372551442456) (lf 3691372583) (lf 3691372583)) (node (lf 130306960629901) (lf 122606687060006) (lf 130306960629901) (lf 130306960629901)) (node (lf 7718199347) (lf 9002776811174164250662) (lf 7718199347) (lf 7718199347)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 810727101253836816) (lf 1204357) (lf 1204357)) (node (lf 12550791339) (lf 8043591149838238384156) (lf 12550791339) (lf 12550791339)) (node (lf 63227757764691) (lf 1004421476105519154) (lf 63227757764691) (lf 63227757764691)) (node (lf 139104664576181) (lf 91266444918822) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1206973497100812292) (lf 1080963977066709046) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 64324987412517) (lf 981880382318870574) (lf 64324987412517) (lf 64324987412517)) (node (lf 51133398278219) (lf 7231871351402665394188) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513900345131228) (lf 7305793459875714990136) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 99516339626117) (lf 7379481334988652527632) (lf 99516339626117) (lf 99516339626117)) (node (lf 1126004372998078634) (lf 900822185693216826) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990891) (lf 7231952420594004721684) (lf 1990891) (lf 1990891)) (node (lf 3490073) (lf 990899677141106756) (lf 3490073) (lf 3490073))) (node (node (lf 270359) (lf 864790088797028376) (lf 270359) (lf 270359)) (node (lf 118211393151111) (lf 1004384090159480844) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906726093) (lf 107756703416356) (lf 15906726093) (lf 15906726093)) (lf 3359055))) (node (node (node (lf 4630618117) (lf 107214866432024) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567594852366) (lf 918839887569354780) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132995625029) (lf 122609640030268) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781943) (lf 129753513033766) (lf 16577781943) (lf 16577781943))) (node (node (lf 5301739535) (lf 927847087293972544) (lf 5301739535) (lf 5301739535)) (node (lf 101167217918100) (lf 864790090139303988) (lf 101167217918100) (lf 101167217918100)) (node (lf 8191345281055680184474) (lf 76972793757708) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105567) (lf 7969939296925250109496) (lf 2105567) (lf 2105567))) (node (node (lf 14429905047) (lf 8855247882485865283600) (lf 14429905047) (lf 14429905047)) (node (lf 532543) (lf 927853686309896256) (lf 532543) (lf 532543)) (node (lf 6778560549) (lf 882786897804951572) (lf 6778560549) (lf 6778560549)) (node (lf 3162411) (lf 120960775323736) (lf 3162411) (lf 3162411))) (node (node (lf 8191210140627507527822) (lf 112162668757016) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13490512069) (lf 122605479100436) (lf 13490512069) (lf 13490512069)) (node (lf 7449960495) (lf 13288128548) (lf 7449960495) (lf 7449960495)) (lf 3539291))) (node (node (node (lf 11208351879) (lf 864780749122306076) (lf 11208351879) (lf 11208351879)) (node (lf 1581201) (lf 1135019266753396764) (lf 1581201) (lf 1581201)) (node (lf 102762974726248130400632852) (lf 1062972120894373958) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389615707) (lf 107763548586026) (lf 8389615707) (lf 8389615707))) (node (node (lf 1224996691971784716) (lf 131955086876784) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 7010591510958326464662) (lf 9298086853637220974644) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733389981) (lf 1062926485121990668) (lf 121510733389981) (lf 121510733389981)) (node (lf 1056881) (lf 972888576092618812) (lf 1056881) (lf 1056881))) (node (node (lf 10537361547) (lf 918844284810625040) (lf 10537361547) (lf 10537361547)) (node (lf 1153027620231119008) (lf 9298140903429819285568) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1108016365720617126) (lf 9003001981259928535060) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3522871) (lf 8707854113463434182744) (lf 3522871) (lf 3522871))) (node (node (lf 1335331) (lf 1135017065582231576) (lf 1335331) (lf 1335331)) (node (lf 8634004080183119200394) (lf 122608834625572) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1657386792662171752) (lf 120953259130916) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3342701))) (node (node (node (lf 2885787659) (lf 981880387217866798) (lf 2885787659) (lf 2885787659)) (node (lf 133603213631667) (lf 9297978763947629002798) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798002144061571222) (lf 1099000919389798492) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70926889558109) (lf 107764085456946) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12013756563) (lf 112159849906192) (lf 12013756563) (lf 12013756563)) (node (lf 106115288719541) (lf 8855337975369133785142) (lf 106115288719541) (lf 106115288719541)) (node (lf 843877) (lf 91269397528596) (lf 843877) (lf 843877)) (node (lf 3244301) (lf 111063828348996) (lf 3244301) (lf 3244301))) (node (node (lf 85837127663781805736280084) (lf 85767544340504) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 112713432342661) (lf 119860458373204) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040943787) (lf 828760191729549348) (lf 16040943787) (lf 16040943787)) (lf 3195205)) (node (node (lf 819750800901554310) (lf 1135026961187029016) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1062970472097464460) (lf 12819152934) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16443662515) (lf 97867675353126) (lf 16443662515) (lf 16443662515)) (lf 3391869)))) (node (node (node (node (lf 1204359) (lf 864770297587589136) (lf 1204359) (lf 1204359)) (node (lf 15771984011) (lf 7084369465202851627036) (lf 15771984011) (lf 15771984011)) (node (lf 102158438002440724053245970) (lf 122607895019576) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664461493) (lf 7748515307749944885286) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 112709673787531) (lf 112162669617210) (lf 112709673787531) (lf 112709673787531)) (node (lf 64325524332597) (lf 7084369478396991160372) (lf 64325524332597) (lf 64325524332597)) (node (lf 12765696388194831515674) (lf 8117315066942334484492) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1139548161054703836) (lf 8117450199120411656248) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 98966046916740) (lf 7895990169053459496976) (lf 98966046916740) (lf 98966046916740)) (node (lf 35738222026805) (lf 1080976073238118458) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990819) (lf 828743702276407316) (lf 1990819) (lf 1990819)) (node (lf 3522845) (lf 118760544075846) (lf 3522845) (lf 3522845))) (node (node (lf 188431) (lf 963869282075574296) (lf 188431) (lf 188431)) (node (lf 8486430125394151096454) (lf 1004403881369075724) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16980517101) (lf 120952453562404) (lf 16980517101) (lf 16980517101)) (lf 3277139))) (node (node (node (lf 1155205) (lf 113262784528408) (lf 1155205) (lf 1155205)) (node (lf 16040452267) (lf 8043645193033766928412) (lf 16040452267) (lf 16040452267)) (node (lf 46734814781461) (lf 1004411581708681284) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577667257) (lf 8117540261217354580006) (lf 16577667257) (lf 16577667257))) (node (node (lf 9731956875) (lf 107215269298240) (lf 9731956875) (lf 9731956875)) (node (lf 134152768102548) (lf 9298023803242437673012) (lf 134152768102548) (lf 134152768102548)) (node (lf 1810525) (lf 9002893890470824935436) (lf 1810525) (lf 1810525)) (node (lf 2056415) (lf 8117540271112959230008) (lf 2056415) (lf 2056415))) (node (node (lf 48932092846101) (lf 8855256889685120040976) (lf 48932092846101) (lf 48932092846101)) (node (lf 1581247) (lf 1080976073640771648) (lf 1581247) (lf 1581247)) (node (lf 134156258156740) (lf 118757188632596) (lf 134156258156740) (lf 134156258156740)) (node (lf 3326251) (lf 14764802140) (lf 3326251) (lf 3326251))) (node (node (lf 4362346525) (lf 900825483422728216) (lf 4362346525) (lf 4362346525)) (node (lf 1663051) (lf 1004418175557320724) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 14496235556) (lf 16175194343) (lf 16175194343)) (lf 3440993))) (node (node (node (lf 13356032135) (lf 89620667334684) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 1134992876326518812) (lf 1466419) (lf 1466419)) (node (lf 12618104419557713788998) (lf 1004423676739420234) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16980599019) (lf 118758665027626) (lf 16980599019) (lf 16980599019))) (node (node (lf 1187981) (lf 119857706909780) (lf 1187981) (lf 1187981)) (node (lf 9076653868811560468630) (lf 1135006070466052148) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510666272924) (lf 81367887282196) (lf 121510666272924) (lf 121510666272924)) (node (lf 17249050865) (lf 852028) (lf 17249050865) (lf 17249050865))) (node (node (lf 14698111123) (lf 963849490866536464) (lf 14698111123) (lf 14698111123)) (node (lf 680003) (lf 1080976074177642568) (lf 680003) (lf 680003)) (node (lf 7047258185) (lf 828753594659684388) (lf 7047258185) (lf 7047258185)) (node (lf 3522875) (lf 1098999263142936668) (lf 3522875) (lf 3522875))) (node (node (lf 417827) (lf 119860458373144) (lf 417827) (lf 417827)) (node (lf 130305886871749) (lf 122609640030244) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175194349) (lf 134148204068900) (lf 16175194349) (lf 16175194349)) (lf 3457393))) (node (node (node (lf 10403029131) (lf 837768497676632116) (lf 10403029131) (lf 10403029131)) (node (lf 8929043885775664726162) (lf 864786791604420654) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5973401685) (lf 7231790286609372577804) (lf 5973401685) (lf 5973401685)) (node (lf 68726792364093) (lf 9002893911361545863218) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 15944596496403) (lf 981863889643962384) (lf 15944596496403) (lf 15944596496403)) (node (lf 105565532897460) (lf 981884780365381686) (lf 105565532897460) (lf 105565532897460)) (node (lf 942183) (lf 747678908983590932) (lf 942183) (lf 942183)) (node (lf 3408145) (lf 118760409858116) (lf 3408145) (lf 3408145))) (node (node (lf 121506572230797) (lf 1134992876326060056) (lf 121506572230797) (lf 121506572230797)) (node (lf 1026932878448541828) (lf 1135026966556016730) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1941613) (lf 11945787428) (lf 1941613) (lf 1941613)) (lf 3342661)) (node (node (lf 8486322024707295297670) (lf 7084333436405832597532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1504245711217672206) (lf 1004423674323501094) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 16846315699) (lf 9002812839971183280166) (lf 16846315699) (lf 16846315699)) (lf 3539325))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (node (lf 162734700691494) (lf 6715425576528734748700) (lf 162734700691494) (lf 162734700691494)) (node (lf 1071978770998051014) (lf 860288695843356722) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727329169461) (lf 8117396146029278461990) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 13624369291) (lf 1135006073083625524) (lf 13624369291) (lf 13624369291)) (node (lf 31339638579237) (lf 900815588623450158) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973385241) (lf 76969840771084) (lf 5973385241) (lf 5973385241)) (node (lf 114852675792886373586534460) (lf 972875383026942002) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 46732801155093) (lf 6862891436130552741904) (lf 46732801155093) (lf 46732801155093)) (node (lf 94905178124558541550665754) (lf 7379562422871689527354) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990885) (lf 7305712375291212873748) (lf 1990885) (lf 1990885)) (node (lf 3178773) (lf 7969939303522319876164) (lf 3178773) (lf 3178773))) (node (node (lf 720662262378037388) (lf 927837185984806936) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98531217821735768159698950) (lf 981902372551442516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1639378441600868458) (lf 891813885987192868) (lf 1639378441600868458) (lf 1639378441600868458)) (lf 3424585))) (node (node (node (lf 1597579) (lf 1134996725959720976) (lf 1597579) (lf 1597579)) (node (lf 1941645) (lf 7379535384781250838556) (lf 1941645) (lf 1941645)) (node (lf 1089988771729391762) (lf 1004418177973239864) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2023667) (lf 9002893904764476096550) (lf 2023667) (lf 2023667))) (node (node (lf 10537246853) (lf 1135009371618508858) (lf 10537246853) (lf 10537246853)) (node (lf 64325524299813) (lf 918836590645035060) (lf 64325524299813) (lf 64325524299813)) (node (lf 121510733373595) (lf 97865930522636) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007735) (lf 111063023042616) (lf 1007735) (lf 1007735))) (node (node (lf 5838675991) (lf 6862999522521609830416) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860061) (lf 9298239979323086733370) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258181) (lf 972858889278554132) (lf 7047258181) (lf 7047258181)) (node (lf 3522847) (lf 118760812511306) (lf 3522847) (lf 3522847))) (node (node (lf 1564833) (lf 900819985864507416) (lf 1564833) (lf 1564833)) (node (lf 57729259987013) (lf 1004418175020449804) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980484301) (lf 13153894436) (lf 16980484301) (lf 16980484301)) (lf 3424599))) (node (node (node (lf 13221666949) (lf 131954482479128) (lf 13221666949) (lf 13221666949)) (node (lf 131403384971431) (lf 8043681221830785957916) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610181) (lf 1004423676336767044) (lf 64327403610181) (lf 64327403610181)) (node (lf 140753999134936) (lf 8707854085975643488294) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 11745222791) (lf 981891934036115520) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407757334) (lf 927853685504589876) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398294557) (lf 9396092940) (lf 51133398294557) (lf 51133398294557)) (node (lf 1958111) (lf 909834881834975292) (lf 1958111) (lf 1958111))) (node (node (lf 10330573028833030774806) (lf 918839886764048400) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 11806208975238779568160) (lf 963875879145603136) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047274535) (lf 8117513229723985657876) (lf 7047274535) (lf 7047274535)) (node (lf 3522863) (lf 8117540285406610391122) (lf 3522863) (lf 3522863))) (node (node (lf 4362346513) (lf 981890277923356696) (lf 4362346513) (lf 4362346513)) (node (lf 113813212455051) (lf 105015306240036) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040911055) (lf 972892974139195428) (lf 16040911055) (lf 16040911055)) (lf 3162467))) (node (node (node (lf 109960827551876) (lf 810743601377476654) (lf 109960827551876) (lf 109960827551876)) (node (lf 92487031319405306755432466) (lf 918833291707449390) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804250415315) (lf 1564776) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846250203) (lf 101167015591986) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570453523) (lf 702640708586242064) (lf 5570453523) (lf 5570453523)) (node (lf 4362543159) (lf 837769591886659638) (lf 4362543159) (lf 4362543159)) (node (lf 1827031) (lf 972858889278357524) (lf 1827031) (lf 1827031)) (node (lf 3187075) (lf 990910671452045372) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 9298239956233342550032) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 1135017065582329928) (lf 1613893) (lf 1613893)) (node (lf 7315742763) (lf 972868784883023908) (lf 7315742763) (lf 7315742763)) (lf 3408193)) (node (node (lf 6778429477) (lf 119852807913496) (lf 6778429477) (lf 6778429477)) (node (lf 130306960629957) (lf 1004400584578973734) (lf 130306960629957) (lf 130306960629957)) (node (lf 7852679251) (lf 7748398214159633039398) (lf 7852679251) (lf 7852679251)) (lf 3277173)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105564055560256) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994736881380318601250) (lf 918833290499489820) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8781650092016033906830) (lf 1004413779524010034) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676543674628493180980) (lf 11140562982) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 15944059559947) (lf 112162401181750) (lf 15944059559947) (lf 15944059559947)) (node (lf 33538661834773) (lf 927837186387722286) (lf 33538661834773) (lf 33538661834773)) (node (lf 14564384969) (lf 6567788564747913576460) (lf 14564384969) (lf 14564384969)) (node (lf 141304224719085) (lf 101162049568824) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 83418980840614172431630340) (lf 9297861653864642740240) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 138001260109979) (lf 7896071256936496496698) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990887) (lf 8707664924895688933396) (lf 1990887) (lf 1990887)) (node (lf 3408153) (lf 8117540277710028996676) (lf 3408153) (lf 3408153))) (node (node (lf 990878240020267148) (lf 1135002771930857496) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 127008023060679) (lf 1135026961187029076) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175177963) (lf 990893079265738788) (lf 16175177963) (lf 16175177963)) (lf 3260747))) (node (node (node (lf 1089541) (lf 107214463729688) (lf 1089541) (lf 1089541)) (node (lf 61026049810471) (lf 8855274910680699322396) (lf 61026049810471) (lf 61026049810471)) (node (lf 48933972369477) (lf 122608834625596) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880279) (lf 118758396592166) (lf 16577880279) (lf 16577880279))) (node (node (lf 1140973579) (lf 112163072270400) (lf 1140973579) (lf 1140973579)) (node (lf 134702591025331) (lf 7379562419573154644020) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003407855771) (lf 9395732492) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105595) (lf 12348883000) (lf 2105595) (lf 2105595))) (node (node (lf 14429642899) (lf 810727103401459728) (lf 14429642899) (lf 14429642899)) (node (lf 68723570810909) (lf 8043681241621995257920) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315693605) (lf 7748515297854340235284) (lf 7315693605) (lf 7315693605)) (node (lf 3309861) (lf 118761349382226) (lf 3309861) (lf 3309861))) (node (node (lf 1564827) (lf 1080963973643681816) (lf 1564827) (lf 1564827)) (node (lf 1477237858288345158) (lf 1099000914021089292) (lf 1477237858288345158) (lf 1477237858288345158)) (node (lf 7584211047) (lf 107759119400996) (lf 7584211047) (lf 7584211047)) (lf 3440987))) (node (node (node (lf 1237127) (lf 810737553593761820) (lf 1237127) (lf 1237127)) (node (lf 1974447) (lf 112160655704092) (lf 1974447) (lf 1974447)) (node (lf 51132995510293) (lf 1004418178912763974) (lf 51132995510293) (lf 51132995510293)) (node (lf 140753998905528) (lf 882798990016872490) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 1187857) (lf 1135014321366990912) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 1080976072835465268) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369885) (lf 8117540246923703418892) (lf 8389369885) (lf 8389369885)) (node (lf 8658067569) (lf 990899676335603772) (lf 8658067569) (lf 8658067569))) (node (node (lf 6107144219) (lf 8043645186436697161744) (lf 6107144219) (lf 6107144219)) (node (lf 11806492703664705568800) (lf 8855401031261475225664) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781959) (lf 972858890352525332) (lf 16577781959) (lf 16577781959)) (node (lf 3309875) (lf 9003002015344788996178) (lf 3309875) (lf 3309875))) (node (node (lf 12953329821) (lf 109956800512024) (lf 12953329821) (lf 12953329821)) (node (lf 129206509461643) (lf 122607894986788) (lf 129206509461643) (lf 129206509461643)) (node (lf 1974385) (lf 118754235842596) (lf 1974385) (lf 1974385)) (lf 3211625))) (node (node (node (lf 1138699) (lf 878307492130979886) (lf 1138699) (lf 1138699)) (node (lf 102816485367955) (lf 918834391219093550) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804116164759) (lf 1004421478253002834) (lf 135804116164759) (lf 135804116164759)) (node (lf 2072701) (lf 972875381952970802) (lf 2072701) (lf 2072701))) (node (node (lf 14161191059) (lf 837748699420622864) (lf 14161191059) (lf 14161191059)) (node (lf 35737953542169) (lf 8855301946572114755638) (lf 35737953542169) (lf 35737953542169)) (node (lf 1585337443753328672) (lf 6567788569145960087572) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3318163) (lf 129749620686908) (lf 3318163) (lf 3318163))) (node (node (lf 51131384569869) (lf 837755296490422296) (lf 51131384569869) (lf 51131384569869)) (node (lf 97926681115941660810297348) (lf 113263388557390) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906726091) (lf 93462515236900) (lf 15906726091) (lf 15906726091)) (lf 3522881)) (node (node (lf 100617059360903) (lf 1080981565829988376) (lf 100617059360903) (lf 100617059360903)) (node (lf 1062970472097464516) (lf 1004410480183771174) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16577896691) (lf 801731997163995174) (lf 16577896691) (lf 16577896691)) (lf 3449251)))) (node (node (node (node (lf 1335429) (lf 810737552788455440) (lf 1335429) (lf 1335429)) (node (lf 15772016811) (lf 8855247889082935050268) (lf 15772016811) (lf 15772016811)) (node (lf 47834460741651) (lf 1004423675128807474) (lf 47834460741651) (lf 47834460741651)) (node (lf 16980549861) (lf 1062940778772791334) (lf 16980549861) (lf 16980549861))) (node (node (lf 1206980094371930122) (lf 1135007172595253302) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 64324987412501) (lf 1080959575597416494) (lf 64324987412501) (lf 64324987412501)) (node (lf 12765696388745191374922) (lf 7453232280287582666764) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1153060609606975724) (lf 107764488110136) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 810733704834072708) (lf 918829991159250960) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1126004372998078618) (lf 8855337977568157040698) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925315) (lf 101165002326036) (lf 1925315) (lf 1925315)) (node (lf 3375389) (lf 9003002007648207601732) (lf 3375389) (lf 3375389))) (node (node (lf 270351) (lf 900818886352863256) (lf 270351) (lf 270351)) (node (lf 127008023044231) (lf 122604942032908) (lf 127008023044231) (lf 127008023044231)) (node (lf 132507057823949) (lf 111055640952868) (lf 132507057823949) (lf 132507057823949)) (lf 3457359))) (node (node (node (lf 2483200005) (lf 105564055535640) (lf 2483200005) (lf 2483200005)) (node (lf 11142328850567594819598) (lf 7600923335263932383260) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045651) (lf 122610042732604) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577650871) (lf 134151559610406) (lf 16577650871) (lf 16577650871))) (node (node (lf 3154239499) (lf 927848738507571264) (lf 3154239499) (lf 3154239499)) (node (lf 134152768102578) (lf 7896071253637961613364) (lf 134152768102578) (lf 134152768102578)) (node (lf 9224371956933029675162) (lf 107761535320076) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105535) (lf 8117513249515194957880) (lf 2105535) (lf 2105535))) (node (node (lf 963870385950048390) (lf 9297969740255699828752) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516155) (lf 112163071623232) (lf 516155) (lf 516155)) (node (lf 16443613413) (lf 9002893894868871446548) (lf 16443613413) (lf 16443613413)) (node (lf 3244331) (lf 14496366680) (lf 3244331) (lf 3244331))) (node (node (lf 1318945) (lf 102260219002904) (lf 1318945) (lf 1318945)) (node (lf 14564270279) (lf 1004410478975811604) (lf 14564270279) (lf 14564270279)) (node (lf 7449927727) (lf 1098987168514752548) (lf 7449927727) (lf 7449927727)) (lf 3318163))) (node (node (node (lf 13355835527) (lf 878307490923020316) (lf 13355835527) (lf 13355835527)) (node (lf 1974465) (lf 963856087936303132) (lf 1974465) (lf 1974465)) (node (lf 102762974726248130400518164) (lf 1099000917913403462) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8389615675) (lf 7969876238833885413418) (lf 8389615675) (lf 8389615675))) (node (node (lf 149535729000462) (lf 138552156643452) (lf 149535729000462) (lf 149535729000462)) (node (lf 9076653869361651925158) (lf 963869282075836468) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053766813) (lf 747678904554389524) (lf 139103053766813) (lf 139103053766813)) (node (lf 8657969217) (lf 14093533244) (lf 8657969217) (lf 8657969217))) (node (node (lf 12550643867) (lf 900799095949033488) (lf 12550643867) (lf 12550643867)) (node (lf 565315) (lf 9298239982621621616704) (lf 565315) (lf 565315)) (node (lf 7584161895) (lf 1098959680724336660) (lf 7584161895) (lf 7584161895)) (node (lf 3359035) (lf 1062968266563846232) (lf 3359035) (lf 3359035))) (node (node (lf 303139) (lf 113263388508184) (lf 303139) (lf 303139)) (node (lf 8634058123378647646346) (lf 122609103093796) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1657395039200723052) (lf 1062970465587003428) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3285391))) (node (node (node (lf 5033271307) (lf 1080959579020197934) (lf 5033271307) (lf 5033271307)) (node (lf 133603213598867) (lf 837765193840148526) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798002144061472918) (lf 666609713080860684) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329366109) (lf 7748515314347014651954) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14161240211) (lf 927820693310210064) (lf 14161240211) (lf 14161240211)) (node (lf 12416639157) (lf 112162400534582) (lf 12416639157) (lf 12416639157)) (node (lf 876645) (lf 7748380189865518874644) (lf 876645) (lf 876645)) (node (lf 3293453) (lf 7969903274725300846660) (lf 3293453) (lf 3293453))) (node (node (lf 85837127663781805736280076) (lf 963856087935844376) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1026932878649893058) (lf 131955086458964) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16846250187) (lf 97860561813540) (lf 16846250187) (lf 16846250187)) (lf 3227973)) (node (node (lf 1035927981531652258) (lf 1135039055815114776) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8707854107422429315212) (lf 14966636582) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880275) (lf 7748434242956652068902) (lf 16577880275) (lf 16577880275)) (lf 3416479)))) (node (node (node (node (lf 1335431) (lf 864780748316999696) (lf 1335431) (lf 1335431)) (node (lf 8633913991695749628042) (lf 918834390011133980) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020455122562727954) (lf 1004410481391730744) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1135041812513980596) (lf 7969876236634862157862) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10537246859) (lf 927843788759089210) (lf 10537246859) (lf 10537246859)) (node (lf 31339638464533) (lf 918834391621746740) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510733439179) (lf 8707610877302113878028) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609204256988) (lf 882806689014251576) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 810733704834072708) (lf 8043564121643404345360) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35738222026781) (lf 1135019268766662714) (lf 35738222026781) (lf 35738222026781)) (node (lf 8929278100447367282850) (lf 9002839851673342902292) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359007) (lf 13288407110) (lf 3359007) (lf 3359007))) (node (node (lf 10551816850932691550222) (lf 1080962874132037656) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 8486466154191170060422) (lf 122604942229516) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175177933) (lf 6979813412) (lf 16175177933) (lf 16175177933)) (lf 3293523))) (node (node (node (lf 1220741) (lf 13086916632) (lf 1220741) (lf 1220741)) (node (lf 11745419407) (lf 8855301932278463594524) (lf 11745419407) (lf 11745419407)) (node (lf 64327135158293) (lf 1004413780731969604) (lf 64327135158293) (lf 64327135158293)) (node (lf 17248985305) (lf 972868785957175334) (lf 17248985305) (lf 17248985305))) (node (node (lf 9731956871) (lf 963877535526600768) (lf 9731956871) (lf 9731956871)) (node (lf 1499191) (lf 918844287226544180) (lf 1499191) (lf 1499191)) (node (lf 6241869909) (lf 108861046964236) (lf 6241869909) (lf 6241869909)) (node (lf 2056383) (lf 972878681561825336) (lf 2056383) (lf 2056383))) (node (node (lf 10330428900450345598996) (lf 7084387473004291375120) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1564859) (lf 1135019269169315904) (lf 1564859) (lf 1564859)) (node (lf 1892455) (lf 120956211920916) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 129757136912476) (lf 3359023) (lf 3359023))) (node (node (lf 270365) (lf 112163071459352) (lf 270365) (lf 270365)) (node (lf 12175328513094792527882) (lf 1004423673115541524) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194319) (lf 14764703780) (lf 16175194319) (lf 16175194319)) (lf 3473761))) (node (node (node (lf 13490069639) (lf 963859940924637212) (lf 13490069639) (lf 13490069639)) (node (lf 32439284441139) (lf 8855401011470265925660) (lf 32439284441139) (lf 32439284441139)) (node (lf 12617969311018801217558) (lf 1099000918181838922) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16980599003) (lf 11409358890) (lf 16980599003) (lf 16980599003))) (node (node (lf 1319057) (lf 131952334995540) (lf 1319057) (lf 1319057)) (node (lf 1515577) (lf 9298140896832749518900) (lf 1515577) (lf 1515577)) (node (lf 138553297944732) (lf 882786895388770324) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050817) (lf 15838576700) (lf 17249050817) (lf 17249050817))) (node (node (lf 12550627467) (lf 981863889644453904) (lf 12550627467) (lf 12550627467)) (node (lf 1614019) (lf 1135019269706186824) (lf 1614019) (lf 1614019)) (node (lf 7584161865) (lf 91263491948580) (lf 7584161865) (lf 7584161865)) (node (lf 3244349) (lf 1099008059235991656) (lf 3244349) (lf 3244349))) (node (node (lf 1368227) (lf 131955086458904) (lf 1368227) (lf 1368227)) (node (lf 112713566560397) (lf 122610042732580) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248952557) (lf 6567806593440074252326) (lf 17248952557) (lf 17248952557)) (lf 3482023))) (node (node (node (lf 11476770955) (lf 864790095440904244) (lf 11476770955) (lf 11476770955)) (node (lf 8929061900174174208146) (lf 7896071250339426730030) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 48934106603545) (lf 81373255860236) (lf 48934106603545) (lf 48934106603545)) (node (lf 114852675792889672658419804) (lf 9002902918560800620594) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 46730922074131) (lf 1080943082922508304) (lf 46730922074131) (lf 46730922074131)) (node (lf 1531963) (lf 1080963973643927606) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 8707610881700160389140) (lf 942187) (lf 942187)) (node (lf 3440913) (lf 120959433146436) (lf 3440913) (lf 3440913))) (node (node (lf 88521223348365) (lf 810743593928343576) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630279) (lf 1135039061183922288) (lf 1630279) (lf 1630279)) (node (lf 68727060930667) (lf 972875381952888868) (lf 68727060930667) (lf 68727060930667)) (lf 3162439)) (node (node (lf 3825524773) (lf 918829991964557340) (lf 3825524773) (lf 3825524773)) (node (lf 1504262753983479822) (lf 1062972118746890278) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16309182643) (lf 828753594928267302) (lf 16309182643) (lf 16309182643)) (lf 3359103))))) (node (node (node (node (node (lf 286725) (lf 3539327) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 6862999529118679597084) (lf 1400875) (lf 1400875)) (node (lf 999912930287337614) (lf 122607492366386) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13724936101522781798484) (lf 8707691956389057855526) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13624500363) (lf 837769597188259894) (lf 13624500363) (lf 13624500363)) (node (lf 31339638579221) (lf 112161863663662) (lf 31339638579221) (lf 31339638579221)) (node (lf 48933972287513) (lf 882782497342259212) (lf 48933972287513) (lf 48933972287513)) (node (lf 139105067245805) (lf 9002983983354093436978) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 46732801187861) (lf 7084252365015470014480) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558541550600218) (lf 918839889582620730) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876163) (lf 97866467393556) (lf 1876163) (lf 1876163)) (node (lf 3277077) (lf 8117513256112264724548) (lf 3277077) (lf 3277077))) (node (node (lf 8117288054694580748428) (lf 95663149137944) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 118211393167559) (lf 1080981565829988436) (lf 118211393167559) (lf 118211393167559)) (node (lf 1639378441399517284) (lf 12348489764) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3457353))) (node (node (node (lf 1335443) (lf 89620666875928) (lf 1335443) (lf 1335443)) (node (lf 15839084684) (lf 918836589034422300) (lf 15839084684) (lf 15839084684)) (node (lf 1089990970752647314) (lf 105015709335608) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2023655) (lf 108862791794726) (lf 2023655) (lf 2023655))) (node (node (lf 13758603405) (lf 900825489529700416) (lf 13758603405) (lf 13758603405)) (node (lf 64325524299797) (lf 837768492375031860) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003542139035) (lf 101164465455116) (lf 138003542139035) (lf 138003542139035)) (node (lf 1007727) (lf 7748542339243313807416) (lf 1007727) (lf 1007727))) (node (node (lf 5838659603) (lf 7084360451406527102992) (lf 5838659603) (lf 5838659603)) (node (lf 35738221977629) (lf 918844288031850560) (lf 35738221977629) (lf 35738221977629)) (node (lf 7047258149) (lf 81370840268820) (lf 7047258149) (lf 7047258149)) (node (lf 3178789) (lf 120959835799626) (lf 3178789) (lf 3178789))) (node (node (lf 1826977) (lf 112162400288792) (lf 1826977) (lf 1826977)) (node (lf 57730333745223) (lf 1004421473555382284) (lf 57730333745223) (lf 57730333745223)) (node (lf 9298240007368016167116) (lf 945863679390810148) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3277145))) (node (node (node (lf 1105927) (lf 138549404860440) (lf 1105927) (lf 1105927)) (node (lf 8781505959233624260750) (lf 8855337961075482624028) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972254741) (lf 1099000917779185732) (lf 48933972254741) (lf 48933972254741)) (node (lf 140753999134904) (lf 9003001991155533185062) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 13892706439) (lf 1080969474624847936) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957927) (lf 112162266316852) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605853) (lf 134149814779916) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958079) (lf 13153894460) (lf 1958079) (lf 1958079))) (node (node (lf 10330573028833030774804) (lf 7600923328666862616592) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 11806492703664705601592) (lf 981890277923520576) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6912794663) (lf 945837292588253204) (lf 6912794663) (lf 6912794663)) (node (lf 3162419) (lf 972892975212986450) (lf 3162419) (lf 3162419))) (node (node (lf 270353) (lf 1080969471201902616) (lf 270353) (lf 270353)) (node (lf 129207314784459) (lf 122607492284452) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040911023) (lf 990907372917112868) (lf 16040911023) (lf 16040911023)) (lf 3260771))) (node (node (node (lf 13422870660) (lf 819750800632234030) (lf 13422870660) (lf 13422870660)) (node (lf 102816619602099) (lf 810743596075876398) (lf 102816619602099) (lf 102816619602099)) (node (lf 119311441748119) (lf 1826920) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846250171) (lf 9002839868166017318962) (lf 16846250171) (lf 16846250171))) (node (node (lf 10134659219) (lf 783705503086870544) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558553) (lf 7379562420672666271798) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827023) (lf 990873288056274964) (lf 1827023) (lf 1827023)) (node (lf 3219847) (lf 118754235842620) (lf 3219847) (lf 3219847))) (node (node (lf 33537050976269) (lf 783712100156669976) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940565910847266882) (lf 9298122893429356281928) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7181262891) (lf 990883183660941348) (lf 7181262891) (lf 7181262891)) (lf 3440961)) (node (node (lf 10773348927598900822020) (lf 131948912214040) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 121509793800333) (lf 1004403883113906214) (lf 121509793800333) (lf 121509793800333)) (node (lf 7852679219) (lf 8117333095634495160358) (lf 7852679219) (lf 7852679219)) (lf 3309941)))) (node (node (node (node (lf 1106053) (lf 13691543619) (lf 1106053) (lf 1106053)) (node (lf 10994736874783047434250) (lf 810733700471226396) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1728595) (lf 14966734898) (lf 1728595) (lf 1728595)) (node (lf 16980549875) (lf 972868784883204134) (lf 16980549875) (lf 16980549875))) (node (node (lf 9887580933094851559428) (lf 100066497560630) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 64325524299827) (lf 9298086850338686091310) (lf 64325524299827) (lf 64325524299827)) (node (lf 14564376776) (lf 6789149493632830849036) (lf 14564376776) (lf 14564376776)) (node (lf 141304224653533) (lf 1062950674377441336) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 83418980840616371454885892) (lf 6641611572038928285712) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 138001260044443) (lf 8855301948771138011194) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892547) (lf 9002812830075578630164) (lf 1892547) (lf 1892547)) (node (lf 3424537) (lf 972885278631592004) (lf 3424537) (lf 3424537))) (node (node (lf 990879889489035404) (lf 819754091852234776) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 118210990497927) (lf 1135039055815114836) (lf 118210990497927) (lf 118210990497927)) (node (lf 139104127639757) (lf 1062950674377408548) (lf 139104127639757) (lf 139104127639757)) (lf 3293515))) (node (node (node (lf 1409392645) (lf 107214597963800) (lf 1409392645) (lf 1409392645)) (node (lf 61026049810447) (lf 9297996768450533867548) (lf 61026049810447) (lf 61026049810447)) (node (lf 64327403610195) (lf 122609103093820) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880247) (lf 120957419880486) (lf 16577880247) (lf 16577880247))) (node (node (lf 1140973575) (lf 112163071483968) (lf 1140973575) (lf 1140973575)) (node (lf 134702322573461) (lf 918839889179967540) (lf 134702322573461) (lf 134702322573461)) (node (lf 138003407790235) (lf 972854491232043020) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105591) (lf 129754720993336) (lf 2105591) (lf 2105591))) (node (node (lf 12282159239) (lf 7896017190651223769104) (lf 12282159239) (lf 12282159239)) (node (lf 11658630518499585720348) (lf 8855337980866691924032) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 7852564549) (lf 7969876226739257507860) (lf 7852564549) (lf 7852564549)) (node (lf 3326245) (lf 14093713490) (lf 3326245) (lf 3326245))) (node (node (lf 1826971) (lf 1135007169977434136) (lf 1826971) (lf 1826971)) (node (lf 1477237858288345156) (lf 122605478903828) (lf 1477237858288345156) (lf 1477237858288345156)) (node (lf 7584211023) (lf 1062957271447273508) (lf 7584211023) (lf 7584211023)) (lf 3473755))) (node (node (node (lf 1368199) (lf 819744752848519196) (lf 1368199) (lf 1368199)) (node (lf 12953444497) (lf 981896879422521372) (lf 12953444497) (lf 12953444497)) (node (lf 64327672045589) (lf 1004421477447696454) (lf 64327672045589) (lf 64327672045589)) (node (lf 140753864687800) (lf 990885382684377130) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 1224996691971784716) (lf 112163609141320) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 135802102669479) (lf 1135019268364009524) (lf 135802102669479) (lf 135802102669479)) (node (lf 68725718556701) (lf 972854492306014220) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056893) (lf 107759119401020) (lf 1056893) (lf 1056893))) (node (node (lf 6107389979) (lf 8855301925681393827856) (lf 6107389979) (lf 6107389979)) (node (lf 12953526433) (lf 9298122889031309770816) (lf 12953526433) (lf 12953526433)) (node (lf 16577781927) (lf 9002983966861419020308) (lf 16577781927) (lf 16577781927)) (node (lf 3424567) (lf 1098993765584797778) (lf 3424567) (lf 3424567))) (node (node (lf 12953329809) (lf 963880277192015896) (lf 12953329809) (lf 12953329809)) (node (lf 8634058124478226456770) (lf 14965768228) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 62129856946281) (lf 1062968266563715108) (lf 62129856946281) (lf 62129856946281)) (lf 3178861))) (node (node (node (lf 1006739467) (lf 112161864310830) (lf 1006739467) (lf 1006739467)) (node (lf 133603213615283) (lf 819750795330633774) (lf 133603213615283) (lf 133603213615283)) (node (lf 9076798002144061571270) (lf 1004423677276291154) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727732084829) (lf 97863514685490) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12013723795) (lf 864770297587499024) (lf 12013723795) (lf 12013723795)) (node (lf 3825639449) (lf 9298023804341949300790) (lf 3825639449) (lf 3825639449)) (node (lf 193522637176864) (lf 747678906030800916) (lf 193522637176864) (lf 193522637176864)) (node (lf 3326211) (lf 134148204068924) (lf 3326211) (lf 3326211))) (node (node (lf 85835946946058649289785356) (lf 864776894657298456) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 11953940565910645915652) (lf 981897982155374670) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726059) (lf 882798990016725028) (lf 15906726059) (lf 15906726059)) (lf 3547567)) (node (node (lf 127005875364007) (lf 1135024762163740696) (lf 127005875364007) (lf 127005875364007)) (node (lf 990904631520952460) (lf 1004411579695415334) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16846332147) (lf 7231925408891845099558) (lf 16846332147) (lf 16846332147)) (lf 3187075)))) (node (node (node (node (lf 1597573) (lf 819744752043212816) (lf 1597573) (lf 1597573)) (node (lf 12550758539) (lf 9297969746852769595420) (lf 12550758539) (lf 12550758539)) (node (lf 63228026200147) (lf 1099000916571226162) (lf 63228026200147) (lf 63228026200147)) (node (lf 16980549813) (lf 1098969576328626214) (lf 16980549813) (lf 16980549813))) (node (node (lf 1206980094170578948) (lf 864793393975787578) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 33538930286629) (lf 1135002771931168814) (lf 33538930286629) (lf 33538930286629)) (node (lf 12765696388745191374874) (lf 91268860657676) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1153060609606975708) (lf 7748515317645549535288) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 85771907383428) (lf 7600842263873569800208) (lf 85771907383428) (lf 85771907383428)) (node (lf 1126004372998013082) (lf 9298059835337991585850) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925283) (lf 7748461254658811691028) (lf 1925283) (lf 1925283)) (node (lf 3391773) (lf 1062957271447568452) (lf 3391773) (lf 3391773))) (node (node (lf 221207) (lf 112162266054680) (lf 221207) (lf 221207)) (node (lf 8486466157489772093634) (lf 1004393985764278284) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175177957) (lf 491556) (lf 16175177957) (lf 16175177957)) (lf 3490127))) (node (node (node (lf 4630683653) (lf 107215269134360) (lf 4630683653) (lf 4630683653)) (node (lf 11745452199) (lf 864776895999770652) (lf 11745452199) (lf 11745452199)) (node (lf 51132995624981) (lf 122610311200828) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577896665) (lf 7969939287029645459494) (lf 16577896665) (lf 16577896665))) (node (node (lf 3154239495) (lf 105558753935395) (lf 3154239495) (lf 3154239495)) (node (lf 1098979476296319124) (lf 8043645206227906461748) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224371956933029609626) (lf 7748515293456293724172) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056439) (lf 8707809059874974351416) (lf 2056439) (lf 2056439))) (node (node (lf 48929945346069) (lf 7084369458605781860368) (lf 48929945346069) (lf 48929945346069)) (node (lf 516151) (lf 963882483328925760) (lf 516151) (lf 516151)) (node (lf 15906676933) (lf 108861583835156) (lf 15906676933) (lf 15906676933)) (node (lf 3260715) (lf 129756868477016) (lf 3260715) (lf 3260715))) (node (node (lf 2214830105) (lf 963872580610506776) (lf 2214830105) (lf 2214830105)) (node (lf 14564270277) (lf 1004411578487455764) (lf 14564270277) (lf 14564270277)) (node (lf 7449731119) (lf 13556596772) (lf 7449731119) (lf 7449731119)) (lf 3375457))) (node (node (node (lf 11208417415) (lf 112161126055964) (lf 11208417415) (lf 11208417415)) (node (lf 1974417) (lf 981870486714220572) (lf 1974417) (lf 1974417)) (node (lf 1761367) (lf 14966931530) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 882798992432857130) (lf 8255135803) (lf 8255135803))) (node (node (lf 149535729000460) (lf 113260637093966) (lf 149535729000460) (lf 149535729000460)) (node (lf 9076653869361651925142) (lf 981883680853753908) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139103053652125) (lf 801722100888141844) (lf 139103053652125) (lf 139103053652125)) (node (lf 1056833) (lf 14496235580) (lf 1056833) (lf 1056833))) (node (node (lf 14698127515) (lf 9298059812248247402512) (lf 14698127515) (lf 14698127515)) (node (lf 581699) (lf 112163608494152) (lf 581699) (lf 581699)) (node (lf 7047274569) (lf 765703198936973348) (lf 7047274569) (lf 7047274569)) (node (lf 3440955) (lf 1098997064119681112) (lf 3440955) (lf 3440955))) (node (node (lf 319523) (lf 13690896408) (lf 319523) (lf 319523)) (node (lf 8634058124478159274122) (lf 1564708) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657395039200723048) (lf 1098999263142838308) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3375473))) (node (node (node (lf 5033517067) (lf 1135002774548742190) (lf 5033517067) (lf 5033517067)) (node (lf 6863008549520194945170) (lf 7379562416274619760686) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798001593970114710) (lf 6124985642184786214924) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366077) (lf 7969876243231931924530) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161436819) (lf 79170474541072) (lf 14161436819) (lf 14161436819)) (node (lf 12953526455) (lf 1080976072969682998) (lf 12953526455) (lf 12953526455)) (node (lf 942181) (lf 7969741118750436147220) (lf 942181) (lf 942181)) (node (lf 3326221) (lf 909834883848290372) (lf 3326221) (lf 3326221))) (node (node (lf 86322065875085) (lf 981870486713761816) (lf 86322065875085) (lf 86322065875085)) (node (lf 918844288368394372) (lf 138552156323924) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16846250155) (lf 882803388063301668) (lf 16846250155) (lf 16846250155)) (lf 3260741)) (node (node (lf 1035923583015338118) (lf 6641611578635998052380) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1062970472097415308) (lf 1004418176765280294) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16577880243) (lf 8117369124431514189862) (lf 16577880243) (lf 16577880243)) (lf 3473789)))) (node (node (node (node (lf 1597575) (lf 864770297789153296) (lf 1597575) (lf 1597575)) (node (lf 1400973) (lf 819740899725983772) (lf 1400973) (lf 1400973)) (node (lf 133605361377491) (lf 1004411580903374904) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023543) (lf 8117450189224807006246) (lf 2023543) (lf 2023543))) (node (node (lf 10537279629) (lf 102265520816186) (lf 10537279629) (lf 10537279629)) (node (lf 64325255864357) (lf 819754093865517108) (lf 64325255864357) (lf 64325255864357)) (node (lf 138003542139091) (lf 9002758782482003574796) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056891) (lf 9002893914660080746552) (lf 1056891) (lf 1056891))) (node (node (lf 98966516703364) (lf 8855220860888101011472) (lf 98966516703364) (lf 98966516703364)) (node (lf 68723839311931) (lf 963872580610719802) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 882786895388966932) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 129755660517446) (lf 3408159) (lf 3408159))) (node (node (lf 1319067) (lf 1135006070465789976) (lf 1319067) (lf 1319067)) (node (lf 8486466157489704943750) (lf 1004410478438940684) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104127590605) (lf 129749620326436) (lf 139104127590605) (lf 139104127590605)) (lf 3391829))) (node (node (node (lf 1613957) (lf 117658683621400) (lf 1613957) (lf 1613957)) (node (lf 16040452263) (lf 9298023790048298139676) (lf 16040452263) (lf 16040452263)) (node (lf 51133264076869) (lf 14966882372) (lf 51133264076869) (lf 51133264076869)) (node (lf 17248985273) (lf 8707836071577133973542) (lf 17248985273) (lf 17248985273))) (node (node (lf 13892722831) (lf 981890277923356707) (lf 13892722831) (lf 13892722831)) (node (lf 65424633258007) (lf 900818887158333492) (lf 65424633258007) (lf 65424633258007)) (node (lf 8389369947) (lf 111060070252556) (lf 8389369947) (lf 8389369947)) (node (lf 2023663) (lf 990893080071340088) (lf 2023663) (lf 2023663))) (node (node (lf 10330573015638421454868) (lf 837748701165731856) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1564855) (lf 927847081992372288) (lf 1564855) (lf 1564855)) (node (lf 7449944167) (lf 9932963860) (lf 7449944167) (lf 7449944167)) (node (lf 3440943) (lf 134155183489116) (lf 3440943) (lf 3440943))) (node (node (lf 2214797329) (lf 927847081589604376) (lf 2214797329) (lf 2214797329)) (node (lf 12175328519691862294538) (lf 1099000914557960212) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194287) (lf 852004) (lf 16175194287) (lf 16175194287)) (lf 3490145))) (node (node (node (lf 13490069637) (lf 981874339434151964) (lf 13490069637) (lf 13490069637)) (node (lf 32439284424723) (lf 9298140883638609985564) (lf 32439284424723) (lf 32439284424723)) (node (lf 12618104419557713788950) (lf 14966997074) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16980598971) (lf 8117540263416377835562) (lf 16980598971) (lf 16980598971))) (node (node (lf 1204243) (lf 138549404860500) (lf 1204243) (lf 1204243)) (node (lf 35737953558581) (lf 9298239976024551850036) (lf 35737953558581) (lf 35737953558581)) (node (lf 1135028616763637916) (lf 891794094777729044) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2105585) (lf 16375513148) (lf 2105585) (lf 2105585))) (node (node (lf 14698111115) (lf 1080943082922999824) (lf 14698111115) (lf 14698111115)) (node (lf 1630403) (lf 963880277192114248) (lf 1630403) (lf 1630403)) (node (lf 13282160193960349040712) (lf 882796790993436708) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3277117)) (node (node (lf 1400995) (lf 138552156323864) (lf 1400995) (lf 1400995)) (node (lf 130306960629963) (lf 122610311200804) (lf 130306960629963) (lf 130306960629963)) (node (lf 140753663541484) (lf 765703200144965670) (lf 140753663541484) (lf 140753663541484)) (lf 3506545))) (node (node (node (lf 13624254603) (lf 878307492533633076) (lf 13624254603) (lf 13624254603)) (node (lf 8929061901273685835922) (lf 8855301942174068244526) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5973401673) (lf 7969660049559096819724) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792889672658419772) (lf 118759201898546) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15944596496389) (lf 1134986279256260624) (lf 15944596496389) (lf 15944596496389)) (node (lf 33539064487979) (lf 1135007169977679926) (lf 33539064487979) (lf 33539064487979)) (node (lf 106994141370981130044981282) (lf 9002758786880050085908) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457297) (lf 13154189380) (lf 3457297) (lf 3457297))) (node (node (lf 121506840682645) (lf 864786790262095896) (lf 121506840682645) (lf 121506840682645)) (node (lf 56630687883271) (lf 981897974504915022) (lf 56630687883271) (lf 56630687883271)) (node (lf 68727060930661) (lf 1098976173398310948) (lf 68727060930661) (lf 68727060930661)) (lf 3211591)) (node (node (lf 7046750245) (lf 7600842270470639566876) (lf 7046750245) (lf 7046750245)) (node (lf 1504262753983447054) (lf 1099000915765919782) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 9224480056519836713138) (lf 7231952430489609371686) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3383707))))) (node (node (node (node (node (lf 548869) (lf 89619861889040) (lf 548869) (lf 548869)) (node (lf 32438747488267) (lf 7084360458003596869660) (lf 32438747488267) (lf 32438747488267)) (node (lf 1071978770998050958) (lf 1004410480989077554) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13724936101522781798452) (lf 882796790993616934) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7453250302387237781643) (lf 864791194952532022) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864371) (lf 1080976072432812078) (lf 64325255864371) (lf 64325255864371)) (node (lf 5973286937) (lf 9395535884) (lf 5973286937) (lf 5973286937)) (node (lf 139105067245789) (lf 12348522552) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 83417800140907063963435012) (lf 918820095554453520) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 102816351084699) (lf 7600923351756606799930) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876131) (lf 7969795161945964691476) (lf 1876131) (lf 1876131)) (node (lf 3293461) (lf 945863680867319876) (lf 3293461) (lf 3293461))) (node (node (lf 990879889489084564) (lf 963865983540641816) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 127007486189767) (lf 1135024762163740756) (lf 127007486189767) (lf 127007486189767)) (node (lf 1639378441600868452) (lf 945857082320945188) (lf 1639378441600868452) (lf 1639378441600868452)) (lf 3162443))) (node (node (node (lf 1597587) (lf 95668450738200) (lf 1597587) (lf 1597587)) (node (lf 1433647) (lf 837755298235498524) (lf 1433647) (lf 1433647)) (node (lf 8929206034056095482002) (lf 1099000916973879352) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023639) (lf 7969885243834116915238) (lf 2023639) (lf 2023639))) (node (node (lf 7526974222789667537028) (lf 900827140743299136) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 64324987297813) (lf 7896044232040197341236) (lf 64324987297813) (lf 64324987297813)) (node (lf 138003407855819) (lf 828739304229896204) (lf 138003407855819) (lf 138003407855819)) (node (lf 974959) (lf 118759604551736) (lf 974959) (lf 974959))) (node (node (lf 5838921751) (lf 918833289694183440) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311925) (lf 900825484228100160) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852630117) (lf 1098959680723976212) (lf 7852630117) (lf 7852630117)) (node (lf 3227941) (lf 13556842570) (lf 3227941) (lf 3227941))) (node (node (lf 1269911) (lf 100061195714584) (lf 1269911) (lf 1269911)) (node (lf 57730333745221) (lf 1004423672578670604) (lf 57730333745221) (lf 57730333745221)) (node (lf 1957999) (lf 972885277557686308) (lf 1957999) (lf 1957999)) (lf 3359067))) (node (node (node (lf 4765048839) (lf 138551552344088) (lf 4765048839) (lf 4765048839)) (node (lf 1581231) (lf 9298059818845317169180) (lf 1581231) (lf 1581231)) (node (lf 64327403610133) (lf 1004413780866187334) (lf 64327403610133) (lf 64327403610133)) (node (lf 1153056760913395896) (lf 9003074048749571244070) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 13892968591) (lf 1080971125838446656) (lf 13892968591) (lf 13892968591)) (node (lf 101717107957911) (lf 963882482523619380) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369941) (lf 7969939272735994298380) (lf 8389369941) (lf 8389369941)) (node (lf 9445859000902036996286) (lf 945863679390810172) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1269787) (lf 864770298930003984) (lf 1269787) (lf 1269787)) (node (lf 96718788228421268288241696) (lf 1080969471202066496) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911047) (lf 9002956945263654748180) (lf 16040911047) (lf 16040911047)) (node (lf 3227955) (lf 9002984000946279481426) (lf 3227955) (lf 3227955))) (node (node (lf 532513) (lf 1135012667535654936) (lf 532513) (lf 532513)) (node (lf 120410282221707) (lf 101159298072612) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040714415) (lf 1098993765584617508) (lf 16040714415) (lf 16040714415)) (lf 3309923))) (node (node (node (lf 13422952582) (lf 837765199141748782) (lf 13422952582) (lf 13422952582)) (node (lf 100617462112403) (lf 8855247898978539700270) (lf 100617462112403) (lf 100617462112403)) (node (lf 119311441649815) (lf 15839518828) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846119099) (lf 882803388063383602) (lf 16846119099) (lf 16846119099))) (node (node (lf 10403094675) (lf 810727101253746704) (lf 10403094675) (lf 10403094675)) (node (lf 3825655833) (lf 918839889314185270) (lf 3825655833) (lf 3825655833)) (node (lf 193522637176920) (lf 81370840072212) (lf 193522637176920) (lf 193522637176920)) (node (lf 3227907) (lf 1098997064119550012) (lf 3227907) (lf 3227907))) (node (node (lf 51129237020685) (lf 810733698323546136) (lf 51129237020685) (lf 51129237020685)) (node (lf 11953868501719538221060) (lf 9298140907827865796680) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040960235) (lf 1062940778772611108) (lf 16040960235) (lf 16040960235)) (lf 3473729)) (node (node (lf 1368103) (lf 138546787287064) (lf 1368103) (lf 1368103)) (node (lf 130305886822541) (lf 91263693455398) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986896979) (lf 8707628905994274553894) (lf 7986896979) (lf 7986896979)) (lf 3342709)))) (node (node (node (node (lf 1138821) (lf 734172510832263184) (lf 1138821) (lf 1138821)) (node (lf 10994736881380117200906) (lf 7896017197248293535772) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 50033618231379) (lf 1004418177570586674) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662517) (lf 990883183661121574) (lf 16443662517) (lf 16443662517))) (node (node (lf 9887580933094851559428) (lf 981884785264377910) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 29140480991253) (lf 963865983540953134) (lf 29140480991253) (lf 29140480991253)) (node (lf 1794139) (lf 747674507984289804) (lf 1794139) (lf 1794139)) (node (lf 139104664527069) (lf 1098979471933276216) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 99516339626131) (lf 6715398548333900709904) (lf 99516339626131) (lf 99516339626131)) (node (lf 855786745484361882) (lf 9298023806540972556346) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892515) (lf 828743699323617300) (lf 1892515) (lf 1892515)) (node (lf 3473689) (lf 9002983993249698086980) (lf 3473689) (lf 3473689))) (node (node (lf 270363) (lf 837768490630152216) (lf 270363) (lf 270363)) (node (lf 127008023109831) (lf 122608700391487) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980484331) (lf 1098979471933243428) (lf 16980484331) (lf 16980484331)) (lf 3342667))) (node (node (node (lf 2483134469) (lf 102265520603160) (lf 2483134469) (lf 2483134469)) (node (lf 11142328850567594852390) (lf 7379562406379015110684) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 48933972369429) (lf 1826876) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577781975) (lf 11140923430) (lf 16577781975) (lf 16577781975))) (node (node (lf 3154255887) (lf 112163273834560) (lf 3154255887) (lf 3154255887)) (node (lf 134702591025301) (lf 7600923348458071916596) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224371956933029675210) (lf 990868890009960460) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105583) (lf 134152767569976) (lf 2105583) (lf 2105583))) (node (node (lf 14429642887) (lf 8043591143241168617488) (lf 14429642887) (lf 14429642887)) (node (lf 11658900736126696718364) (lf 9298059838636526469184) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7852564517) (lf 8117450179329202356244) (lf 7852564517) (lf 7852564517)) (node (lf 3375401) (lf 134154512400466) (lf 3375401) (lf 3375401))) (node (node (lf 1237135) (lf 864793387331960856) (lf 1237135) (lf 1237135)) (node (lf 119310502125765) (lf 1004393986301149204) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584210991) (lf 1098986069003108388) (lf 7584210991) (lf 7584210991)) (lf 3490139))) (node (node (node (lf 1630343) (lf 837759151358033948) (lf 1630343) (lf 1630343)) (node (lf 16174669969) (lf 1080976071224852508) (lf 16174669969) (lf 16174669969)) (node (lf 64327135043605) (lf 1004423676470984774) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 93465468174378) (lf 2056315) (lf 2056315))) (node (node (lf 149534722342924) (lf 13691543636) (lf 149534722342924) (lf 149534722342924)) (node (lf 100617327796375) (lf 927840484922605620) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103053766861) (lf 9002983962463372509196) (lf 139103053766861) (lf 139103053766861)) (node (lf 8658067521) (lf 1098986069003108412) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537361555) (lf 9298023783451228373008) (lf 10537361555) (lf 10537361555)) (node (lf 17248559289) (lf 8855419045659984740416) (lf 17248559289) (lf 17248559289)) (node (lf 15503777959) (lf 990873288862040084) (lf 15503777959) (lf 15503777959)) (node (lf 3506487) (lf 990910672257384536) (lf 3506487) (lf 3506487))) (node (node (lf 105563922071696) (lf 1080973869248479256) (lf 105563922071696) (lf 105563922071696)) (node (lf 8043708269824413548682) (lf 122608700391460) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13577380161132323242088) (lf 1098997064119549988) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3244397))) (node (node (node (lf 1812045835) (lf 95668451049518) (lf 1812045835) (lf 1812045835)) (node (lf 102816619585683) (lf 8855256906177794457646) (lf 102816619585683) (lf 102816619585683)) (node (lf 8191327264458147414166) (lf 1099000918718709842) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727732019261) (lf 1098976173398392882) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14161207443) (lf 900799095143333904) (lf 14161207443) (lf 14161207443)) (node (lf 4362543129) (lf 900819986669961270) (lf 4362543129) (lf 4362543129)) (node (lf 193522637144096) (lf 7231871355800711905300) (lf 193522637144096) (lf 193522637144096)) (node (lf 3178765) (lf 108864805060676) (lf 3178765) (lf 3178765))) (node (node (lf 85837127537679366701088780) (lf 112160655245336) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 125907840344261) (lf 117661435084884) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040943819) (lf 11408850980) (lf 16040943819) (lf 16040943819)) (lf 3178821)) (node (node (lf 127005338427527) (lf 1080983764853276696) (lf 127005338427527) (lf 127005338427527)) (node (lf 1062962225558880396) (lf 1004413778718703654) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16443662547) (lf 7453286337776762372134) (lf 16443662547) (lf 16443662547)) (lf 3375485)))) (node (node (node (node (lf 1138823) (lf 837759150552727568) (lf 1138823) (lf 1138823)) (node (lf 15772115115) (lf 6863008536317934354460) (lf 15772115115) (lf 15772115115)) (node (lf 102158438020456222141603906) (lf 105015708975160) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443547829) (lf 107763280150566) (lf 16443547829) (lf 16443547829))) (node (node (lf 1206980094371930116) (lf 878307492936286266) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 33538930286613) (lf 9298239972726016966702) (lf 33538930286613) (lf 33538930286613)) (node (lf 12765696388745191309338) (lf 7969741114352389636108) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1153060609606910172) (lf 7969876246530466807864) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 98966516703378) (lf 783705505637187600) (lf 98966516703378) (lf 98966516703378)) (node (lf 9224227823600260169882) (lf 112162668970042) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 8117396136133673811988) (lf 1990851) (lf 1990851)) (node (lf 3490077) (lf 1098986069003403332) (lf 3490077) (lf 3490077))) (node (node (lf 221199) (lf 98961684070424) (lf 221199) (lf 221199)) (node (lf 7896134315035445444742) (lf 1004400582834143244) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139104396091597) (lf 118753161871396) (lf 139104396091597) (lf 139104396091597)) (lf 3162451))) (node (node (node (lf 4630814725) (lf 13691543576) (lf 4630814725) (lf 4630814725)) (node (lf 11745452175) (lf 7896071240443822080028) (lf 11745452175) (lf 11745452175)) (node (lf 64327135158341) (lf 134155384815676) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577896633) (lf 9002956955159259398182) (lf 16577896633) (lf 16577896633))) (node (node (lf 5301985295) (lf 105564055699520) (lf 5301985295) (lf 5301985295)) (node (lf 134152566751380) (lf 8855301945472603127860) (lf 134152566751380) (lf 134152566751380)) (node (lf 9224371956382669815962) (lf 882782499758440460) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056431) (lf 9002956965054864048184) (lf 2056431) (lf 2056431))) (node (node (lf 48930482233365) (lf 819734302656217104) (lf 48930482233365) (lf 48930482233365)) (node (lf 516143) (lf 981896881838440512) (lf 516143) (lf 516143)) (node (lf 16443547845) (lf 9002902902068126203924) (lf 16443547845) (lf 16443547845)) (node (lf 3309867) (lf 134154915053656) (lf 3309867) (lf 3309867))) (node (node (lf 2214830097) (lf 1135009369000722456) (lf 2214830097) (lf 2214830097)) (node (lf 118760746303684) (lf 14966489108) (lf 118760746303684) (lf 118760746303684)) (node (lf 16175194347) (lf 14093533220) (lf 16175194347) (lf 16175194347)) (lf 3408225))) (node (node (node (lf 13355901063) (lf 927831143905607708) (lf 13355901063) (lf 13355901063)) (node (lf 131954281660560) (lf 1080949679992766492) (lf 131954281660560) (lf 131954281660560)) (node (lf 48934106587207) (lf 1004418179181199434) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599027) (lf 111062083518506) (lf 16980599027) (lf 16980599027))) (node (node (lf 1187983) (lf 117660831105108) (lf 1187983) (lf 1187983)) (node (lf 9076653869361651826838) (lf 1080962874132299828) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138553297944780) (lf 828743699055018004) (lf 138553297944780) (lf 138553297944780)) (node (lf 2105597) (lf 14764703804) (lf 2105597) (lf 2105597))) (node (node (lf 12550627475) (lf 112159850397712) (lf 12550627475) (lf 12550627475)) (node (lf 614467) (lf 981896882375311432) (lf 614467) (lf 614467)) (node (lf 7584161893) (lf 801731996492808228) (lf 7584161893) (lf 7584161893)) (node (lf 3506491) (lf 1062970465587101788) (lf 3506491) (lf 3506491))) (node (node (lf 352291) (lf 117661435084824) (lf 352291) (lf 352291)) (node (lf 121509793849541) (lf 1826852) (lf 121509793849541) (lf 121509793849541)) (node (lf 1657395039200706664) (lf 129749620686884) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3408241))) (node (node (node (lf 9597722763) (lf 819754099167117364) (lf 9597722763) (lf 9597722763)) (node (lf 8929061901273753084066) (lf 918839888777314350) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1777753) (lf 6567707499954620760076) (lf 1777753) (lf 1777753)) (node (lf 68727329235005) (lf 882803390479368242) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1220629) (lf 963849490866044944) (lf 1220629) (lf 1220629)) (node (lf 12953526453) (lf 963870381587464246) (lf 12953526453) (lf 12953526453)) (node (lf 876647) (lf 8117315071340380995604) (lf 876647) (lf 876647)) (node (lf 3375377) (lf 115461874925636) (lf 3375377) (lf 3375377))) (node (node (lf 121506572230805) (lf 1080949679992307736) (lf 121506572230805) (lf 121506572230805)) (node (lf 1026930679425286276) (lf 1135024767532761174) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15772246187) (lf 891810587452260388) (lf 15772246187) (lf 15772246187)) (lf 3293509)) (node (node (lf 1035927981061849222) (lf 6715398554930970476572) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695823) (lf 1004421475300212774) (lf 1695823) (lf 1695823)) (node (lf 16846315731) (lf 8707664934791293583398) (lf 16846315731) (lf 16846315731)) (lf 3506557)))) (node (node (node (node (lf 1204363) (lf 878307490117713936) (lf 1204363) (lf 1204363)) (node (lf 1941675) (lf 8855256896282189807644) (lf 1941675) (lf 1941675)) (node (lf 1089990970954113218) (lf 1004413779926663224) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7986798647) (lf 882796793409601574) (lf 7986798647) (lf 7986798647))) (node (node (lf 112710479126669) (lf 981886984287633466) (lf 112710479126669) (lf 112710479126669)) (node (lf 64325255864341) (lf 7084387492795500675124) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510733439131) (lf 93467883945996) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056887) (lf 108863999754296) (lf 1056887) (lf 1056887))) (node (node (lf 1237015) (lf 9297942718657935556624) (lf 1237015) (lf 1237015)) (node (lf 33539064504349) (lf 981886979388637242) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315726437) (lf 9932603412) (lf 7315726437) (lf 7315726437)) (node (lf 3440927) (lf 134153707094086) (lf 3440927) (lf 3440927))) (node (node (lf 1319063) (lf 837769590141796376) (lf 1319063) (lf 1319063)) (node (lf 1646665) (lf 1004411577950584844) (lf 1646665) (lf 1646665)) (node (lf 16980484325) (lf 134148203708452) (lf 16980484325) (lf 16980484325)) (lf 3424597))) (node (node (node (lf 10000375941) (lf 117660831105048) (lf 10000375941) (lf 10000375941)) (node (lf 16040452239) (lf 918844285615931420) (lf 16040452239) (lf 16040452239)) (node (lf 64327672078421) (lf 1004418178778546244) (lf 64327672078421) (lf 64327672078421)) (node (lf 16443449529) (lf 9002983976757023670310) (lf 16443449529) (lf 16443449529))) (node (node (lf 11745222795) (lf 981890282822516800) (lf 11745222795) (lf 11745222795)) (node (lf 93694038668630720082395158) (lf 8855337974269622157364) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6241869853) (lf 118756651761676) (lf 6241869853) (lf 6241869853)) (node (lf 2023647) (lf 9003002001051137835064) (lf 2023647) (lf 2023647))) (node (node (lf 84628054252200188107210772) (lf 9297996761853464100880) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564847) (lf 8855365002464456196160) (lf 1564847) (lf 1564847)) (node (lf 7986815079) (lf 134150351650836) (lf 7986815079) (lf 7986815079)) (node (lf 3457327) (lf 15838576744) (lf 3457327) (lf 3457327))) (node (node (lf 4362346521) (lf 105558753935384) (lf 4362346521) (lf 4362346521)) (node (lf 120410416455883) (lf 122606686879780) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943823) (lf 15838576676) (lf 16040943823) (lf 16040943823)) (lf 3514795))) (node (node (node (lf 9664774276) (lf 1080953531236483100) (lf 9664774276) (lf 9664774276)) (node (lf 63225878470707) (lf 9298239962830412316700) (lf 63225878470707) (lf 63225878470707)) (node (lf 12618104419557713690646) (lf 14967046232) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16846315739) (lf 828760191998033970) (lf 16846315739) (lf 16846315739))) (node (node (lf 3422724115) (lf 1135026963804553306) (lf 3422724115) (lf 3422724115)) (node (lf 3825655861) (lf 7084387493895012302902) (lf 3825655861) (lf 3825655861)) (node (lf 138553297830044) (lf 9932406804) (lf 138553297830044) (lf 138553297830044)) (node (lf 2105537) (lf 972892974139195452) (lf 2105537) (lf 2105537))) (node (node (lf 14698373275) (lf 1134986279256752144) (lf 14698373275) (lf 14698373275)) (node (lf 1663171) (lf 981894675970031688) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 909818389160312868) (lf 1925227) (lf 1925227)) (lf 3350935)) (node (node (lf 1466531) (lf 1080977167783411736) (lf 1466531) (lf 1466531)) (node (lf 121509793849485) (lf 12818645028) (lf 121509793849485) (lf 121509793849485)) (node (lf 1990771) (lf 7231889380094826070054) (lf 1990771) (lf 1990771)) (lf 3539313))) (node (node (node (lf 11476787339) (lf 112162266964020) (lf 11476787339) (lf 11476787339)) (node (lf 1482805) (lf 9298023799943902789678) (lf 1482805) (lf 1482805)) (node (lf 5973401625) (lf 747674506507878412) (lf 5973401625) (lf 5973401625)) (node (lf 114852675792889672658288700) (lf 134152364916786) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 29139004497941) (lf 6420169578360718196752) (lf 29139004497941) (lf 29139004497941)) (node (lf 32439015923739) (lf 8855419040162426601526) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892581) (lf 6567806583544469602324) (lf 1892581) (lf 1892581)) (node (lf 3490065) (lf 129755526299716) (lf 3490065) (lf 3490065))) (node (node (lf 121506840682637) (lf 900815587817930776) (lf 121506840682637) (lf 121506840682637)) (node (lf 98531217785703672605851654) (lf 1080977167783460942) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429788193594314408036) (lf 101159096746020) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3260743)) (node (node (lf 7046897703) (lf 783712102706954268) (lf 7046897703) (lf 7046897703)) (node (lf 131405532717255) (lf 1004410480452206634) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007157) (lf 101166210285606) (lf 2007157) (lf 2007157)) (lf 3441023))))))
set_option maxRecDepth 524288 in
private def p28695 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x76c0f8439b86ba0e6a23ac4e308e911ce271847288e3138c23842d1867a0b4216ac33d05a909f60ef827c84ef077c13b427b83be09ea10dc1dd04350e761ae839c87330d741cc439586ba0e521cbc35d072d0f461af83d087a70d7c1e9442586c21092236c4e308d911be271846e896f138425b44b389c212ca258c4e1096112d627084b49cc70d7c731505f86ba417a80cc36120313e162718f84831b077c0c64f91867a3e423c4c0430f1141be09f906d8f721c363f5870c8e3b1c740cd506b898e409a834c10d1fee0daa3a6c7eb0e993d8e7b182609c333864304506784220c3a832c1530305418e304836b1c331ddc3f24cfd9c3233f2397cfc70e5d41862a686448f9714d43e5411782ba045a82fc0590a9e0e7282ec1df0cba195c13e505b818602fc014436b86a60daa82cc50d003a07d282bc6d509d539960ad8e64a0ab40ec2ee4ae595ca10b422384431a552b96572843b086e34b2572cd41089e3c0a4d1cae505de268a829c2ef05c625a2828c65b09a61a52572c9b905ce2b92211c361084538668288cf3089e3862828c43b086e33ba827c1b9063641360a48170a09710ec7825049889e10ec783504782ba02e40d850458376410e3e081710e331db438c5027838e409a820c14d0caa40fe2078494a07b19741884dc59b8a369466d84351b510dde01e8376a07716e42db851aa07306ec26484eaa06f02740c55035809a40ce01d805ea06334cc787842f1e1140be6a88f1308723d2a816c353006a042c7fb836a884717ec211502b82a2026c0c14e378db216643494e2389c618bc1c5847299fb33f471b84391c4540a65de8c6f08723112211c0f50845409e36a84eb1f5e0d22812c35f0aee146a7c5ccf71932059470747c980823e2a189c33b06251ce62b1807109fa08343e4875f0e710de61eb8378a04703ac2125021802a007402f501f8076045480ec01900bd406e02681f6a0331384271841ea02f15342a486c6a02b0844188426183b20982809c36101d6108a808c65d062537166e28ce1086233926e2c44b087237121a8c6db06a1403e1b084229347268c17189b88f1b00ec032473b8f1a1cea806c0af04650c5619d8314a0170cec32e8314a013054c0c45007a002400a802c5c50b82146a244c45709110d9e1a98366a007075c038820ea0031cc43774fff8d6a1aac3254ffd8d9619fa7bcc3570aca3de47fc4ffb867617b42f883109ff3075c03a820e8eef1ecc3bb47078f661c1a7fbc7790e131d7c3844ff58a12142c3344f678a9e3d9a35dc6bb0d6e1ad40f682d9035e09127f9c6bb0d6e07bc1224ff18db61a5a7f7c5af066e02bc1184fed8fe21fcc3eb4feb8d9e0d1a7f4c6d109d93f9e1a9852906d13f9629386750b093f8e39887249fc33f0436b86c69fbf0d7427284e307393f7603a820c8e8b1fb43a24fdb8a3618342d24fd981ea109a160c33505813f5e23c847f13a93ea61988fa89fab0d7402980c707393f4e23c847f13cd3f4603e83ce9f9f05540a883ce9f9b138c7b78029029e06c27e5c3310da23eb47db8fc98ec23f1e3fe873a9f8b1edc7e1c7f30e293f0632c86570a3507d60ed81f49ecf076c7b34fbf86720d427dec65b09a61a5a7ddc14b092d3ee62d785d49f6f16bc0f48232880f139406384069f6b01f41e94fb3838e3ea47d8c4ed1f5f1da43dec7bf0f793eb619a82e31f513eae36f86570c1a1a4a7d4c1c706953e9e32a814d06053e96270833b0cce1b1a0c6c5fb01ea09e20c5c18b033a06327cfc4fd1f3e16127d1c2ef05ce2b9a7d0c545008e0e02326c0810a1e1434284821b02ae00a2324c64d0d5a19227cfc7cd0fda1f0a0f2c1d3005e07927cec5610b013e6e0e98f99854607927cbc3690b0a3e563b987cf8fd21f3a700c1fd1c013e4e33a860a9f2318cc09882d49f1f074c0f247878f0e1fb43b74f8d8a5a00d4227836c9f170f941bc4f89887603840864f878a5e0a9c0f24f858c6604c42384f838376066c275871b0ffa1ed27bec10d0e0b1ca43e98704823b1e1c3f686ee822f196c2594069823a004408b406780d20034033458786be3df22c1c58709e6160a7c0c0e502253dfe2b085849efb15dc04283d081cf146c2e485ed0d8d039607380e503613d8e3a287ed0fc1101e2e384068d3713942e3840a86eb0d6c1ba46998d321aac34d47d583be0ab47b1479989ca101a3c6c7fd0fa91dee3f687868dc70d6c1bc428d8dc61dea002c00500060a347be478986b61e32398c7ed0e611df63be87888dd31ba43cc47cb87c60de2372c6e50f953df617e85e504c51d2637487488efb1b943be4f7b86b60dda7bcc3bb1eef1bac39b4f758f0e1fb43e6478d8a6e0de2375c6eb0f191d1e3a387338fd21cca7b9c0d51ee31eec37ec7db0df93dbe095812f00513db6096812900513dae32d815509653da605780d29ecf01640fb4f658ea61ff43f7434986620d22758ceb1085210f474a4eb19d2e10c47584f6381d217c413c4f61833e069c0c44e6382a205541e94d7d834206a40c442879afa0a1c7b042839cc60a0c14082951af10a0e73482831b290a1e1438d9f050639ba732c6b30d56085418a4d7d9cca0a6414082951af90a1e143829d1ae53d867b08e659cca0a341518d709ccb363c1448e649ec335fc72f82911d1d398e7318d8505123a1a7afc03f02353d76215843d1a85) (ReplayFast.packedGroup 6 0x3428a6c21106290b06093862103361d3c160471b8e36452e386813aa287450c0ac8274a293088418a5143831a450c13b514781fe06d40b851458ca21a02898d13102e1450e2fc84b2a2830fec3c9c7930f7544fe0528182a27b096c7d3513b84b60c0a3fdc1270ff544e60748274a26f04c4239507589d641d433f47fb8666188412d82c10ea31d443fd50778d9a41da89ac36106be12c2899c3bf2265420684080d2a2671aac35784b503521e62898c7170ead42e60a48653217205ca38ac4cb0e2944be0d484b4a25b0244895c6f50ef1449e0c59127031144a60529008a24f00ec02d8150a24b00ec08c46658cca085c18a512380763f7401451219dce348c2278ec8a23f00ec88ecfdd00bd0dd601e8374a2371c343b2834aa23316642ee50a18cb642821c4c389080943e60dd8483020243e481c5117807644560728118a22704040b751118f521eda887d0931f5144360de80d286930d240b9910b8e2e1da2884c0b101a1441e866836aa20b0844805430582920c12881c5af1f6e1cec2e94151829e0544014430586460c12880c155031143fe24a842d0cf543f62f79012a0f7156c83d50fb82a6402a87cd06d028943de35686b50d2d43d637a87d0a1e702942d1900903121a5c0a890f18cb2086c11250efa1ba3fe2876c65d0d2d43ae31586c6a1d316d41fd45f58bea1b1a873c5b5046143963b487bd09dd438e0188094a1c3013c0304fdb815e16bc7ed50ab865242aa86fc4cb0d9a13b286ec7bb0dfa3da2862c32921890c163298304a1b71b3c86cc34921af1a043e2c7e30ec5117e3e287a308bd43560e38fb0a1a742242e950d189de433e8368142a19b1cb43bc50cb9ee213ba864cfc70ded431e7b682d6a18b06e42658fb0a187199c25b50c18b2a146a847c5ad211d42fe1dc83f0a17b0d2485dd09301a11c767e1871ca1731a0485bc7190ff142d60a68655060942ce0a68496a16301340fa5077a0ee13b2857c5bd0bb90dce29a8372a15b048c0a150ab8d9e0d22854c1550969429e2a7839aa14b052c26290a38ca2125a850c3bf0969427e1e18086a13b0efc203509b877e057c33384b4a1330e1420245d7820205c22e8c5d70d42174284bc1bb09d942563698348a1271bfc3b450918daa0d227d8c6d51f620d22847c0b107f542363ec85d4a117168c05083f48fbf1dac3ef470b9f861c2a844d08309dd1c463888768a10f052c328903ea10b13b4841c7bd0fb942063c886f6a0ff0944033507d8b6a08ca83dc0d30e02175283cc4eb20ef1a0483ac7e30f6d419e7fc90479ee2034a818c09f030940563bb8720a01b0fd47f5c3ef077e136a7eec049009606c27b9cf731ff13f6e06885d30e031c043ef4fbb8b7610227d9c52d20c53eb62dd85dc9f370e142394f978ca23eea7c3c0b101a53de636684cb09d51d663ac87c0900b03d42fd827a8237003400c811a900719fc29386808e73075c39c48018a663f6a3ffc3531f2d1ff6572903086630cc47d947f38676419a3f8c4e1208d1fb603a8f7886f30d7c1bc47eb866e40323f4c33f20291f6e1988fea8f7f15947ee47b380663e1a3d7c52f1f351db636a8fac86970cc41a54231866e08c2105c1d70415083e0eb820e841b075c10643bb83863da21c0c35507010b0e19a82c284670cdc11942bf86ae0eea131c335057d08be19b822e83b30764131434786620d1a1a2c33106890d0e198834286d30d4c1b4436586a60d921b6c35306d910661ac841886ff0d541bf438386aa0e0a20bc359082d1c7e3b6871e8ed71db43b547598eda1d623a8c76d0ea11d0e3b687428e031db4380419b8f7e066a38bc7bf0e2d1e563df87948ebf1efc3d746ff8f7e1bfa388c7bf0e21002e3af800a8e5b1d7c39646f58ebe1bd2379c7b30de51e6e3d9879a8fb31f6c3ec47938fb61e4a3c2c7db0f091cfe3ed873e8f3f1fac3cf47a38fd61e8a3c1c7eb0f051f8e3f987f08f531fcc3d4479d8fe61e723e1c7fd0f851bb63fe86ec8f4f1ff43d347918ffa1e423a9c7fd0ea51f4e3e987e28f4b1f4c3d2475d8fa61d723adc7e90eb51bc63f486f08e471fb439146e18fda1b823cbc7ed0f2d1aa640086a88ff7201435447c790061aa23e2c7ff0d511f0e3fd86a889fb1f1427e47238f8613f2390c7c709f9066e390819a8e3f1c8c0cd471b8e3e066a376c71b0335002e376800a8dcf1b9c00546e18dc2002a38ac1bb09da1edc3f98715029205c43f886530cfe1ed43fe875305260c0a7ccc1d30a4e3e62839c0430dc50c0e1998302860b0ccc18243bd86ae0ef220dc35908353d762228f5c8f970d6c3e5411789c2045a82bc1c720ad40f619d903c86ef0d6c1bb435186720d4280dc1db20351f261ad87c8a04b0774812501186764042811c36120453fe60e28fe89f531b547d44ff38aca3fe2061c0c31fe53f3e1af8fce9fa30d7c7e84fd98bf63f627dac35f1f693e361a98f8ca0e314ac0f24fa786663e9a7d0c3551f413dae2698f6a848b0cfc122440b89ca102a257c4e1095d0dce1ad837287ab0d7c1ea43cf86be0f3a1e6c35f07991016272840488071394201440989ca1022169c33d05a50b5e19e82d685b30cf416c441f86c2107a18bc33b062d0c4619d8310861f0cec18741f783b607da0f9c1db03e507e60ed81f884eb077c13a427983be09e2213c361084d10861b0842083e3)) (q (ReplayFast.packedGroup 6 0x19de21985e3185a1e5c3f086050cee30a293bc2a924eb0624089527398b248ca626c0eb187d2fde27184e517ee417c6265271807649be026806498a7138c2728bfd20be314a936c0e904f548861488c04989f138c27285430a822fe482f8c4e98b349b46308c5924761ae4937927118ba10c49105271a476022435c81a5035a138461f8491244213240c48a4ca4df02241f65083a106174a62cd23b0112315c62c8c3b08620fb40d281ad09c22dc425f8189149549b68cc8c5518c248ec62e926d0852317a936c49109c2138c5c18c5f08ae4974624526b82d62ec28fac52503c930b624891f4981717c407482ad04f51f56616828917de307c60582c50fa949a61ee9236a4731f240d281ad09c21e2491c52678bd21062932c0e9224946de0208535236d498e35886bf0c86498627183b50919497e83784ea9fbf013c7ef525d89c6139492e43e989c21a3c1f484d687cf0f9c3c4525d809e0ec41cb525b87c6496629a9072a4af1444213525589c2296425f8b8aa4a713842729251810a15dc1ea524f8be209ea926c66b09b5492e27184e1247925d64ba84bf099627c2873c0b721cd49261d99230a48f06ec922d24109d92e5636985ad03862e541a552438da23fe4920d0830ba942360488ba98de21b9a5cbc6d306892e5684687668f8b1f1433f4b91972e2e441b18ba909c613945c981fd172a013482f803b247f0edc03252338d621afc3214b9197222ea45cb8ba5088a00d4919852306d61de43968b9b172647e615091f8972f2e5c5d440eb89c61384075523b8bde406291cc18309b12e5e919852309c6138491c8b99247609fc5c98037247e2e4415782a917562e5c2f29063086e2e8c075c0eb084148fe5cd8b93006e48fc1558bab089e0dac3bc872d0f5d48fe07b863f056d48ee5c98037172648e45cc8b9b2466148c27184e124762e44150863f1756113c83185e30bca2e8c5cb923d86c23f6291dd23917322e6c919852300762e4c31f8bab02320a8c0758ba30bc610dc831523984022e4a5cfcb9f20be2e5291bc4e109ca48d62b583cca467138c272839f07462e7c918c04f072d1a0e3668682a45f2964916c4bd14a948ae333815f062945b61948323135d4366367865121b1429e02c90a692eb45b44ba52298dba192a8f4c07323d11c0e086841b0f2e1c0a913c2c504e9489636e86430d7a1772910c40d09724882911c65b095d4886257921f89222dc27bec2a102ca3df47c7521d8ad60f4290dc62708d948660e987b2a42f1b742ee521580e60242909c4d702aa137a908c155096d483e313848ca41b0a44682520b80e60afe2b082be9f130a947c981650fca1c1c7c45209858a07da903c65d0d25481616282788c33186434952038106021418a516f8c6645ba900c04f07391d6e3ad8726a3ff08540ad830ea3ef038c14481d923ee3e3a8fec03305fa037c10787350e621d2439281d909ea3e3a8fdc53123f300dc7c751f78e8a1c921a4c1b9069147d607185e9083547ce34791f18a66186a8e5c531006e472a8d1c5630b092b9e29991a295c318541594a1b94362b9c18d8ae0a3df0b6c15951cd86462c22612c1fb18493ed601c91cc9f2710ec2f18f9287c30f847da51ed8072036403051eb867e0ce412b51e989220ef28f3c1390215479605082568ee301cc15f46e585fa000a2aec7710dca15728f1c5ef201d47862f7851aa3bf144410d499f935e0b8c4cf51dd8a1216925f8d18f17e11cee89f873b0fd5476e3bb836880f701ec10d51d980e202428ebc577010a086a8eac565057d474e285827ca37b148414991bca3a310643bfc6e90efd46f62f291bc8f371e6c39551cf801a07c27dac56b1f6947360308017014d472e1b691950ef1472639586f30129471e23091c5809e0e6a8e1c0750aca0ef28e0c073012946fe18d8329164146f622386088f9314dc3e451bb87be029a8dcc6b30d8219128dbc3e70dc546d607a85fb04f946ce2b585a4a363010437146078e521f4c303457f8f9e15fa001c0010006083c3a381d8a35f1cac3798090a35b17c413b4aa986362aa28d5c071012946a617e91a78ac6400a8d2c6f10e4d3d7e0c08f5ea34717bc347861a940b281c502831d1429468629b8376a33f1184809519d8bd2038c20c519b81d604628ccc537232f0ed41bb47e78c121f9c8cac72d1f1d464e1718ab0a32317bc811518f867a0cfc8c6c04d03e144fe2d785d286670ccc32987c2960706840d4913e95432c0c555831d15412c0e19083271605462e36990bd838642f22fac5f90be946263298680a1d302dc8745141838a02c48a084eea30f027c0e48188a30b057c33384b2a0eb1b3483a40b9817202ec0145183a1260d2a8c0c1490ca60c0a8bfc5a30d2d45f636684bd09d945ee36a9178a21307148845179838a13ba8bbc621024e0b0a8bac53106d542e619190b884cf3db4014826705a945ce1358312a2e316b42e94c7d82d205ac63e516f826211d2868c1c121a145b625e8978a0ef194483b516b8382050a8b4c14f030503be07980ef0361459e2ad83aaa2cb2774265896ea2c71b4487c5161837e0c9c36782eb068d457e19d8153036145760a98314878b05541e284b4a2b7171c0638408a13f030484f515980860462848c1c72121455e32a90b2a2ab054c8085153838a131c8775151836e1324877514f9ee2) (ReplayFast.packedGroup 6 0x3f7c20b810b0441105e7ef841687cf138c2728b908217000c2a083e9052a30aa001c5410a8614ec0018bf7021614f41f38bed076a00f493744f1887618221f3c4e309ca0ebc1ca410b8a82150c2aa83e7089e10e40858c5287cf0f9c2a0854300062fdc278863f18a513c62aa803509e213e427b45558a82150c0018bf707ce13c427c8bb707d203ac31f80370ce2314c21b84f78aaa418a001c6bf08ee1ac40018642882f2fb40269208800715042a18003021748ec338400397a6138c20b800308fe2b4a001c41700062f4c1f385410a8613e429d925d17da406c0269209057630241f480e304c21d2c383810b011e2edc5cf8789206a027c034410b8066042a20bc00317a60f9c2a0854309e20abc1f4841701c200cc92e803d17da30ac0268f7d00be03645cf43e18d861ac42ee40038a7a0e9c5e983e70a82150c27884f909ee13845f28c4f17d22edc00183e9055e1c8401b8ad507c2154c25e857f0ee52fa627884f917d12f965f28be981c200d4816836b0ede1e5c23f841897cb023c5db8b9f055e2f8e0c0806897a715042a18bd318a648ec5f18671085614f25e9c5410a8610b42238bd30ce12f8e2a08543247619c42178429011e313c3e48b9e97a703ac5db4b919812417c5f1467189c613945fa905f18950f9e2a18541044208041f443e189e20da2110c4e309ca307482f8be480072e441f3808f18ca14ec2a1854107d2314c5cf80031fbe2fb2001cc6509c6139482f82210a82302414884e107c219c427c84f7180201d461582fd041e000c39887250f5d2e7e27184e5173d2e465db82a901d2023c3758b9122b22e72375c2a901d200fc08c43e989c6139437543e7976e023c63284e101d62fa45ec8b9307c20f9c1f48bd3179e2f74291843106ca1dbc3cb8c2d178a2edc605808f17261ae40d6914897df036402f4be9976e023c5f48ba107ce30f25f4cbb7011e31945c881fd17822fca5e8c431243d2f0606c9034977f0b1413b4bb589c213941ed8fd0971f0e941d18c4096db0a347d047d5838a3dca339c711068d023e0478bd68c0b19cc302472189c613942a185410e41106e37a91d8811f023c929841b0f0f0224112441b805e319429287d50ef2106c3c347d589c2023c272856b07aa007c035800f24d200bc63286f50e5a02548fa827f02c6044c9358bba8f0f138404784e50ad60f5400f806b001e48dc1ec926918ca2ecc62187870de61cac8fa827f02311e1e017809502d630a2393c36d0dd344ac04a408f8faa023c3748c6718aa1584039878718ca147c3938bd718d23e6461747d5811e2edc3748c6718ca147c3c38c5500e6158439387d517ad1c9e270872b0e4e1bcc5b647d598ca319c62a85610faa02245c783ee975f00ec80e81188fab147c27084d909ae058c33587d50fa216125c7cc6720e209fc632851f0f0e074c62a856100e60d5c91c853700d2058c26a80950faa186c37787d10bbe16042a9872296db1f3c04a858502c649323c3c02f17ad1c86628905f17f51ba60478bb724b6319437487870e42148c5e7478780622f3a390c08f176e1ba43c3877918ca1bd45b6925b01d6087c3904b6d89c21a3c26d8163012a01cc5e947878dd2496c632841b179d1ba6374925b01d631942708525005e1e1c34784db02c61f543bc841b1876301c6148073051202548d291f488370da41d183a71892106c62f47d5805e1bd4396809523ea01cc10081fd0fa91e1e0178c650a4a496c3c38c5b188a01cc5b687790dea024406581fd206a2ff23c3c02f18ca1494374878716da1de439691f5054648823c3cc650a4a074c374925b187630fc29e8c0706ae17a414891f50e4a1c8c2b2821f17fd1ba692d8c650d7206b492580e90dd2087c18a872103a6149401787870e4a1cac3bb8b6d1876311461f853d17fe0d5c2f185650e452db635884e30d7e0da4321878b873e12323c3d1f50f0e08040fe827f184e489c5fe4787a3ea08040fe827f054609d460c82c517d11c8627184e5179e2f845ec8bd317820d4c29180310bc610dc1b681d70aca1dbc39186eb8a8615045df905f17a11ba62f882ad23e519de0e386d506963ebc82b453fa2560da2047c08f176d105e27184e50a8615045d7905f1769023e62c926318c23164632927301d6105c1a985230062023c29f8c5718b610c42f1836d0ede19c439181d317a519c627184e50a8615045f7905f188d14fe63285230a7e00c421891e90f0e0db229fc0eb18b9023e0758c5d18b214fc62d8c6124e6105c0188c650a4610c41b687750fa613ec04784bd0c09106e27184e52491023e018852308620db43ba87d30ef21bd43b7879701121384272841b0012037404783ed16d914fe6308c5924e6105c0188c650a4610c41b6876f0f2e13ec04486b1034a06b435f8491185a106c06e853f182a00ec93b8644811f11dc01d86050c1219c413f811302c6023c336c0b1038a432c069453f89f631646309273082e10c40188c650a460db43b787970922106c06e87750fa602240d281ad0076182413f9274882f105c61d453d89c613942a1854117d6417c61c4417988a03ac61f8c650a422e3c23b8677180e2f3c0e984170aca2ffc0fe820117d6306c22fc04d058a08d40f84417886612442f1852106ae47a43c586eb0fa61ba43908605082e106c29e853f0a8219b4338812508bd))) (q (q (ReplayFast.packedGroup 6 0x5c26d9c2a7089e472a38ac6cd0e2935de02a81f699bb36cc66e82931aed3ec640282d89f33012c23a4f93899e1a427c4c05903e93df66178b469ee734c45f58d529ed7003c00b80649ec718fc29c4f3d809a012c16c4f1f890e434273dc3a11b61025e0e380969c4b41bc2774d3781d209e2617d0571f5e30ba04bc6d521ca30ba049c47709dd000604b80010125340e0a9831298d7090c2e44c6781da09e2630c1c90305316e01a844f0bca3eca62cc04f0731315e08680090129314e2f491f698a30a2c8fe47ff8a521ffa603c487180d14f625d853c8c0b149c3024c4f854a3e4a625c02f1ef9311e2938f88988712f483b473b8b5e1cea38ac3210e2920fe0dd883e973307145cc457f897e15fa27cc29309f131062948f7e987f07147d84c3b8986421a61cc3371f6d30ae2988c2a986b0c8c8c043c589a20f12619c1b9215530c60dd90de8f7f133c85041d783ae1efa617c6d5068930b62708f6a985700dc1b44c298a82150c7124c27984e30a4451831b10c130a618e8329109d309e44a88c906462142612c0710ac60832611c1c9224d30761e180c10809306e01d853707623dea60cc04f07661e32608c633226d303e108922a8f2713b43c983fc981305542594c0785ce45aa5ffc6bd0d6e17f481d43978cbe2ffa02bc057072d30060d3819f03092ffe0aa841d09a212ca5fec56f07a92fee268842497ef151c1cc43f981620fe25facbf516c6120c4e84bf58902121c4f34bed97da341c1448ce297db0a841458d7a8177072405d81b097d711242278d4e97d30e8c6d84be59e3e0e8c7a04bdb97b60a3c1538e7e97b7483469f4bd997b20a441478d3697b3340c1538e7a97a72fc40fe8c24979717d413d4bb583b60d742a78fc0907f12fc275483d907a20fc28d4ba5974a2ed455880ff137d2ed6082810113212e964b68a07020628d2507c3190636283a5d1c577010a135426983d2973f34ec6dd82a71e792e762df851a973302bc8a78ff886631b541984b91816216b41fe4b8f8dae190a3d9c1cb1f7d1d2e2d692428c1310bc22384450c1231122bfc14b082d14f623c9041222213a2244c1bb02e1105e0dd817287c31dac7d440dd8afe037462f424d8922293206ed23b18ba105c3a583e70afe037424484570a7a0d8c35884e30d7e2edc00187b307c60f845c286d10c960b6c1988bd71686093417b8ad28f672edc00184170912138c0d281ad174e06145298165186914f691c8c6089130f9c20b853d0852115c25c84e3034a06b42448a53030a1d2e07b808f1741122625f84888a7b48ec62e441781ba48ec20b83e70f9214f2338c537236114f65da8c610a7a31742488c548a7b3174244c4e309c2115c2148b82882f15fc62f40dd81ba15fc1f3837b076e2edc9388bf281bb14f42bf83e7171e2fcc33884170e96492c2f8848901ba03845ec820118460b143d2c2ab04f1122692580030a4600d41b587750f4a0f9c81687b30542122461847b389122f623a5c3e70afe105c338853d00062e3c291803506d61dd43d2874b205a2e4400183e7051e2e623a5c0dd0e961eca5ccd23b0912303a5c8c3e70afe105c29e8003171e148c01a836b0ede1e5c5e280df24762e4220bc671000614f4291857f07ce2e3c20b8c1101be40b41478bda882f19c429e80030afe0f9c5c78523249631ac5ed80e1082e40b25c8c28f17b2115c93347b381c2037c607478b81be0a3c816474b89c613842f784268ce32fcc2bf83e706f6138c27086710bde109c0088721809a48fa338c57f0ce231ac070853d17e600d400185230afe042c5d28bdb1efa30ca338c0030afe0f9c5c7837b076e138c23f8b5c8a7b14f4304d23b187d14f629e83e70afe310422b8003171e138c5ae83e706f60eda29ec08f0a7a2e722bfc57f0ce21824047863f0a7a2e62304c57f000614f43048525006648ec8cc8c3f18522e740708f7c8ce30804304d199179d15fe1f38523074614f42bf860904022f345c9808f005a059400180e1052e41a2304c63f179614f45cc808f005a148c001857f01c23df460c457f8a7a0f9c1d1852324762e8c047802d00060dac3bc872d011e148c91d8bd923f230c22aac555178a0a846024555851e0a2c5e6453d97e6042e01c810a89fb464c54e44f981be17947b191bc89ef074c3d98fe30f7d093615382a1186e0a3c14d827f09ee2fac60d8c07058a17c413c8011049913de14d82a1183214dc147827f181a17c430d8bf304fe06b402682c504ee44140f8424d809a0b1402f81f1049a0be220bc2a11865000e001923b09ee105c222843918d618fc1008c22882f000c91d84f7082e30fc2178c410c7e080460d400389ee14940e9841707ce0d5400184e309c2139427c8beb188a0a9c21d8c3f06c23f642109019180e037400f80190a16177c28883d51876406c15d81f504c21d2427e82350aca2ffa27cc4f70066149420b80f707ce138c270844f074640a45fe83611fb2108480c8c1501ba006428585df051e13e413082bb03ed13e68ed874a89ef105c27b8bcf089e2f8227bc4f724762f6227bc41708722f3a20bc4170a06406429b8c5d087631a220bd19718be111c2178c5d247631a21f4c4e30f150f9e62484e509c6417c5f9422181c210bc8f3410b809a2fba001c53b0a8615040018fdf07d2042c1f382891855042e29d85430a82) (ReplayFast.packedGroup 6 0x8046b24d8b9c063af40fe8d8aa5db0954976530d8022006403252ed8d6e1abc98692eca62f49ec112531596722c6418d8a4e879b15bc1e64eeb83fa330a6cece131b3a07f47755267a4ce3e12777d3151dde0e9477e5315874e0e8478d53138026006c0324d5383fa354a799cdb91c5607f4799530da61a1af496d5311870a3042772c7fd15ca11142158d469c1b3b9470681fd1b2d4c3e51a84bf16894c3630a85a304a21adc3578695097211dc2bc82db0b4e4bc633b89bb25e22ce2984ce0b26123652985c03d0f95482601d9208a61307f476c53078a6a0dda982c1430e220d0a981c54707fe3162980c04d25c92db65b6876ea5ff4bcc0b28cee9e9b29cc53c831b13fd354e7a684391aa5392e7258ec309ee347297ec15b06294be621b844f25f24bee0fe8d44a093412478b52e3a5f24b8c67452f9886e113c6704e159dda38540fe8d9ea5ef381c6c881fd1d9933be66d8cef03fa34c297acda31c2e07f477e52f3992232140fe8cb6a1073d646ea81fd1c89387670e8da903fa3c4266ec6d121063372978c1c121094bbe2a481f2a10f421c4f2847913d5421e2419086a10b1b4484285d28fbf1f7c96452ed8c2a1a4a635c54918d54bae84a87df8fbe4b1a8eac07523a93d2e21784411e95350e223843f085a350a08bc1172439441e2248fb2a19b07341a84dd9a3f614c401b91069a2b14b46ec4d119a22346c21b8d14985747ec8668c2aa58b0ae496282b2a5d30ae416282b69baf14a42918dd6a5cf149429585311e294b962a481f49d6f152411e81f49d3b178c7d9443b8876113c21c8eb688773a7421d8e94a5c710e46e352e1822a0ada96fc9b909062c9a968c31b25a149163689244a5bb2c9417789c8a5b718545c751f98a56147c6e5461183be18425fbcbf723f2006421252d9806a113c7d9529b8bf64a6a96bc43723954b5635b86af0d2d49063689240a5a712fc5b852d182920d22967ca4b090625ba361c6c50d8649e60778420a3f31af42a391f924f13f4636286c31fa14b366a184371a5d4b2e0a584bf09114b26369834aa58f1b4c2e950e5a1ca3ea2962c0e90229434e36890d2a58706d488952c1834e021a95fc1c70daa13bc7d79090a57b1b4c2e752bb8d5e1af495cc6150c894ade30a8646a56b0efc20252b38da6173c3ef9094a56302841f752af842245720b8c653029205c23acc6510296131424a417182e21a02182cc310eb20c12956c903129d2c361938b0ca5571adc35784d522fd175e26685d69207240c48283231275497e92f83049c47388c28d52a9863e0c8451e52a78072029a481c31d0652240a952c2a11a7d4a8e2b385a49cbf343c72f828f1afd4a860e384eea53f168c7f84b0d86422c3294ec59f0a354a363f1867a8c234a3401441918d6e18442cc819120754a6e07a8424a4d309949348312a5331adc3578692a52f20147c2435586aa15847cf5295802600840535293821e060a948c31504f54a3e13291fea51b1b1436180ed20c54a2e10a8086a51312fc59b528794a24a1618e8a2484c704841314a23863a288a941c54707394a062f88278a4ff02f4202527d838e06ec0e0896ca4f715c410d4b5f897e13245af52798a8e0e5293bc4ff24ed28ee5a98a3b06462c32308c6111c6d479e8fb91e6945b0c6419283271459389e2a18e26a4ef14042e4527595ba0ca4509527393ea0ca453440798ade0f4203bc07900ee06c2935c00d001e0322934c1a705a9499e09891f305b1498e00f81149f6f040426686cd09063eda92fcf652311494e25e8ac89f0712fc0a58f82a49b012c0995249876a0faa681c26d1a05480690083b6a2ef07a48bb52278d9a489a921c50b0a22172209fc1b5068e1d943b4870d0e2e04fa91fc2d505a604b40fa52398d9a03fc2658fb6a4431adc35e827124420b6285bc4cd216d48de0909038a44f07042418103098e497a836d06d09d548860d38316a43f076c0ef82d29f6f06d427587b90f6e1c347e1813f9f6e04fa898cc35064605248984b9d8b862e72906c4c9020213a4836813ca4131b1436180e5022947f601f8114a3f311c4236812f073147de1b0835d08d947ce0ef83610bf6146a8f4c36307dd41be1528dce9af70a4c6bd503989060704080906f2071479e7b78472a3b705542125043890206ec2649042a19711cc865846ca37b403c25b4f199e663be41d18f18980f048460351b1820604044fa50b78cfe05c685b8170a32f3aac74f83a31d25464e26990a897532ea404a470b8e1604ea821d04309d1460600f80190191453e1328f90a29304c416c4127824e117289bd149226e284a8a4c0ff02022b5a89bc10314ad411682284eca2570bd43224bdb97b6370466f82931af11a0e3f18682a24f1b448554751866a18843a89176a20b1b3426384eaa1bf103c22e4be997d236f2617c4cb065230ba865c12b08492f965f28f0097d32fa46d150ab8242434225ac1a705b112be25a84af02b2403a850c6d109dd337636884e697b32f6466e508788fe2e121b6c03706d941de0728132a0d31b1436186bd05b20c1c0d84673837e03fc19286730281418e07881b0a0af1b4478f502d82be055c212502982620b5a030c01900c1406624391789fbf0ca43ed4fd98f521d8a7e8c0ef0849186607f813a83231adc3578618828b048409d4141828a06440a04fb7832a)) (q (ReplayFast.packedGroup 6 0x499e1c5863324cd4fa629993e78bde186a9f2cd4d19c60a4468353e38b42164428d53e1a26e25dc082899aa4bf295c5a38c2f17192c8e36b864a8937126c26d4a5f8d9a132c92f4a3b8c2e14e2515ca3b14be28ac1948b2294bf0c6c52f53dfa0c603d47c24dc39b4e370c21c8ce2a7bb04ac9c453db8bde10929ecc6bd0d5e192a1e5c0c107954b9e9738dd71b5a147c6d553d78c1a184c28d4d118dbe3442890c9c7064226ba667d121199e34742218d26999f11142238ece961f0cac5874cc99a6610fc6974cc79992331c21b8ccea7ab02141f753d380620da29e8c39d0a120f529e7c62905b14f3601a8368937f44a44df43cb87961e629e5c3dd23654f263479394a78f16ec94153c58dae1a4c35a8b8ea78706ec25f84eca2cf42843dc878322cd42262ad86d1090e42228a4c67b1fdb3fb42e750638c66452273cce791b5d417e831905e9cdf4d4c2124d0d9a1a0a3c1508e6e9a1b349c1448d0ca127424c06753c185ca1f7a9dfc149064605ca9dec5010a22186a510c169140b281451692a914414eee052818894d307a453453b98daa446a9d9c3e520e546a68d482890e621c9483850eb8a221092625c4e321d51c0e2fa827c89eb140c2d240d581c2312c15084f50e05033e067819301a91c7e19a81210e3d1e760d3831288a713ac229879d0f6d462e367814b098a0d228bfc0b1231542060e180b121022e4289cc4ed2222125a894d3b304a223d48948971036e44e436f912912e2132c4f384b9097e278c4ea865b22fd4ede32e8ff0a25344a49d9c25313c94ec627f91cf8a16186a894c9d5225212e49d981c522733fe486e8247130944a69da82f5134e4d0c4cb93b113ce072c12380a5225226140c4818b136607a40a791390642096c08c91cf1bd54ed636f87b2a7271b7c9c953b384a223d29d8c1cb0db6091c87989d4a75f07a405785af0fd6432406953ad85ee18543244d1185ea18a4325443b887634429d5d29b22dd4ea61da8374a74f22bc4558028a23705040df911a84c3038c13053a58ad60f4a83bd07703614e8e0ee8224a7430fb499783f49fcf4a6c8c882b29cf34d5c73c828f1a6534562918d148a7f00c47f3408d806214fc0464cc98856110c66451a5805e3e3c8d2808ca73f145428385a4a6d3144c28285a4a0c73e147b34c7198223e248144c6d867a04a48318c138c520b525fcc15103052fce016816501292f761918b049783292c2658b748007000c5ee4ba78cea3e7a001cc65000607f40198ba717f12eee00b9368800731940fe80dd17e631c46098ba700060a9c3f34ba79776023c5e08ba6982717942f18c13249631b29cec53523654e6e1ed80418082029a83ac4cb037641d27d7d33d1f5e4b223d4c4c120811a7e34f869d081e117424a87a18f521e829ccc33f0b8a1b1a9cbc1c9013a06220acc15d02b14d8e01c9362a72b14cc2d2539385ea1eca604c5ed0bde30229c8c15f0cce0c4a7cdc62709163e6a9c7d375076d4e362e1838f08114e2e1ee933682b3056401450d7a1ae0d1a99bd3370a354e263138470a70f1abc321512f8806101435b912ea70b027c1f650c382be430a9c1c65f0cc6146a9c0c0bd08114dfe0218f7aa6fb1af41ff8474a6f7004c0128114a4c7003c9315379846a3e229bbc2491f114dd601e86e2a38f0ecc8e35373805e1eba9b8c5bb242d4dbe36e936d8c4e190a9b0c04f26c14dae00c81149eff1f347bf5369801e017a7dac0d91f694d9e9868114a6cb013c8f6536380fa00a29b0c3b100c9388e1ad836f1c454d7e1ec86e284c317a4130532789aa4c9a1dec56107794d76306861317394d6619e86290d8d43062c590c080b301649ac535b8c4e19129abd357054e0a44680424d82ce09329acc54f073111ce3178472a6af336c1498d74a6ab17d413b47e78a5e1f9a9a9c5f70be61b1a9a8c449089e33927b2cf650cfd17ae2f685eb0d8d4d3e087811120b541f605b907ca69b0ca4965534b8b6a07a43f553498da643960e390e4a68f1894311851a8e230bbc388529d8b1e4a729a2c37b22b54d0e36f82f70f654d0631383851f3606bc20451838386460c0694711a2d61c447d45089a1123ee299fc65b0cae1ad42458b8f0c26432c1c58fc0a67b1b448bc533b8dae1a4299cc38522b54cde01083d2a66b18345c753338c4e11ca998c329069119ce1758672a65f15ac1ea532d8a961b1a58acaa116294cae1f883ed0a6a3dea69ac321064e2c2258acb2f06322c52382cd351a79041e38281069e0f3c4421a8f06a65317bc20f439b8be209f2031c0630092013c2044053872a0e6c0298798a64f168c34c5325834206a404e8c612526044405c53238d6e1aac2ee4fb1826230447c28f891f614c8630a8698a63f1e543a040dd81ba3192923c6d1248d4c769098c6109bd34d669483a31a694c661ae9318a2e702148eb917300512c1e5198b0706462d0252fc31d14bd090e1219300a6371b443668b52a5fb113c6ec52ed8ab61742627c527189d311e0168c46a483085497e4c6b8ae231aa6ebc5311bad340e3308d02a327196c8c950298c6640a27c4c54f1f110f1633183c4a2070cdc88150f389aa43ca7ccc04f1f313aee92090a09c033aec7008d88a5774bb495d4d63a63608040ff8d62a637372c0fd8e3aa633151c28d4eab9d5637fc0fe8d849f2b3e541b24ebd83fe) (ReplayFast.packedGroup 6 0x3f2e26581bb01ee077417b88691fbe1da438b887d269a219c91588709ee3077c0ee903c9e8f13344374f3b814209244364f2f8b820912782c1c1090613ba414c8290c9218a417c4ee5836a30d4265875722621ef409c88ba9cff1ad4356940f06250eee1dd917a9c4b09bc18b4d4d802a1b7482a4ae58c6a18ec36348db889610e4759488d8d7a4e1a3fec6250aa11ea646d888d10de3f2c45b402795ca1ff43d4802695530c9c52848cb9e5e17a473f486b86462ae2423ccab1dae059c68f484383be07743338316907706e40db881a9073132c3404831896e12c432d84de905b20b4193832514b120b656c8329141903560b280d4905702c48c1424f88ea123200ac82b049e0052415c251204114160e28fda849f093c282835c90531b74321435d8daa4392093c621024d093e81088cb049e20b4171886a849f21ac31488cb05b614141ae882905d2093c415905911ae0d7c41d8847155220c2414c8cb0a0a20e442186d5038e16b485087b50f763f1c3ec85d503fe41f44144aa9863a41aa0e6c6df039a3efa516d35b091a1922465d02104a2232a46bc6d72571232e1778014918f067c7df43bb9ee20eea461c62905ad22ee36684ea91731ad434a48b3837e4b22093c40f024d22be0e08e249053092441448a7838a411a3e2c7c51865225e13282b09113156c7dc487d86464132435c2510029214e0ce8314907b02940c54835a51a1eda3eec2df22ed1f5e2178f04885310a469545178652462a071c5e901c5144e10282248a1b1b4c2ea45058fba11dca0388d70a2e1414289850d0fad207e1949147221645823eec47927fe20ea3ebc48310791e7632886cf0cfd083e0398565041d1d1e0d686c68e3b0abc08c41d98c520b4a071c0e305fa07643a38ff28d3f054c18745bb85460a846a64361955228b21afc26505a60b4435a879c86b71ad4355864681a31b5c95b409f837e0bbc96440279a9a10e47a340238d6a1a4a00ec1a70232318200ac0d106c2232ca0b886b066e009c00e802306b600541af835d116602dc9d387dd103e027c42981bb282a16ec1f788bb0112506445c871d1069027e3eb802306b6135404f93a08b77207c2dd87b50d3d207e1b088cb003a0054013802301a20d749d387d711860d6c25c84bf2742027c429469f906a11fc091801d002a009c01193a70fba0d8446587d7118613ac34f88b88b77007400a8027004603441ae93a70fba505c43588b3016e0cdc2dd86ec8fbb0d8446587d7118603440a3814b10a613548c347d7899e488a1aec35d06be49fa2ddc12310690346a0b825706c2232c013801d00460d6c00a835f274e165c1f7881f06c2232c00e8015004e008c9d387d709aa214c0db84b91172505c43580af011216ec45980d10dee1bf47e387bb269613a444486290fb91f5e1b088cb003a00540138023274e165ca0d47a988ee3b9222ec0af038a03421b0c3612086214c25c84bd08b90d863668361103e071427687bb0dfa505c7b4886a86c30d842bc8027003a008c1ad801506be1ea41f793a68f53410c04e885286c322e4821885306c244d446184bd28121b34a02941710d60cdc3d487c70f861ef43af87ef09da139c33d818f085a12523d4d04310a60d8489a88c3097a1f5c46386cd280a18743ee84e70f6a1edc3d387e30cf617fc301940110fa229c3d493f711750d8645794090fae231c366904310a65014a0b886b066e0d741b084b909a2230c45c8f3b0cf617fc301887d21fe1ee43da870d0f4e1f0c3d488bb22de4fdc44490b710691ea636e94170c421ea4444889705e609949fd50ff897250143668f3b0cf622e41ad836109ce110c2168ef69e7722e425c94090d9a5014a0b886b066e1fdc3f787bd0f86139c30e87dd88ee11e48fb88ba8faf22bc79d84b9282e21ac2d786cd2086214ca0284d1118622e42e9908519ba1f743eb818f0ebe1f8c87f4f3b8b96410c429866b226a230c25e941f06b60d7c79d938526d150862d79084a83f505c43585af103e50760e29084a8370d6c1af83eaa8330d741b0916f1112048441a540586be0d843299404a813505c435835d06be169c2da84031165410e26581bb0d9a0d7c1b088b92832430c44b81490646410c45d847909d61edc7e19408a0870d841af90c3112e052431391f7106a122c0809043114d506645c81bb06ba0d844619111117645bc313888923ee20d409084772419444626581bb0d9a11e461d911109d516ee1ae835f0b75505e1249020a82b15e42cb88c70b5a4212a09c123282311fc86851139ee23fe238ec71d2225503e0ce8fbea81b072c1a8522386be0d84911540b8b5a434aa04c5d71069501e31391f6a16f301c453445da26a230a209c1050c0642da092c12508261172a02c8970ca2430c4615403834e067c0c34f499e9210e46a75401873e007400a8064a26b055489a45bb8b76100a864d1092192439a9ffc47f27fe189c46b53ff88ee11fc8fb88d68d37031c34d53fd88fe1c429fdc62905a6418491f53f98bee107a9fbc48b26dd2aa61948a04945b28145168aa8a29f0bcc8a753f58cb610929f9c6c7094e39ba344c68d0d121b1a9f8c3dd0f314fbe30b8648a517056c94553ed9df23cdc2278d38a7d70c748c453578a96189c8e24e79a6ae39e2341c4cb1fbe0ca43418762a3c30d741c591e12711159e2b385690d8d)))) (q (q (q (ReplayFast.packedGroup 6 0x5bc82688c903be0774187815310c20c9425a889304460ee400d81e91086076c0b98d5718fe00140b588d909ba21d20b9c1df03b61ebc002802f191505be0ef81dd061e054c0a384b5209a006c0b9834503d205bc42882e3041e126411181df03ba0c4435b830f02a6413442886cf07720c9c425884303521304279801b0b620d2c3b08fc720fa1e6442b45b183862b8440744f383be076c0ee8df51bca359470186e50ac601d433a8c511c8a0abc67b44999086126442e420fa09a077c0ee830f02a605cc25a834502de2144171801b108621740f481470622193c17d8225041e0ee424cc4bd0eda3f64851420f90a20c9c42581df03b607741078c7f191632246498b97191a159403a87350e6231443a4872518ea0abc64e80050f5d083e4288327003621740ef81db03ba083c3d6802f192237846f78071200613cc2d88c53234a12643f587430f61324601781db03ba3fcc03984c11bca1c7c6ef91c923f51306260885c8f5b076c0ee8d551fe6357a107c85d03b61cdc379820f0e3e1eb42608d648f5b00bc46c8854841f1cc439287370de6076c10791fb23ea387a107c1db03ba35541078d5c8e3f004c3e5420f806246aa0b7c01b209a077c0ee830f02a605cc25a834503d20c44327884305f6076c194832b117e13140b7871f044a083c3d68c911aaa357c63f8ff311561cdc1f186f31aba00c446c4c918656077c0ed81dd1932322c6448c93172e159403a873118a21c9463a91fb24b6324264cc3290656006c01788ab0b36236446286f30b5e1b2c39591f50f5e45225cbc1db03ba32247f98c9291b3006c11381db03ba166c12b80cb23b202440398de08f5b005428c85070a2a143c9c5420f83ba0ca442188bf098a0cac00d81df061e054c25a834503d20bec0ed8de51aca3264038802f10ea1c9439587310de6083c8018f970b621eb439f87eb012121d60ed8d65193247d4720471f84461b9642182fb03be141c0ed81dd1ace37dc6f38e430dca38a42b280751fe631443988cfb0e4a4ecc8fd8e2082df210c8268329117e131419584b503be07741878153068a15e433a82250e3205bc41d80a111551c6642182fb0a32077c01281db03ba35546ed8de51bd214ac3e48ddf006e314c2128de282df076c0b78d608dcb005428c85070a2a143c372416f802a158c0ee8579044a022442182fb0a32077c283851503b6143c295816f1bea37e43e48ded23f61c943988ff31bde1b961ef933682df210c82688bf03be077418781470622193c17d801b0bd212543d8871902de3144059871f106517a62f486e518a50d164438329109905ce826801b068a07a40b9434583be077418781530622193c25a8843110e223c1a2884c82e7076c25a904d02e609fc16f82f91bf50d160dc84c523161cbc86d4173a09a0bec42181df03ba0c3c0a981db1bba051c00d817310a2217436782e3068a1da43b0875f1f8e41f426087ed21451306260885882e7076c6ad81dd1bba077c188864f05f641340b98e1310ea383c46c88ab07ba0f8c7048e071fe63f8c8fd48d98372436a43ac84310e905ce421817310eb133426288d882e7413442181df03ba0c3c2bc82250112051c0b988bf0d9e4cc20b9c1db1c1e413442181df03ba0c3c0a98579044a21d4044814702e620ec570c0a109b921d6044918b03ba077c18781a906221adc00d87131f8e1e9c83e8f9711620ee43cc44b583be076c0ee8311061e1ad425a48739fda4512438c0a50f0f072c880472f8af21e1a101c1e918721cbc101486f9ac63802436d34303be0bdc9bd82b090d30bcc0ef81db03b1219e16d81df15c1219664a8eeb190d218e26488b69093206c40b831b101d209e0e39084903f207c42e84bb10b1207e25f84c911b1006e00d824920d51fe60e192c88fb706bc12247c585de460a3d0c7a120811e762d692c6891307f4658401b8912006c009825500bd1a7e052859b2745122634f88490f3a1224993886c8d3f12247b888670f3a413443488730da6077c0dc87c506360adc15980f705b61a7a3e2c8631fbe12247b88867209a21a44318325037221cc36987c50d3f0d1c3b48717209e12e4244879d216e1a62244c79d209a21a443a869f10920ca43ed886321ca1da43b087170ea61fe4438884310ce30d424480f7052634323fcd04d10d2052c262881f104d1f6e43a869f10921e740ef87db056e3f2c15947db8f3a077c8f7469f8f3a077c34f82db20861f16826886905d6209a34fc8750d3e219c329904d10d20c7443986d320b2209c43781bf0fb61d8c3f184c70d011e7682688691e7621d43ce8329063a212434f88668f3b21cc79d88750bfe413443486d30f3a212434f886720b2194c33e87f90ed62e5c826886903be076c16d882705ca0764432479d9e7621d42ff904d10d21f1443890ff0f391f16826886910e63cec43a85ff0da6210c43386531e8e1f1287fc7f90ed630ca3cec4c50f394396826886922c2209a34fc1df03ba1a7a79dc1dd21fe3cec872510b8b4602949d150ffa09a095a872c225216f168c436506b8036004c02f505983ba15e411280a510d9415617a81df03b60b4c16886ad118d413600d801304a2017a821c2b310c540860de813a9fbf03fc413470b836a1c2c43e4d0d83be34346cf484382be210a244c329099606ec43e934d0912219c43881471085) (ReplayFast.packedGroup 6 0x22ac0e390910ed2066c24bc11f279d12260ee8496883742444284293a09a0a4a1a2c86d109a0c7c43b429385260d141d8c3b111550d16002801b03ba1b6412a85991036089404490c91f5a22c2149c29303be0774002903d00360d1418d841b0db209542cc8849044a02248648fad10ad106e149834506360f8642a83b182e600121a2c1dd1ad6076c6ee81fd1c9d0a4e149801b044e095c0ef81dd000a40f400d88170db21664112808921923eb444d429383be0774002903d04aa22640b9c5a3096905c60f4801a82df13148a34005868a12240b78005209a0a4c0b18c2702e6095400d84b50af20ec444a88c50b5e1b2c0b884c5228a1fd43ec85d282e3032c26581bb14be05c485c91c3005a106c3c743b1896a15e461987630fc61b3c41c84cb0ca613ca0b9d04d02e60a4e1a28489209a0a4c464886104aa12d426088e10af2237c46e81c7003616bc25d9084852712241a28005209a0ec461384c104aa12d42bc83e10526126400d942111890f8618e889f097a13ca1d8c489068a02840b783b9000a413412a84b50af20f8426083b1112a227c32881c70a32436a1d8c6530982095425a857900260ec428a81c721b612e499545158036231445f88a50b5e1b2c149855b10e50ec61d88499838e070441943b18ca6130425a85790762310c45f43b183b612d42bc801b044e009400986cf21b6424425c8763206e0fb43f183b5076219f4706811924fe10fc43488d5016e1ea21f0d04d04aa12d42bc801b10a2217c2d781c725d50d162448005209a006c11381dd04ae1a7c2cd8c27044a02241a2885110c2203c36780af21790d16002801b044e413412b84890d3e07742cd82250112309c41d83451146208c0a480af019a413446481df0df21bf47e1876702da0d0c07b82db05d20ac44414345a09a001424483450036206c05788951076089c0ee82570b36089404480cd0df23f0c1f093be868b413441d80050036089c12b84890d3e07742cd82250112309c61987690dfe0d142b28816891341ac12a904d0036089c12b81dd09310d262448c82841f330c0fe8c9482df00141078349209a309c00d822702de12e428a8257272e055428c831d0b61146645184bd113d14568268c270d3e1954469416f8692413461381dd0a2a1a7c28c822502de195618e88988a33234c18e82908a2b0d24826801b044e095c8268c270a0e14540ee809d044a1694260851909e713cc44e4519863a0c6446f8883063a195485987b10ed61db4434889289e720bc17784830ced0d268268c2703be141c28a81dd1192225432983210d9a0a4c43d8519044a15e41a482550b4a22dc26088bf21661eac3d3870d0fde19ec2ff82b7056603dc16d883309060502260c15509a24e5a1a4c01b044e0d2412b420f841e001482684c11192214444a84f30527006c11384b9097a22fc45581550d3e0a4a279d04d11921b3432981db03ba1464112857923121fdc3af90b3117e13cc82684d11155146605288aa8983083c26088610d02146484887670fb2071c00d81dd044a1b940b788e10b5e15e428381db11c24f2c9598e0903fa364a372c1dd044a15e400d81db1c1e3664726906b045607f412a92bd11c11a0625c906b272e05542d8c8df0976237228cc0a511a5130610790910ec61f8c26085190b62029426388ce8a33083c84887630fc6130428c85b1898e216228cd0910ec61f8c26084b903be076c7b0906b272e4f3c0aa801b03b614640f48e0a8a3312f444744c18d9e083c00284c10d0219fc0ee8579044a071c84887690dfe14642d880a110a916c6044801b101e159605780cc8a3307742bc8225014a14642ff81df03020adc43f8603119d14660ed84f39c1e366426ec1fd1dd11306826801b044e1944329889f109e055444c869f09a20a4e8c382568523029444c420fa09a00140b18c27041e00940ee801309ba1d5c3b487f7186622543298c350d9a132c41c867f0af2089414984f310f60a4426044f38036076c434888703d2382470783df11550a4e2ff81df01ee0a4c15b887a89bb1ef4618820e868b132c1a244c18226336225ac01b044e07748f2822489334e7c24bc0d904490f8626688b68693166c455434598661d8c3f186cf029207749f5872f0691083e826817391921b5442282ef21f223720b7c59b11a5001682681df03ba210c188830f096a193c0a3815302de232444988df10c20b8c0028173097e125a0b9c3e10f61001600d816f096a224c0f4904d1192077c0ee830f02a6218442188df05f6141c0ed83b9000a08941078325110612fc37281731aca1eb439887cd188235749d987c9056d05ce37281df03ba210c17d85190a0e076c0b98de50e3217fc15b93b32046377c96b8de280eb01d47f9420f83b607746ee8d5b1c2605ce7f9852b00eb1cc47bf400585f605bc25a889303ba0ee400d81e9209a076c11180051bba356c6478ff32002083a002c16f096a224c0ef81dd061e054c43082230772006c0f4904d1192076c19280051aaa32240b5820f1bca1bcc38f872b23f6377a002c16f209a23240ef81dd061e054c430832511060bec25a889304460ee400d81e905c6076c7f9856500ea1cdc379800502e6083c6458c8d193a31441578c74841f00bc46c88d282e7076c63f8d591ad205941578cd2800b0bec7f987310e4a1cd43a487370de6)) (q (ReplayFast.packedGroup 6 0x141e00a8f6c8a0b00547b74029802a00a2279c0150a350c86190913c89a7048c36a9410896b17dc24e8426893301c48d244978db2446220dc603098e19fa20bc1bf26090f860818cd6800f001c1f743cb80620d9a1d8cbf117be07fc5e443618c4e122c914434583561d1a180c1df03b64f3a0a7c483029d0bfe2d7850c858300ec38e42bd86820d8205ec0bd27e10a4e0e090888523071c7d7425f89164d0212ec1571c4908ce36a92a0845b14c468a422b80fa4e6a114c3d9273908263119334840f1b5498d41d18b7e0f2a0b9c015044e006c82d4171837641120a7c1b5241905360da85d682270cac91c4025866a0b02010c4471e95007618c92a88027053c949400787ea13441ea400582e205cc00280070b32095412981dd044a022400d8821115602bc0e290bb2121001e0038021013a004c0b981131115004e00381df004a076c009862903b20b64179801c8227044c00d81d1040e00840658171000e058c0ef850703b6004c04e817303d237ac6ad8c8f04b64694298814c83a305c400d81db03ba07a46ee4021800e00849c98173111600840b9886d10fe044c0b8801b03be076c12d81e91bd505ce003910b0009044e0ee81df000a40f4003829103be0774002903d022608920b8c173000e41ac04e800503ba08942d1857904aa032c0ef903d0036226427988d1063216bc3ef817110fd066e05e87988327134c9cb4173a0d6094424c417190ce00120b6c1c30dee1bf47e387670fd61a841a540b58da21412010c01b044e095a003c16d016a008400381df03ba001481e88a110be0c7c0c9416d816a094400381df03ba001481e801b02da089404481711732205c407831f10da204a0b8c0b504a207741129295000a12e425a929e82db1b4400d85af082e02d41a08007000a15e42d1908509e621540b58fda816b02d4003885103be0774002903d0042231400d816d044a022445580a11092218c5cc416d8b4622aa05ac00703be0774002903d016a08942d188550636226205ac1df03ba001481e80070042006c04480b506360c94450887902da21241118b9909724c820b6c1df03ba001481e80a1113102d60ef81dd000a40f400380b50526213c17e801b03be076c0f48df0804302d400381df03ba001481e82530b3209541128849011200840e1801b015e42ec3b6402184aa07740028599044a4a5412985cb016a001c14981df207a19ac00d802103b6214444a82fd063e07a46fb8d570b061f343e8877b0e5a47ec6f6939b07ca37bc6fa84bf238502d600381df03ba001481e80b502da094c2cc888710a22254112831f10f60bcc0ef802523fa0ac20b6c0b50762001c0ef81dd000a40f482a83451109044e2d18898816b0774002800703be40f405a884f109a0c64434884a816b0774002800703be40f418d8325110a21a443c400783be0774002903d0226001c442884d016a221c36a816d0db21664112808925a212e425f86970cb6223a0b6c00502e6222a05ac005109a105c00d825104a6205444886d121ba13b49e184b9111e222c059c65b253d001e20b829303be0774002903d0036001c4278171016622541288253102e4ebc45040b3803607a40ef81dd000a40f400d909109121da444c8197015e02d4059871702d905c60ef81dd000a40f442782930036076c2d785b50456228444d82530b32095444a82252122022494a87690e2e1fb42bf8e09077e227a003c41705260014335801b066e077c0e881db041205c46f58d5b05fe097c12d82330b5e16cc116822921221da40cd812110821664709852b0b0a3e7c3e88007232908a611481db1ab6001433581d104a61664405841b1c2508ce0ef81db02e237ac12d829306020bfc00d8209082e0cdc12e849704661d0415e819b07c204841298832857b1d0439f819b057a1aa224bc005003602bc24b85a309e722ac1288820892f076c00d8293016e356c002866b004207741128e130a5616143e687d10ef61cb48ea91fb1c12381c06c939a84bb077c0ed81711bd6097412f829306020bfc00d820704120cdc36a909109121da43b080af016a1c5c3e1861f092e384c0ed8d5b0a56105c14980050cd607447cf880902da203224bc1db1ab600140e885a30446323c017880d211912268488fc90465106e2958f9e882f071c0e281bb10a2094440743e18daa1b44114c8c5032721b4440414d8dc6381a089d05503be0774002903d0226051c0c982290b46089404480a121221da437f83e1109e203c0a6910910ba1efc42b43e1828e077c0ee8005207a05240a58817113e44243df889a8453077c0ee8005207a22640a48854832722540a488508227415400d8417015e044c40d82550761044e00d8417015e4154089880f04aa0f82089c01b0526105c84887690e2e1d8436a8229016602d4057819302da076c149801b0452077c6f5822d03ba001481e8337044e0094287801311320c043e1861d247e0bcc089883710fe03fc676416d83b6356c0ef8deb000a19ac0e881dd0b46089470980890142158c295816d100e161406f80330f9e1b9a20bd05503be076c002801b066e089c0ee848904ae1b642cc8225011213cc20b841b0376125c376441b83be076c831885110b6409c23f8824882f1c4c3b08417083513ce00284b90d2e12d632d881e891341540ef81db000a006c19b84890b46) (ReplayFast.packedGroup 6 0xb438386f318ad22660768132912b11fc61744e588fa225444c832909ca27b244cc9c114f60a4c5a5489592e628041498a5a91270c1c1124891854e347a447c2a71dcd075628c827883a7074c0ea8d60895b12b4445c57307a912ae2558344910f3cac73e8e591daa038c7914885895a0f52441ca05057a132c55c430d861a086a440c073011d21fe22b80e10bc647443f74099817200a4213809910f705641e3808690f3056c0144877a7ca0a9c1478e8490eb34e46dc828f1cf921ce26584bd148521b674981391a5121a67778f1890cf121c1ae48638382459a031d38100c521860ca814e8f9b09943e6485fa04a15b41f7485d87160eda42dc1730489015602a8051035921660d48fcf1cc616fc20447a18bc61e823c5c5310f15215e00f8118889300ec2aa443390ae10cc6a384491a5510ce21884331a65215e9668d5090ab02040d648518c5244aa427c653064641d2426c0b10b5a41ea425c2a725f921261e883cf0ae612ca420c1ad02a2155241dc6270916192a411c63302623ec49ef80290172056c0d64003800644723d7c0030f5d1be600186f88e93000c3a4481b80062b9240bc00326a9159e00185668f93000c9f94703800639ba344c0030d111b1e00190768d7f000c88a46b980061c0a358c003273119fe00191168c13000c63645f5800649e22f9c003179501de00180768bd7000c9a9458d800617aa2b2c00326b115560018f808177000c05d4519800617d2271c00322bd03be00180ee89c3000c2b243e98006447a1f3c0031fb90de6001901686b3000c28c40e78006039a072c00301c906c600186c6835b000c0d841a588f227020c2c03917dd03ae00181751f01037600181db0d0a1a2c2c6901709e5002e28585f321620b62001c00307d2002a001c00318bd002e0018c5f0016155406e80eb18b90376632818518d218fc06e81ff184106160058555086e178c7d9803717ad000e0c2800308ae31740c2800b07421554075d23b01d6492c6348c0d18b62eda0c2cc65102e0f9a001c35908ee1ac427186bf06f218245b789e10382190c271818500061ae40d281ad09c217fc30a84db170e4d0c8be86cd0ca22d0c3db87e30cfe0c7458e80a520ca0ab4189460986f211dc00583630d621afc420842b0c1248ec5dc82af0c950de6411848310750d6627184e113d2138c27084831705002e1ac800b24650d669308c3c844346bc8fa408fa0e200bc8d7400b8016319406e81fd179d002e91d919918ba317c92e8c49030a000c3e4803d0a6e0de46328f7b1742023c21780e106b200b406e81d5073e155427187ef008e115c40d878100162b4c606870900e60aac1108c1e908b26fc4f3831d1365210e11a8224908318244208c45177a10ac0758c6e90831824221842d189a2eca41dc55509c62b4c23f8822907311e424189cc90672ca423f89b8905f2d7423f89ca904b11dc32548238aaa138c4cb882188f2266206fc0df021915562aa80dd18ca205e0fe8bd68aab205c5f08c370542155460a8bbd01d209fc0c280031ebe023c5d54817902e15546028bcd054e2ec4074827f030a000c0478f5f1735205e2aa827f030a000c15182a5178a2eb4074808f1ebe2e4a2aac27f0aaa0a2c144818500062edc0478be31725155612c8555102d207e217881b874a1dfa40bc27f17620614001808f17c62e6a3bfc4570fde1dfc8ce480f85da0ba44dc45e985fa17a2405d25707a90d9e070810d806a04347fb83668fdf115c7d047ed88ae2db2305c02f0fcd13ee30584fb1fc914b63f68a4689cb11fc2438b64830b139425c86b90d621a5c0c285a309cb13943f7852d24a91fbe25d84e10992131c52e452d89ca1384265922c86db14b470c836c89cb061425c81a5035a4eea0c2c4b90d721ac427084e5101e1a5c34a92350fde48ec0c2880a902b4a245184185834a06b48db92590309204e56484bb1589203e2708806901b3f5c4eb848316dd202e62a8c5d17a230f2403c807098e12ec5bc4809824622ba400c80114a212f4526480796ea12f45b84801897e132c5bc47f7a4a62b323fac491086a2dc23f7c4e10c07180c26492d28c07293425d8a4a899b180c266867e87632f4c1d847ed944628ba3e8d16d12d60c744b647cd85e239fc93482d50d56231a3e1c6df118e304a2c9c5890b2613ca3dfc5a326411ec617b90cc8f5f00e488e47ad8c2e183c27947ab9f1230423d4c0e9055a04623d0c0e108721062315d22b04f904ae315812b08dd05be0a5816e8f1f35247ae8d2e8edb1b442ea4757815e1c723a1c4d102aa1d0a3aac6d1212d1d262b281848e8f05440c24743839240c2131c7550e9a098a39fc0c500511cde051809b0a091cd681690108e3f3e2420380588e3b0714833462b88da304431582788e33196c34947178d7a1abc32247138086466a37cc5472659049e3d08126802b00548b946e7802a4f5a372c01527c51aa600a929c8d4300549b1469f802a4e0a0acc01502b11a0600a8bf882a300540a8467d802a4c9233dc015267d195600a93468c3f00549a7461d802a431a308c01526b9175e00a90c08b6b00543084191802a06422d9c015173916c600a8bfe8b0b005461140b9802a02e2133c01504cd160e00a90048acb0054891451b802a40ea28cc0151fc1145600a88008a1f00547e6450d802a3f02073c01501cd))) (q (q (ReplayFast.packedGroup 6 0x4e449284d479a8e2ba417389be9c4b07240c5818303561a245c94c73800a017c63984f2804300846a18d2695cb3b246158d968c6318c4615935115ca33a270cc48312f1323636b8c8c81eb077407a91b5042a00a2709ca2714b20c7451a497194a611fc4b84e118c7a3032707cf0b18563722705cef9185636e2253c5b308111276253849d07d9382678b844d1e2130be5278b39185e2dea701cff506f113d628884f49c03004480e4dfb9bf60a841448d089bf739b41478d249bf30b1428c8dde9bef2b1c091899483af075c7bb91c29beb2ab456384d3132937c601891068b3b067c0c140dd8b3a0372404c47f1011133619584cc88371b3420d4def8cae4fd26f2c1bf1bc91a0600286809ad335a402c4863890e218a005c5fb001519862f8862a84db19841364ded83763de23d2c5f10f491f0e17a87c29bd300dc8ba4593800a164a621c5f918850de60f383789bcf478499944138656104a6f2c5af2781209e2d688268d0706ec3414de3a4ce304206ac03301a918ce3198fb08b0b00142c24267a43e099a6f0c17f02f21eba6efc595000a175c28d85509a37385c71992d919e1332613482b084e70a841518d1a82af055c13946319bbe18c46644ddf9e163c3c2268d2c9bbb48ac91e444f9dba3b142278d1e97972f2c1f74bb9977236e26aacfa31aa9376e79e8c369b9f120441c4d9385de264a6c0c2d5243e141a6bdc9d51496044c5ba4ae1886a2b847844d698766417a6b3cb49065628d26b2c5fb205a20126afd013096d187690f861c812f025c27487b90f6a1c343c8916b12fa43a44de4273800a09cc18a4d5d81e206b264ec2ef0fa232726adc5050e0611d2136c26d0621355e90a90f51f3935564dd82e31349354624089d49a8f0bbc17189a69a5f3a4c1d08e9e8173001405c4aed95da271a64ec2ef193a26da695cc5d062106e60dc86cf21ad34566918d97051e39aa54fc6990e321362139c21704e60c4a435c86b153d2c3e00e8b0e9a1f14142384d0d838226ea67dc487090226fa67bc081043529ee8178a7b209610ca658ca0915560ca4560470381de1c0a64ccc991781327618d89789933131c2648a5099271b3441a84ec99234c7481b4a5f94be06c2647cd791b6e36d46b780e31b292f665ec83a11cf1323632a8b970d0a06c2645c5ef056d2e4e0aa8b929913196c0d84c7f85de0d72455c1c901ae016c02e88aa98eb043c088802898e701343fe4b9383560d140a98b9298df0c2c2f94c5b98b635fc6ad81ff1b35316e62d820103f63842411c33d10452d2e2c691f0913316dc2dc8b4a8d8f069c44c86c7056d16062948f950b0131b6017822098d300ec9b34c65a31a0ecc2a8437997e20de262fd2250c2635323d5c7ab20c53176136827105f1316e6fd81fd1d15315e0028189031600ec0a84c5582b212c2442c507110a06b2629c1a7010e141a628c1a702ba17e416c4c4d810604ca625c1510d8d312615b8c458846009a606c6371819310e18580f104f930f618a815703aa0c423fac6030fea29ec602415d82ba056c3344c37867a141c01481ad01e20b62613c3b30ff9308e00f921c98430adc832827c95db0b9c5764c1f8d9a41e260ac9c31382271c888896c95df272c5938aef082f048420b4c0d8ace1eb2602cb33101a19da5ffc0e5022904ce1f3813297f307a483e455d8a4615741b24bef806a31ca500c03d26c118be3178a0097c737f46c081fd1d352f860ff82011ab92f7e09184168b7b16f49804bd789b64e825e9c33b03592d7e00286e70d2521ce4398b5f148d2f463598bcf8d8a177252ec4bb14b92f3632291990c95122605b848886930d246474bcb87aa128c1fa4bc5810605641ea43a39e3a3bfc1d18f3e894b129426d4bbd8ae619a25dcce7b1b452ede19e84f30c5a146491f4bb38cee2ab25d8c5e51b812eb604080289757136438c84de92f31f444bc4ba18b1a146415b4b9d86622cca5cdca7921ce2cf25ccd1b112ca04144bd46478d7a1abc3234b978caa190a0fcd0610c8a18a40fc4b938ace19a25bcc5110a120ed442f4b718aa213ca18bc157035a03b418b4b6d8bd6403a43cd13727c22792428c6df10a1015602a81f084bb097443c4b658c5a06c25a5c88d27b21eb417c4b298c520bcc46b4b1d8dae15920fbc37903ed04ae0c6812a95cb112c2278dd495c3112c2194a7b8866113c8174a5f989618bc2794877a7ca21dc6bd8dce94b74d6c24641a5834a290e4df847f1685288e4848947185e257a500c38b0aa1069624181a493cf12ec2638b5093c3070447649cd81de403a24dc4df09360fba318c445088e110478943998df20e62316c6310c5a13ca4ccc6b10dcd23862b981b091bf18dc31e81b091bb18e432081b091b33d74771844b1a45235636e87ad11a7195432248d1919e1ad446b47f59d863b2c68e87f51d8d233e30a88c98dae1a4a463c6d70d2d23160d481a1030d22fe35a86ab0c8922de0bf8179035909ae1358028826704cc0d648b19d1e0a9c687427384e613ca448c8911db90a7e14f8d9e915f48a432485330ca922ae0a881ac88b303a401441958f721ed43d187a708b2116c35181950929229629b93e69147228c45288e7020a238a452c10102062402451c8f5125603fc48448a1a00e476244fcc871ade00b48ec489d8d3e222a259c1590965226e04380288e0f) (ReplayFast.packedGroup 6 0x47c62983c7089909865588aa515b2283415e8653099606e2071c3cf00ba036c06b80d904aa032c00283b31402013c1cf82db04fe0bcc7b3842d055e18dc31e86151c22183c15586810716151c1c38d250df2087c12489cd11563fd40ac8133003e09844ba80e3155330ac97a40e39b8637145c38f6f01c522ae8ff8fa517ad098681888ab1ad636446418d9b00e2148c13048ab9e9a384c44a81e91ac110b600283b3111a10b427bc58f1cf910b61e782db073e0ecc02e82f3043e3d9c13f80db01ae036412a80cb000a28040278aa901ca00a4035926302c622ac0a893971d161b1c23484b907ba46cc28e8b9d09ee10b48d292f2885b10b46d740e39aea36946b680e31b412d2e61592f695531aac7b3827f000a0e7c34082b701da00a492091b504fa009c2ef90311dd51f9666c8d9125b2367a27bc08d198d10b66d3842d1b4910763f2877706ca4bda1e7ca0107662eec700804f2066087c1e78aa904ae32842d185a105f2001420e91cf0c7a168c37293e90b1a3e1480e441d8c522234355841d17b60b145a582450a1606a4948441d85b61074285838b1cf2134a20ec227000a2d2c37285fd083a480484e8420883b177c15d839f070a10747ca8eeb185613dc7808e711a5213e477c4ca185f20014650863d1e15328631482db111a1aac5c78d2516962f6c5614b4b858a09140d48fd5062a4a5a561c37b124e2ab456590811bea0e145614aa9879e0ecc36e85d90b322d2c414485d90ba2cec1958a3090bb0c945544745932a2b1c23f8bb28c2f2ab44ca93fd158d0f3e10f804f206638045dd80050af20ecc50082db05e63d9c1e7825710ba17fc30b86151c22183c2c1838b1a4a09148078b0301521d147998b8725e91d163a28f330da206944b886832306257a42ec2b7111a1aac12281a9035e45348da827d2712142c7ea43cf85e63d9c13f821f000a0e7c36e85d90b36162c2ca885d17422e5c27987a523c60e1c1e78ca118192fbe4ba8bef25e633bc0b29287146132864ba8bef101a39d47818ef301c6394a606caf313aa2ccc40681210e212fbe6158dc3170f11142158cf325f633824bace0d1dea25d4222842b1a412e0e5c98182934f3f4c5c349759d9a07f4703485d8dba2174606936e882f25d498784bf082e11fc5c1489595ee269c57e889515d11d16843925e84c32fbc896836481231e848178c2b0e4a1cac3a286f3012232d41308ca09deb33642228d9089ef3c5c77a8e5509ee34c2818cc2b25ee4bfc7094e4b9c963b3a06fcc831ae633646c880df1b3140be3d08f8ea0470f1c1df8f6e96cb1a2c3428b6498a30b1c07682c9035a00a42b38c51036140762e39282975b0b1c0768bad03593bc67808ef11ca213dc6945017870e0f04279459d834e1672809c5030c55401e51f8b591392458c7a55005814a2162801d2430a3140060ac84b69fef18a461b4ff38c7230dc17c4feda37203b415a4fe597823012269cad31562134c4cb4fe38ae2086a7f0c2a123f5357630b938e95c309ec92185f281db03b46ae446588d211941db4a7b807205d40bd80028e171b04359864a889b282c4ca8acd0e162a8a219ca7b086611345704fdf8d0a0de428a4fdb8c52190a5ecd057137d21de5ec88769e170cfc2998e9f1e163c6206fc16701bd3f3e0f687fc9f633ec47e74abd85b2056c9274a099fb644a24c9cabd157e264c8b18a089fbb2ccc5b98b5505d22d766a8934893972d744e584d3164d3f6e54e912715ad12ae25587029e8f272c5ae847f1e8d3f5e56589950526298a7e7c99505de2ab27e6d2810be22f4e07880ed17a609da470c8e107a53f2e19881a49057255c5b98b3316d61b4c41549a185da0ba416f89a08a9314cc2d285150a9232327b9c6d70c8938260f686e497d73dcc5f58e089f930bbc4cb4fc1a16213fc28583790d0e186a06ed18f2162142c06e91f09f630bb417489ba99131b6c6444faf84523de45c74fa38c363e7e921858c91c315bc4704f97988a21da7cad0eb07a93e069ed93889eff222c5fe8564822719dc5558b2f1372044c5174f798a6e4d7a7bbc67715613dc62b7857311b922862b188a09edf0edc9e8920109421be27b6d0491a613d7e0e490649eb305040e0906c9e972ccc9a48b729b27203c6c98aaa9e8f2d8c5938b5d157a272c1938bde9e7748c48e285c303353c761508c2a9e334ef49ca4243809a090c0fb4f0f8d0e1aaa0fbc56503ed3c2e104858319193bbe3018e0e9ddb00141ac48239046077c8314eeb99be370496c8da29dcf197410d4ee19e7a0be276ec70d204115c62ba857111bd3b0e17482ed137d3a7e19e86290acd349627f91dc98f3167c46947a1806e31e23cdcd251b363bb47708ecd24321e6c3d04beb9ee62fac2258f589d371b5c4694e8f8812161a5b2c33d16c93a2e009889b82a2226a660ced71982059469d4e8585de0b8c4d64e7f84121aa273ec59f19190f3e03c83d1079e198c46f4e7b87a20f3c288862a9997332c0b28d488d134aec3444e79a01e009a737cf89076d39b618391df04f9099e31482669cd73dac937861c9aa3121c6a84e638f5a191a4d4c1a505de0b8c23c89a88e1704043854befa39600c45f74c79805e00cc63c4e59a57615441ac4cf782a633da727d05d119d227646e87fd27022272355c6b50d56190a714ce2923ad391624d83f49c53)) (q (ReplayFast.packedGroup 6 0x7f46684221805e4694110852f1eb503d606d80d70e8a017402d802b000a0f3c0148081035a0bcc363848b243603d4970474581b2008411244dd884610ca180ccfd060213740fe8f6c89bb4be46a94301a5c6368a010c21f00ba016c00280db01ae0364010868101ca00a42c2925b02a200ac04383b70602449224dcc2b073b36dc21b8dc08603122c1804021843e0082130c3b70a6a4e3a12eccf11a7a07f466f40e38b5e16b44fe4021800a15e402e805b01b6035c06c82550056038c1da85350d562234204838b0f961b8c1ec849b05f211242b28b1d18a61b240d681590bea097417c82db073a0b145ed826109ba008476a44dd857a281487c8c1489b3366426e8f8a8937038c02e802b04aa036406b8005076a0e2c3e5888d081215e402d80db05b60bcc1e7924d0052045409987f1056e056c2fa86b904fa1b5c285901b073b4c2412a8a2b1e6649f40d292c90ed21d9c3de87d90f3a0e746a18e190992420a1cece1318622e021c5c6272666479c7d792c081c7092412a800500ba016c06d80d701b200ac16d83b70916190431c80e3073a0e2c2cf86950cba196c35b86570a1a107c20487fd18ca48d416582c505e621045ed84330fea2a8c506831b15610e2e31c86410ace00142bc82db0b4a349428190b1139a136417c80691fe610cc00f849b0d6e49dc202920304f60e2a24dc567000a15e416d81b118a2057424d44d9800a0bcc1e7830100520454202928b056e172435c439d800a0b6c25c84df0d12136417c806902b206b41638bdb0e89038e31c86410ace00142bc80db01ae036416d85a301c60fb418082f9073a01a435b8409110a007c04187c9035a10cc163849b97b60c3c130439d81ae036c06c83ed060218e4320800504aa0b6c0d88eb724123fcc00f8c1d078e480c3618ae108660e2e5ed82608603001417983cf189a00a2071c00507ba136c0ac8087035a00a428383cf05f100ae071802b06020ecc1ce804f00be00e48198bbb000a280416d818b0972126c1c58385044a4de42b887ad0dce001c984882310ba290c59d89bb0d9a040c55ec4831eb1290e19386770906277242ec99509062eca411cb3316ea0c9c562449b8c7a126c12b8225203a08d4109821111be16344118849901a3cca418c105020625ba24dd3c70bb90e76027830100be00e48198e0117760014015863d0c6e038c1d98a0105b60e7441882f9044a08d410982110472493c46f858d20c60b640d3882310ba37bc3738687070e212424d485d86ce2034706482387ea208c78786689063013c50083b301c600ac1808bbb2066017c01c839d1c02001431e839f05b609fc1798a3b0c2a183c7b38d4d0b06237c1128213042219a4279838b070e478c4118bef1055208e1f7902307e90e76002863d04ae3e2411285dd1f5a3f8c44c93c7019204c40e7906886cf21745568a0b06522b32180c02b0766013c06b80db00ba0d9c17c839d02623e1418081ad01de05647c0439d809e00ac06c80d701b60e74160c05d0d020394160439d84920e72383c6030e890e767c4836701ae036c22482f900ba036401580e30766280402782db000a08947fb8bad003e021404083ef073a478c24dc4b10c061d1470e8c0511b23d745f6439d89b2478c418436781b200ac071800506ce0e2c3d6857104490d9e06c805d00560abc02780db0d020aac307861501c6280451d827f01ae0ecc4e68249000a0e7c112857109e60e1c3268e2907de203498e88311ddd00ae07183b3009e4894355802b05f218a41b3805f04ae00e41ce92af093604c47c288050e0e0b6224dc0e306ce0e74027805f007240cc01582f90c520b6c24d8707a6f2089224dc04f00be00e41d98a010b3a0b64622818b09723ccc1988a42873b0ecc0158367039e013c02f803901c6489412b90331c022eec44686ab05f22c74500853905b6089411a8237042608446f1849b058e09ec62281ad0a1605841ce909d1fc9126e50085390766095c027805f0072089411a82131bc62f6c027805f00720ecc5008ac307ea126c01384d28a8f0464340446983fa38821b3c2491f12036c01582f90766013c02e882301ae03640718a0105b600141128ff7175a007c04283ef06ce2f6c6fa436780ba0462015c0e3009e0b6c179846920660ecc3559225119e013c02f80390056095c7008bbb04fe2804973839f044a0adc11b8211236a09f4013850b0bbe0d9c0b185fd039e0e142a345fd885a2f5c2478eeb18561f9c7678d331e12035465c45479c022eec1d98a0102664804606909d02c10d9e1b38c2b205e1f9c3958d330e0e32e21b3c7e506ce36b466d8da51b5e311c64243679f66371c1b38ce888d3036c06b80d91402038c1d986ab119e01741798539009e0b6c0028225079e00a410c8085010219541f78133035a0e2c23484f30bfa0aa43408027085b2f045ce43cf81ca03b415b40e38766013c00283cf01ae036c02e80e305f218a421682491f123fdc441863d1d3e14cc06c8005043e092422685469107007c55e81ac8a8f095431e8e9f272a14cc0d3861b213e3e7a226ce7f0a8e3232216c3b301c60be43148643079e017402780db000a035c1248f891fee399400f8823043e2e3c06c857914020b6c08c8681085a2f6c1638c450fe206b47f284db01060fb2216c01f023200141308c45004e333c16c84211106) (ReplayFast.packedGroup 6 0x2ebc0a3921d265e168c2d083dd2456062c24d84b50aca160c2ef84d308662fac4028bdb1a3607f477544d389a62e7c9848a2104b9126e026823d03da1a7c0fb4147804a00840158baf04ae456c17c851f05b6051c4158df5089e2f6c162842325ea097415092e2828f009417c862900560edc320856700422ebc23b8257044e087c11185790a3e38045dd8005073e0b6c2d185a107da12e424d84b50aca1ac42d385830bbe48842a191f317b6051a2a1cbaf04ae089c42e867719ba2d1c5a98b0d089d12d68ad86b71f9e091434f8b0317ad126e113804d058a08f40fb8bdb096a2172232c0390216216a012c02500422eec002802b0916189c90d91e7266600f4232443fa37e384a213c039177637848dd44118bba3eb403c42a99c1a0aa40fe8f551e8a3d4c6668c471a950aa671f8e351c7a33d46238c968427160c12282130c5a2dc20e9c6230c4a175a0c8ccb31e02182c6d1416d8b3206442ee402583a605b401282f300422eec015824b231a0adc80f8a7b05520ed492c92248553092c36e82f304fe00141cf83b70c720aa42ee82250a7216dc28d8d0304350aa62ec8ddf0bd6104460641d382da008412b81d30dae0adc819901f000a1d1434c8695043e167c061850c83a7008401281d3007a0ed402f804d1091074e01580211776009412b915b07aa05b4154827f000a0e7c16d82b701ee00ec81a901f0c3e29ec0e98225042608e4415839f076e14e463986410bd6104624d92f483a7095c700821f048a1af435786b72546190c854850308ee109c41581d30c9a126c20888cb0bca39ca1eac3d10a023dc49c742a989be1d1415b416d85e60084700816d1c9e1664179816d0dae0084700905d0d2a393c1548025177600140158257043e163c2cf915b1cf6195435891f304ae089c10f827f073e4c2c42e416d82da009401583d5076a098491243d5805600841798025055205b421183d5086630321eace011776484c26f84d71bc2060c0d08fbb07aa161c73d43d5a422430c32f827c82db008412b802505e638040b6803d076a223402f81730dc601342818245042209f20b6c42300560084012816d04ae456c15482db062710cc415416d84ae456c1798e011776484c26b8423181e09f428885f907a212da0a3c8411dd500960108e01004a168c06685a30f3a4c82066c2f31c9d0096010802b087e0aa43f48025007a0ed402f888d009a01243fe80cd0dba489428c8592819b108c12b883d048a087c10e8313261227f4363825d0cf2150c0b48a58804b00ac1ea83b708ee10fc15487e9084610cc12c82f304fe0084002839f05b6166c125883d0a720fd46a6918d24fa073c51180890f5e177c62e81470bfa3d3470980af112a009406681e902da2d0a2fed2f718561f921eac43f05521fa4179827f004238045dd802b073e095c41e915b0bfa0fd41f5810b043a0e7c1db8f7107aa221431545fd884610cc16d8223043e4e8431585df0bfa1e8477547e9887e0aa401082db09721fa401e83b507ca0f8c02f8423009a0c4c7e58ed513fb32fc69c8f37188e3caa3f4c43f05520bcc13f802100560b6c1db86410fd200141cf859b049614e48c68d4d110b177c3facaa91dd51fa61db8477084638045dd839f04ae089c8ad87e91bc21fd41ee821f10bb21046db8dc10bc63baa420cc2b1de11fd611280070a722de23f4c2270972073c26d8c0f0d7209f411c823f0bbe04cc25187e70fca30ac72547e7840e19dc583866d2559162601e83b500be05cc446804d048910fe3f38021000a0adc21f86dd203e29ec3f483b506de48942c48b968fd3166c1fa443f80420adc8198049206a1f9c179827f000a0e7c12b901f14f610fc1da83f50b42087c12285830bbe19363038aa91b4637046f88c868c0f3bec6158dba887f0084015901f14f6095c8ad9033009240d400282db0fea0dbc44686ab048a1ff43f4821f04260fc42798b9724a2177c364815507ce06cc9849035087e193442086790c0e36e40fe8e2a8c0f47e46e58ccd1eaa181c83848419c7237240fe8f4e8c9b37347a981fd1c7910fe81a80f7034a0d2c3b2870d108210fc363867908f2120c4f6443f90ba10fc6e0864d1eb521767ab8dd303fa390a420c84508fe04ec0908af68feb00ac1db47e780421e7615b901f0e8b00ec0be817700051b1e79c8e2d03fa36ea326c1fd1c8d15865b789d517be2cca2a3c5471b52339496c8dd48a8f37643d087e71e25150e220843f1a7d147e2458c10879f4a2c01443139c623cfc0fe8dbe84432cf424189bc81eb180c4068f308043017402d80db01ae00143a280f505f218a45d6820f035a141c04280f505f2017400280db01ae016c3a28629175a083c0d6812901b2151c010420f834e0b6411a864d2161008602d874501ae036c02e800501ea0be45d6844917b618a401080d905b606b409882cb1bea0fbc1da8b8f0d560c4c12e9309057a2e920e9cb7713ae2cd4367911a81eb0924015805b01b6035c3a2805d000a0f3c0148081035a0bcc363848b2436036407a85850d020aa40b1808500d609fc01080cb231a08849c7851d231a4c240e98355234a083a1aacbb11af108860b18bfb0bbe074c6ca8cab011e3b6a0e9c1d306aa0884295808f197a330c66283570ac230a45d343559ac236f46e08db11b6a36fc2a1851f0cea0d52110c2211936))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb6c4c98bdb058e06b46b28f85004e272a0dcc5a307ba0e643198f3a8323019c12a85a1111a16449898b970b46013c032803b04923e24500821f01b6036498682db04fe0bcc15b838b18ae3ccc0dc82c104fa46d428585df004e471422a84170f360e9c0c844179e9a21141498a2a8583019c06c8249043e28047c4804f00ca00ec2d1825501b6315c799930d1ed64c4c915826d17ae10943728027071e25c42728895082e13620dcc06701b2092410f8a011f12013c032803b0b4609fc06d8c571e660adc9868f6b262606e413e91b50a16177c0138c5922660b020dcc5a317ea09fc2bc922b04da2f5c21288730dca009c8418547071e25c459385e1065206e2208c8731c1d0e2e2d180bd0732474c62c436d87160be423b801d04c2013c032803b00ce09247c48a0106f615e406d80d701b2095498682db091a04c48318461035a10442d39303083a0db42d1841d09724bc220ec43307da3d2a208c64118de23721b6c21f00ce036425c839906da150c2278f7686db019c12a836d082219dc89082071eb20a941508dc08823095433b899110c62ada1cccf5f2456136a1c5c01d04c2013c032803b056e0bcc320847700ce09247c48a0106f6036c06b825505b6123422a846708c206b462183990df223741ff85a725760e2c1ead21308663d2a1c5c21f0af2019c12480d904aa4c4c16d83ed0dca12e4695838b07aa1e6c227855b1ef90f561ea8cfd108a19dc4318b4687ab19dc66e8aeb03d229f21c5c30116c62c9c588831d15dd098600e930704c10db65508b151581098600e930d04c20bcc892801d06da098460882f30c52087c1c5922b171e0b6c43489cb188a333c5ed8aa115810e2e00e836d04c2304403380db01ae17d401382db10d2272a1b6c01d00ce035c06d824904c20bcc320848d062718a4098916f035a3594255930105b1044e439811284c3007403382f9043e3dac98982610d5622349c083130c4e486c8f393330076069c15b831523690c4e43482f9003a019c06d80d7261a0b6c099827f00ce03647b589cb189231a40bb815527420aa64068e0a84c300740338249231a0be410f80db01ae03649868f6b2626190431c8567041e098407385030b3e0aa463484e10f1a05545c98fd11f310aa616d82b7263a3244315929b086610b2130c20f0c7211dc17c827f003a019c124918d043e036c06c8255261a3dac98982db0b46098407b8c6909c21e34260817702a63e6421285df05522f945f483130c160db49794313a31a0c4c4f386c68627081c33b84bb2236131c4f842a985522d2c6ca42a985522c9c5b1831d16210aa615489b9165a2cbc36584c71eb10aa633b84bb098e2d9a130c5a10b4618e4320847704fe095416d82b7042609841f6889d0552177c92185fb077e11d4219811f24be0b049a48bd8858321cc2a342a98b6618ac9d0426184aa0f7426d927f200618aa109cc611ebe069c8da8474841f007424640e784aa39642d2402ba1a628aa010c0071c890076010801d00560954002863f0c6e18f41db803d0a6e017c07385dd1a9a22642f88f3c81cf166c13040dd9696037a010c02100ba016c06d80d701b2007401582db0c7e18dc1db8537042603740ee821f0582039c17c851f175a083c0d682cb0a0e021406c938f07e212e47e58f3281cf087c10281dd0c7e0edc29b80d701b20b6c30a860f05560bcc6ae84a71c5246341f884b909b64e44799930924fa28ac7f483310f6a2c1c7e390e71736120c4be40dd804203641128213003a00ac31f83b70a6e18f431b802100ba016c06d80d701b215e42b38f79000a0b0493f838b01ce0aa417c8c5301ba220c61b40dd81ba1522154d27d0c7e0b6c179918d0ffa169c79990870fbe0692109c249004105ce734828f1a3d008600e802b0042095a0a3cb1916720c745bd40259b8a30ac7658d1d086a3b1a010c63f0c6e0edc01e853700be008430785f11dc1008602f804d1c0205cc002858311be09142ba8c72803b00ac1cf82db004200145dd802505f2147c0a382130b961b7441493230bba42bc23b83b51ec616f428d8baf0bbe0aa401c821d0a0e38dc695800b0626104421380a508660f5415e801d15610f56973841d25ee367470a85810c0a158c726431380722ebc5dd8313014e378421988230ac10c4e05283eb09720c047bb801d26110aa600285dd215e38045dd851b044a49ec13885b127221082109c2130056008412b8147004a0be428f862905b62ebc189803d096a2e3c02f821d042208d479e8423055206947e593090972062c15e42a9855236e2189c02b076e084e0128021175e051c1da8f630c8200ac12b915b05f2147c3148e011776001416d821307aa3dfc38c8c0f09360c4c3508427014a3cf426e84d2862708941fa823909421592109c02500422ebc0a383b51ec6190423b802b04ae456c17c851f0c5238045dd800505b6175c01c810b043a017c0b982131e7a3cbc28584230bf231745af85e5014e378418945e58216095c8ad80a507d612e43f393088baf095c11283ef042208e42c985f317b5051e015802505f2147c01081470bb22ebc17c86290dba166c6fc8bdb0b2737dc30b458985464a922a1c8911b29007600e82bd1611051e010821f04ae051c25ace010b11051e015802104ae456c10f8223004a0be428f8bbb000a0e7c16d83b70c82) (ReplayFast.packedGroup 6 0x9ea1c5c279031a4f721bbd30904ba0a841458d7886eb16cc201436da61e0c4e26484c714b90b064168d67156103360668b2f065628ba154c0731cad093e65e81d7193d001e003821397e22f540fe8c62841f0a3c73341b98c2a1aac46741919eba0644220842883233d743eb878e822734b46a084311a9103d646c8ec881cf386c6d381fd1e19037e21a8f0281bb04c48b781ad084a127c25483ec817b0fd41f784a1111500ae78891cb1ba1007658d8b3b06362942005c43f1c2647345a44007803a019c06d80d701b24c347b593130056001c31b800b017a00ec15792711bb60be2066c327064a291a05ec007003a468400e930d00ce036406b80db0056001c005863f0c7a18dc1248f6b05b602f417c80cd1fc60892066c06704921eac06c82551ebe4e4406683f50e0e20343018fdd10623522066cfc105b2069c80884da817b0074986806701b2035c06d802b000e002c1248f6b0c2a0bcc112918d1fc63d7c9c884db07ea180c363400b85561e9492782c7112606b2003c02b003a019c12480db01ae03649868f6b2626001c17c8629001600ec22492710a0e138c6ed827b23be089204bcb53097a2d3a010cb2f097a2caa005c02b003a019c12480d91ed6002c36b82250d2615d4773400b800e0be400e80670492036c06b80bd00423e140988633001640b40d64021803a019c05e802b000e0be431480970042092412a82db019a20348038fe51f2e3f5a066c01d00ce00ac00382f90c52025c01080d9192102f600e802b000e0be431480970042019c12480db01ae095416d84770c82083c0988313035a11841ea409780ce036c06b80d9261a3dac989803d06ee00a49378ddb0a060f9c449827a8043001c17c862900560074033824901b6035c06c92b1012e02f45c783f509720b6c72284db1f0a009c25183bf1e8e06b49188021058e21da05ec01d00ce00ac95880d907ea001c17c86290492036c06b8f6b262619047b180bd099e3dfc246938d02620c4c1ac91c726f902f600e806701b2035c06d82490056001c17c809725620fd41078131035a128c26d4097a5623d7c8eb822480433ddc2438996800f001c179802b003a4c3405e8c69012e007401582f3000e02f4634806704fe095416d802106ea137c0668d5127da3d2a066c63116a9008600e8067000e00ac17980bd18d203647b5931305b6008431380cd14020fd49588e450972136c98184a1004e4e240d8811f0d92037478f8331137d03761988b26819b189c90d91e7007a3912010cc6900ce092406d80d701b24c347b581330042089205ec06704fe092406d80d9261a3dac9898225017a00ec27081770052069c0a9804f2666475c1f8837510d20aa205ec183004339b415b4007805600749868021000e025e06682b6804318e432080670492036c06b80d9261a3dac989803b09c23064634822502a6055493d8d5b0919001e00e800706ea190423b82f30056019c12480db01b209549868f6b05b6008426f8c2f1e96401c2ad8bea80433d7c98b8020800f1904179802b003a019c06d80d9261a001c5008c1925620fd498188dd0942136c010cba11841001e31c802b003a019c12480db01ae036412a930d1ed64c4c003803d06ee00a427f85010a06012c1f380970b92008446e8c69095a05dc1f84097880a0efc212824e80430bcc2e488dd18860ada003c639003a019c12482f3231a00ac06d80d701b24c347b5931305b628ec95883f51ee22274003920902ee1382003c06701b20fd4958827f000e0efc24684db04260ada003c06701b20fd425c92b107724b9c23b8249231a3dac0108007091a11d493e811f017a2f945f4902f0e561ca43bb87d3012e1c141d18f8d189e3bda05ec3010cee2c9a015c01d0056013c032803b032218dc31e85670c7e4c4c299844d1402019c12480d91ed602f417c861b27d2142c7c291c4817b095431b863d0ace18fc299844d272a3e242ff82db04fe183c1558e1126321be471280bd261203741c7838b1e650376455841709023cca05ecf890af2095406e819b077e02f41c7841117ea06946e786831481037693e857917ae22ac24e80df01ce25d406e40e78a5a06e40b4825c81bf15e425c81b88057064431b863d0ace0074033863f0a66035c06c8255261a3dac989802b0a9214549e4939501ce142c3fe868505f2449425380791822062c25780f48057064431f8533003a0ddc43480670c7a18dc12485a301be0abc01540df8a66019c06d80d701b2095416d82f90c3630447cf85f1080a0efc79e83dd1396315c6e781128057168c0c8863f0a6600741bb886900ce087c2bc824901b2095498982db04fe183c15582f31c2246343fe85a70d6e0c44160903700562b945a58ef501bd00ae93e802b0a5a06e42658bf48583019c12488690af2095498684b91c160b0490d8bfb24fa06e2160cdcf139509861d38dbc83730cc4596942114e9064600e806704c24d5c1b68b8f009e019401d821f049203649868f6b032206e417c82551a4a31648e2888d033618cc91593a483734d5c17982b703720b0436b8399a0ba1a52160c2551a4a3164446819b274a404c8d941b98d124c720c8c01d00ce0db4130804f00ca00ec1248f891402087c06d80d701b209542d186ab03220be40dc8c5705823ccc1c586330f563e1418a827120590e2e27293088583)) (q (ReplayFast.packedGroup 6 0x1ecc12382230af211dc03484df04e605a41524287800a0a1c20ec58f0b3e3a6a143c7a1050e09cc32482230316087c160c5fd076a0b0476b42878f42095c111821f09ea34940348f611afa1f7c9368287182620cc3238245083a164a419c48b0b251f7e45f915c8f43192427a82570446137c26b8c0f0f4216743ef82e31826380413d47df873e0ed43ef47a189be095c19f8744849b062c7718cad1dbe3b441268d228d3f28dc18f8b0a8cc73b5c68f8d951cd20a3c2fe446188c2120c005452f84de14ba250c4a1118518ae0c58d7d021e226a305d3950c7618d42b341dd8c1618aa0d1c68f0a664f2c9e484df09ae349490984f50cc6159c8de81dd034645a2346c58f0d1a31e230bc5110f4103ae0d580ea8a9b001430b44dd8a9a13720c8c47703210e260408e6c832705540c9426785e6099a120c6d111110316062838880a3014412045618aee1582256c3391911116604184ac83bf077c22c41dd8d3e357a00ac1dd00291e86284885e81d7067407545e9851217a235fc48b1bcd193636b8b5e8c5b1934599449b862648ba1eac5a90b561c8a1cacd7d0d7e062a16bc2731a6e0a1a154c4a107290836134862d05ae160c3ed4087834e06bc043402f805e01c4154402f805e025437786f30e621cac10691f51cb50a7e6d1829f1b8105a60b48cc0854b284c15289f4873b36146158e9285ab128416a42a58b5e434c13bc1c1093503c613c827701e2402a14fcc871b6e0e740188e9c85330d743d08a6084e709cc4198299053e336214cc299052e33a2139c3d504e6363c1528cd68b031ab42c046e980621ba2423c1c5124920e61db804f206520d61008d9890670a6c14a829d1a4d055e13c815704ed1f7e6898eaf1b0a212c74945bb8fbe16ec8378ce2905f4ab4481893f0636242a415c37306ed20a64ca8a9b155a298c6f28aca90471b4c1a587c50eca066476e47f5876a0dda3f4c3770fcf14d49ba47e5870e170c20147df9a46223c6cb47d78bfa3b5a297ce65005105a60b488468a432a9c5078ab2848309040f845078c5a141a030c01100c108b6297822d1b5e14846d547d1818210223e4cd1d054e3b3a3e3cd7b15891a8619d82748c3f19fc0c1416b81821a84202416982d205ac63d46178c3e1dda0b9c17305420a2468245fd8bfa185a3d5c111189504360b2810c8f43104455b479d8d0610b23cdc09b014600a23c7ca65063229ca2fbcab116120c7c51a42c185821c1c2fb84328eef06a40d081828a0f19f408c850701d20b62185c2c705920c2c1a281ac81c716b42d78b0701c60ca4546473fa2420c6419389b68e770a2c66f47078e0e281415e8b0e8e0f0af44358a048df316bc3e340c181821cfa364caad14620c7c58246c19bba201235ccb25064a28fa358c6af0aa11a5635688b881eb064407a44af8672091c7cf4117822e48d220fc41f201e308c2574689837a4eba180c30114111a0e0be817703590a8e15082a31a6519f60078856810f021c282465f8cfa187c12b464d89762cda185c1ad06160e8a320c65b27f114be116852f0a4a3c5a318ce0303e9113622682568c572b6425e8ad48c4734d45a483191641185e50684cb158a168c56c460b8976131c56d4605848a095a301c98f133a0c744c845f7a4564a6c2fb45fd8992131c50585a3142917de188830f0bee40b22fdc65d102d17e654e8a6515ae24ac0f486d10e7517d686e933c8bcb249c5668acb14c62a6c36580af2205178694d8c0f100909861308da28bbf41fc00345d785ee001a2e4c5c91bf6177c2eb45c99bf60a842e445df851e07f46f545d799da07f466c45c9851216f60fe8cea8b6306345ed437786ee001a2c0c6b50d7a1b0452f456b97a609e22a1d15b1ece031a1bbc377073e41fa1bbc00705ea0dda226c0c71ece1a6a1bbc00706ee41fa1ffd29b191610921bbc2db000e0bdc1288247175e38048c6837708ee18fc24583ff14121fd42ef900f06010ffe2b5854286ef001c123918d04a2380417b8baf069e0ce400283ff0c86223431186250c4e07543728b6d06ee009c56243ff876e001410f87a5089a168c8f893e91f3e16341ff83771552323a2b6c88d03aa2f6a226c5330c6e3c642b3844c8ad716246e082a519bd158604283090435153614082951785152e67581ff1a1112de34f84b68a9314343494547899219da03fc07f10a914b64b682e71431140e51a8b45098a2d22231c4630f91139600c80c901d910ee807843a89bb2f241448c0289b31b74002860d0c26146c2ee41d383a61912269c6cd106a22ea25ac99f05de0b9c56f40cd819a32c20b6c0050db205b2169c2d305a218b40d7856b18a512860d78c52893b1ad42a8449b838a06ec471447d8b1622ba239c833090e11f44e0446f9cbe305c40b426ba48209ac18840a78146026c30e407780ee029a236c1d905c511ae5258b3306362c5a233c839105d11863e88979138e0c6c4db444f9d0a2bb202cc46b1399015e02c8056887f4f6490b43958c5a0b5a02bd029072a015c2a582d6818f171c063824480fb01f4445442d801a4daa214c56d0dbe3efc74f842790a61ae2068c8cf0d6a0342210c0ed04f90b8e4d0842113220b8c4c6442185de0b9c54c441d9ece35dc99944179f0a3d9c236846f0a9a35da097cc7103e23e240f9812f08e510462d790d287ab22c46bf43a381da) (ReplayFast.packedGroup 6 0xa341c142a3854611ba2bac0050aea4a642db85b90dcd15d636c85dc8ad7062c112867d043515a619780330eb63e3a02bc05722dd0a1e6c58ebd050d0c2e185856a834715a422281a28ad336942178cda8abf06348c291428467121c11945438422150a2aec14b207d15361d1918104f5152612a80668a830bbc1a5453b891614e617a8c708a0f19dc59645039aa22d5227ec2f5000d137616d8d5518e220321afcd5506be3ec21e5c4dd23962ee46c48d83190235646c387ed0795137674b8e611bfa3a4474a8d2f0efd135e3d5811489a7094400344b785da45aa257c1c71a1910ae7588e991d6610ac75c44a9a76a095a24ec4d503150e662cc8376856f0e6415b448f80920322214c4291c4e3c82166c2cd03e5122612a88288533095421a829882cf059c63e8cca82cf348c65681671dc511f636b92990bf62322237c7c91b210f666618dbd07b23cfa21ac1c1038e26421f1cf5307c63332214c5410a8a38ea122d299048902e605c8682884f136c43d84de883f1924591861a87c7372c4408f28868b001429c8548811f3ab4652808f1b090c36347868c85bf13f417482df15d1020604083450aea0c321f0c6b915750ef603983bc87b3220479343cfa7563e421cac49b097e13245488b8916fa140c2d78488871314dc9bf43879d32236c68b435b8b0211d2180c2a11bb1083e1078d9085ab07ec70f40f381e6020c254880a850f0a1c6c542c19cba3b8c7408f511b923d0c2b185e881db06b40768388850f37440fd8e4082e705cc6bc873b1b2908360e3820c84fb1b34277424f929612f44a742458d2612742a4412b982204aa08bc41f022d08ee2d88432845312f44f38b44841b07144f041d58d4207520f7cbdb0601075e5ed8a0883a710d474a4087810e4cca0e7c875110d06ce31482d4834710ac670412f8d5a1ac2086cf6108e10386097862e81ab12846aa402f958a131c5664025804a175c111802f004a166c1bb83e30b4616442d083d906e20354070863d23e2043425780c500bd043610f91f11ff617c4111818b0e0e198a070c2af23e2038419c834d072a01a2070c005055e18f412b833f0b1a08f428382f881ab00940178591000e0d3c2d0800501aa2e5a017c02f04a61fa401240d5804a00bc12987f4817f1ba49e9402f800e0092015c1ff1b79009601780bf06e20f641f18591005614cc01280050c1e1eb432a80d50dbe2f3206ac59b0a66088c10f800504ae160c06a82b10316068c0e780e11c02216a070c33f047607bc07683cf04f9035612b8005203e197c31581ef048902fe0128223073e02fc36f883b041a0ac4211827f073a03546d18db7190e337c21c80e1021a365206acc2b04023bf205fc005005614cc012860f005e166c12b85830b46088c10f80d50562068c0d980c7048a02fc2a68bd71c0219820d9c21f004a088c015802f0b46166c2c8800504ae035415881a30a66183c2c1833f0caa17fc13f8579073e08ec7b38bbb1c0219841db840917ae11dc31d881b27422e0c32784b903660e74269844e81ab0014299860f0b0640d4122854d203d00be0158533004a088c002802f0bb6092c2c585d908fa23541da853b06c2183c30a827f073e0ecc70087fd201e40d41bc918d112e19a424785cb073a074c69e8f2d1dfa36f46618ed9087203520e9c2011b4636dc66f84390ab900be017802b0a664dd2017c223004a074c10f802b045200bc0c58615067e182c13f839f0c0e382c0b48bc1087a21b44b7402f8c2a4e54299855f2366089c13f84df09ae058c247824f005e36d40eb8d6e84530ac430a93950ad214cc95182570672380421441d3804a074c106d343203d074e012802b0c2a1e2412b833f0c1620e20d1c5a10b2208341348e088057001401585db03a500ae10f80250572407c15982b901d200ac12b8717000a197c81a824480571c5c45f91b90dbe21442138fbe804b00940d185a10b22001436f86550c9600949da8005034616442d086df1f7e067432a82470672166c2d1839f11a647c49f493b10be2163491f92ef00560ed403485790452371414185f88453172461585fd1c3900ae1ee84b709b5009610f82870346168c8f88ffb0be24fa42cd85910b42088c160835b000a19541cf8baf03161c1c012822906e20b543eb82e31cbd00960128e5f1a2a064476140258bfa009401588351d110d6e12b8ae707ba0f8c2038257000a4ec49ec83b7240235a43ed86be8583095c19f863b23e23fec2c6823d05822ebc0c583558e0e316a160d1f10be20764171839f07c62ebc1ce8e5f0b92188c1f0873e850f19240d185a30446087c1438baf04e6062c160429f8766456a143c1a30b36095c1138223043e0e7c1ee83e3175e09cc4208eeb053e17841aa41a383460a1c299800508fa3c642c786551645068e0d18287043e001431d8635175e0d6c19c8fbf04a6182c2b3819f0d0a1b9c3068379118603c4141435b8a66087c002835b049616642c585d923e24ec42f88ffb0b1a2edc26e82e308dd068e1438223000a122c31d8635175e0e1c78c81a30b1e1a14373818b06f217f436343878b3217648f883b10b190d6e0028f1904ae163c3428998854b0e1c2534287850e162c00285950bb6234a143c005050e1b7c15282d78b1e31e2152c2870dbe091c2bc84f5054a191c1ad856505ae1792152c2870dbe))) (q (q (ReplayFast.packedGroup 6 0x4f64171805d00b6036c06b8609163a036412486290c9200a408c80e3042a41942134091811a036c06c824900ba016c16d80d704aa0ecc1da809105c60cf431486090052026423880e50dae3dcc30686130d0e129c1128243042a2b840ec40e5884e4f5426f40e3a762493c91f409987ea3ec2048c08d05b6122c1da83b300ba016c06c80d7073e024423780990c1e0ae204cc2490131035616d83f5084e136c014826724563fb422785ff096a213c829852c81330b6c468827f044a28ec15884a70846026430b83ef0ac22f1400a409989be161c62a88010c0d024616d80db01ae024408a83b101c9024613f80d90196058c087802900d64b9c0488cb3234a368a048cc2b017e321a046c2db01b6035c02d805d000a0264046860f0c9246e415982b9258a122c13487aa811b017402d82db043e0244046809901aa00142d085a30af2036c06c824901ae1b9415281170c924f6438580e103be11bc0718c5a83bf0ab407282d309ad045e002805d00b6036406d80d70766122c3fe86c50e2e045c15882d30f56482208bc00501b2036c06b805b00ba0ab42da846f10f6109c62d800b06260a1a06ac00504da09ac37286b7184e3ffa04cc08d0b42168c2c88005043e024416d80d900b6017412a846d05c6230c25093cb1ec20d5429782710c36234a046c005043e024402e805b05b6036c06b8255073e026427a80d50a3a14cc29a88bf0e2e46e4046846d05c60e8c2978564811b0b6c06c80cb05660ae496281df02c601ac97a808d10c90356002805d05b6036412a91b301a90266002821f01220b6c06c80d700ba09542c7859f061a1b5c74d8515107618543068685054a045c15482e28123001412482db04aa42c427f8509012216542d2409180ba001402d80db01ae0b6c06c8249231a1824014806b1f12147c858850b0a1213fc15d918f01960e7c43d85a30132107432488d3076a399411680b9023209ec23882730122109c38385fd1b3102e615982b9258a0b3c05c8c56883b0174002805b01b6035c16d80d904924634304802900d642c427f850b054a3e240f3857904aa032c8f8827f251e18c431d83b70f96315c0718395195e36646368ee881c749f412a8a2b01c6118486942cd8d6a1ab41bc82cc83ab1ab416481d486ef194c36684bd1eca42d215bc5e309e1007600e82b70636172a15bc2b713610bfe01288d0856f178416d801d056e286c09085cb06361b5481c8b1685af166441542b78bc20bcc2ec416d8c2a1b5c16b88d0803b11ac2e4801d0dae176430a816d120e25bc12a8a31090617742cf841d05b60bcc1bb90730dc619dc00884b9056d05b62ec85c9003a05b451882ff05de25ba17fca31262a28942ec85c9003a032c17f855b147e00942ee42ff8ff22e5452486d70c2a1d9c3ec87690ebe0bfc2e889fb0af2101c9908719077212e48ab8a4c8bc3172400e85d911a210762e4801d0bb21854002841c8bbb18542edc6d7153d176636485d9144a0c6450545d986360c9455145cb94622c1418f8aad0b92007400285cb119e167c2c786550c2a001c7b945cb8b92007432d8b370b962cd451881bb160a14f423545cb8b92007432d88150b962c9451881bb0cae1b5c582831f155a1854002846b153e12042cc83730d524c541bb9061214240a43dc89bb14361c3460345cb8b92007432d8b370d6a28c4582831f155a001433d846b25b62ca459a8477024e286a2e4c5c9250a28c22e4c32917b907de7ff93d903ed16de62c88688b3701348f64575804a019a2b5c247000d03ae2ef84d30049025608d8049001a03ac0bd83e680e301c439986f10f9e469c04a8323234500de05381931d5a029c0218e93014e19ac2b58575043a361401b87ff0ac639222bac0a3013a029c021839f21c2465a2b5c193044a029c33581630ad61224652456b8aea15ac053819300863a8c5d18577010a4b546be818b07ea166c61683d28b3710342f7859b233e3a3a2cdd19323223a922bac0a70aea3a9a2c2d0930ff115d60c9857521ee2c8a2bac4d51646189c406456b832612a60118f72891301cc62090f521c511c633e902a814f029c238940d05c5029e2388193000a1b5c31486450c261834244865d0cb21a1c28680a703da12a433e926d1b02028c2b540a78c52029c7b088c2895340dc2ba84a889131b5c31486450c1a184c0c9833d08e200140d8851b0b0616cc2448c6b21f61614609924f00324b922c2c2cf044a028c04d8d80891318a419e80a71186069c0cf81af0c3d11c60c988d0875f11c41adc0050e6e16720c9c3af1ed6168c0338193274a087c87d824904464c342cc804306ee50342c7859f0af200142c2803b24de0194154804b009e12247f3835b091a21a44d18eaa891309d414184888b2b1b5c7ef8e9a8b0b16640218377000a0c3481b446f8392017402d8680875f009404e83af0d1e16121d7c0050b3e163c2cc804306ee3a6a021c0430b4649640218595004a4c2c81b40438b36010c29b846e8087166c021849d0a6e4dd2021c59b0a6e00143c48043014a13549558f7b21ee35f47b087a922aa0fc4112857723ae08d42d883af0b6e494410490168b6f14dc0218f7b0f1213546168c091c4643f22d8c4090aa2494460490248b374c9c9d493c48b2b168c1b94593843a1812011c6ad0045162e8f5874488df029405186e28707) (ReplayFast.packedGroup 6 0x2a8c0938a9a85a311dc0c583f502d2241c524866d05a21b345284059800e175c02c8bae86772e245c68b470a2e295a19cc49b097e13242658b8a862f09642ff80f701990c4e26581bb18623f149df430b8426490c2f542d7853634c216ac21315c2007c27242d3863e347a168cfbf0c7e1a62167c0f120790b2e7c492e527010af62e08e62857709542ba42b597764a9a156c2130396028c28742a982c60aa44ea883113290aa607f8101158909be008826f1b010a961098fa2846349cc53041e585120792066c5d7056902e614a8281052e3352050c28305de0d041b382130682028414181bf04aa49d496487670fb21d847e387650e1a092493985af0da6032c15e82fb000e035c00580db08920334243855b0286173c65380b9033222841184283933a0ca44b34271866e1be2136c1cb05f109ae0269271001640ca095c12b0d8109a6060840484cf001c1a6800280eb14a403a424d8396060a121c6750a4e13ea116c52901090866005805e842b0b2c02a41df95e21f3458941d985e6230a0eac4f30a1a159c34b41ab858a1e920bbd3dd1f0a09e204ac1ab02ed02460488094837314a47ce41b3898615720a8c4c702a104662d1811883471af40ea40a785b6029a0cec27f0ad9037619e80dc8337071486e416b807205aa0c4c46316d905f619d8c3c82ef0674255416786823272089c191022505762998b6482b7194425e849282b3134443841518382120c45d4119811e0462097cfb11652355208cc2d7119a167c2c78e9b05ae04bc08c8615006e0f82097c599119a167c2c7859518b50466129825112a215e45ac882b0232088c25c812f147e50343c38b5b097a2d5a097c4c916a9046636881c51fd21eec3ec913f048e2a0208bc02526e1045606987010ed9043e17b825681cb0b546d540e381c636f42918da281c714942988efc81c3170c0cd87e500cd0356129800681771cfc30140b99a3200b465340998ca212f460f4091812203648f540918d66088c5e7408da03e023406c8090811b02340338025044a05ec0ba80b90f5d023610f821d276a089406a809907ea00ec048805f009e2eec81a806701c2092c05d821b06be02341db40bb800a02ea070c22501aa02641fa809100ce0e7c81a8f6104ae084460582d11aaa0a0c1ce409181aa3d8404c803b00160724048926f20120fd460582d104a2355475540918a6603547b0803b001649bc0e4900918160b440c481ab00ca013c6be8099000a094407084a70122183c17140e181aa3d8401d800b24de07248048c0b05a206240aa81ab1ed602649d08d5501210356002817702fa03542c5800b261a3dac1d884e081ab001412a806717761d1419f833b004a089410d80bb8a0214446a6409980760e24005805f0096012404c868324b602e65e891ea81330e2400591990132009421f409980760e24005805f009240d43c485371836001404783f1276a095c11282390aee19542d840919ec202440478f6100764c34032806724de013c05d815302aa302c8c88119085609fc1e5409180763064047930d00ca019c907848d023202ec23a860f23b5023e0058024811b002c1da8baf04fe0e7c1ce408580621c9a03fc1a31b8501ae20083b680bb43544a3405b97c22f8a005c4d30015016619c80db01ae19fa009c5190615002e00580131d55002e00580158a160924858400b802a017402d81db0026036406d80d704924634304802900d6002c10f80cb011d002e06c80db049246340ed805d001606cc112805b01ae18240148f890a3e42c428484ff0c52073400a8eb7231e004c02c841f023211c42fe8477076a3ddc21d8b652761016612a8b2905624f2c62b8bfe801701740ed805b01b6035c06c8249231a182401490b109fe0a9428481cd1d6e463c0f3801304aa0b3c0d6807f0fe2056c0a883a3165202e4213815d10360164005846106263ae202cc3951d110056124805d03b6016c06d80d7231a182401490b109fe142c314827f039a3adc8c78013083e04641da847104e618ec40d93b10cba1a1c2f9908b0bb2397a009c251000a023406d80d90492017402d82db01ae032c04886491ffe4f6438585ff013209fc9f781b90c1e00540098029248208941028085043213cc07089cd200201641f182011b7101660d282ef00b211e47e989b313c621141bb405993da27a44da831d06ed005607182db0122192404c860f011a06e438593d91ffe036c06c824900ba016c06b84db09be05640d6801514020f5c80089cd00b2479c04380e104321eb200ac2db0e1606e426d8159035a137c7ff824901ca0fbc2828267002a351c4d481b905b61c2c5ff80d481c7024404682db0e16036c06c824900ba016c06b8c5717fe038c1db83f51f1213746b140e3811a036402e809105b602649f786e307e24f6406b8a010812036c02d8c5703721c2c7ff8249021e03bc30493dd0966351c928831701c626a40b3849b03fe3d3a087c08d01b2017404882db01324fbc37183f127b2035c500840900b6036c62b86490c1e06e47ff8249005249041e383c90caa13cc325812f03ce038e071816709363cc2071c25508c20e5476b409985b6024432493d91ffe023406d80d90492017402d80d705c618246388b1d0aca00a40718099114a12cc08c8747044a3994042870707e2200412690d50349038e16d80911ffe)) (q (ReplayFast.packedGroup 6 0x51e00a8161001603640e482550196058c16d86291cd600ec01e8fb1025e4b7413f906500ee06a4100855b04c22ce40a392be83530f640d4823523ad06a60718cc31cb612646de4015802a0b6c00581610c5239ac01d8743007a00347b580d903aa06a49d08249059506a616d800b0c5239ac01d8743007a0f7438f83cf035221a4233880f1c15075600586291cd600ec06c81d6802b0b6c00581610c5239ac01d8743007a03641f78215002a40a424681d51ac5005616d800b0c5239ac01d930d01b207242ce90651826005413d4215801618a4735803d0076003498680d9039209fc594906503ae3adc15c83ff199208545de8388842b002c20b90a710d207be2338e0a83af16744614161849205820eac1d51b2506a626881a883ab12040c1847282ef27441778b2e82c346340154145861a185434a88d68287188c5588aa5063a2b62083c033020e3e3a059c9850166050c0598985028a3b0c1738a65165229b20a2c6df01660b6c3d98a95130a27fc76182e714ca29b43e68a731dca09643e1414385de29e2059c1610166019a09dc1bd0f721eec38686fd0286066488640b382ee29e40b08917130a06f409d847709162a3c05984e90f721c3485640b3950a02cc0ea89fe816712e426584bf01662a1209dc13b13fe2a140f7817714f2058448b8985037a075c27687b90e1a085417b82f514ca29b407f8144842b26140bb8a790dbe3a9c23f883b151d075e09d89ff150a05dc53c84b9099612fc059ca9501662a4209dca8502ee29e409d81d583961b7c879815903ad04ee0b08917130a06f454281ef09da1eec37e87b90e1a05dc53c939314da04840ea808928262a3c09d8f8701ee08520f7c01b0da21b345498a950b2e07ba0eac161122e05dc53c87d503a90856545859d1f3505de0bb8245151d05de1198a65130a219c54181770c4e122c86a821515163e6c1c281af04764b6c54a423b897a2a1495a8a90842b1b540b08917042a2612119c98502c2219c5418177003600941198245151e08ec54a86d70cf61a5c25c8330847726140b0891710ce2a0c1228a8f004a06f40bb83430ed21e543b2870d150a029461f8161122e261425c84bd152208ec08f8c0101ee4082122c98502464ff211dc3c502c2245c00d848b072e4ccc7cd8e2306f62a2c1f983b907f108ce13f898513fe01a4060417782c2245c4c281bd1f521da43de823314ca1e3c192832713fe2a540a981930dae455432e80370cca23247de90ed0be24a6c326863f078e12e436a81770b723fe484384ea846708cc54986d31f521d9c3ec87690f7a058448b8985037a219c7fc8a83097200949908a95063a45f433c8a7315222a148b8909b151508ce4c28161122e1b544338a83004a4dc4545821581621f120f7c20918bd075e54a84bd152107561298a9282c309540b08249130a2a4c17788b30ed21ef40058233150506a61e7848c83070ba47e4416b8552292a0b0c251049229e2093d0f70aa20752079c149060503967d3830302922952060c0ff1a3d025602a807780563aaa02dcbe300b60392015c02b03f60804717402b8056358202ac5d7000e094402c8007069e0b6c23b806717760e7c1d983b5004a025402a80c103160fd403b863f0f8e03cc017860681e70bd411d40c1800e01540338025012a0ecc700834d000a00e4085839d02d61f4406080c525aa401415a92b506721b1a03bd0f725aa100c25683e280ab0014003834d00ce0ecc04a8077076a00941a7805901e6060c17a915b00aa18fc7b182451fd62eaa079c005000e0d3403383b3012a01dc012915b03521014204856f01e633dc11240f3812a019c1d981a9080a102425186b7004a18fc46484da80ef38040338039073a05ac0d38179018a0f7c03b409580ce0ed401283b3000e0d3c1a6812702160e740d381a901e602541f3863f07621ff41a284a4812b049c0798059000e0bd4003834f069a0e740d4801300ce0ed416d84770c7e18e404a81d681e7001c1a68127073a06a40d3803900ce00945dd8e0100b20b6c0b0863f042a122c13a86c301e605540f742758072017c35e8f3d00ce0ed423b81d78866094c0eb4215834e00e401284fd04ea157c0a98bfd03df492403b41618d6e1af400381271c02091c129821d248649dc0b0831105ea09e20b0c1270072017c003834d073a06a40d383e704a6091c03b810b00ce0ed45dd8e0100b20b6c23b840102c23cf4267849f0c3607ba109c2130429075610981d484cf084c133441d842610820fbc21303ed1006109854c8027084c00940ed842603b203bc21300ed0fc6109879c833b084c0ce4189842606221f4c21309ed0f9e10988b68747084c1d143e3842623821f0c2130ae10f5e1098eec8797084c38143c984262e821e3c21311bd0ec610988dc80ab084c02a40038426000a1cec2130f5d0e5610987488713084c40d43778426205a1b3c2130acd0d66109858c86ab084c2aa40ef842603ba19fc21309c10cf610983e885a3084c1f341b184260d620d6c213036104ce10981ac824f019c01282250426001c1a681270006019c70082d109fa122c09942d1846e49aa093c05900ce0ed40128bbb024e2f2c1f785770449049e003834d069e019c1da8025024e0b4211ec23d2601049e10984b908ee13f431f848b1756484c23e906502aa2f6c5638ac51592) (ReplayFast.packedGroup 6 0x28667381fb19f100565f48be50e0a08046d98efc8023023c033824904a209542ef801108ee15e404a804d03f209ac0f892e90dae09cc21a8299055a005411884110141015e09d878c80230254047823d0c760d6429981db0c6a0d9c279854f00ae013403280110216466403382550492036c06b93c903e203742464057809a0194008810b047a076c8cc808f00ce177c12a937704924e0485881f10a12057469283ed0c76062402b848c819b03346a78d3108623512066cf0708963d22063c41d019902d636c85990d21026e3669018803b007404d9165028a26ec4ee81170652435204dc01d13ba05144dd80c701360c744d88211130202d4257812f13b60cc47f4819b002a23c2063c0b5028a43544dd409b803a27740dc809b028a26ec00a83308137026c0a284af137600744ee812f13b623c405a8c3f210a0cc419385af132a26040688d54816b00741a2409d85a2019204dc579044a05144dd8089013a23c404d90932121026e04480b5003a2774097809d018e026c0a289bb064e0c744ca89b102a648ac332830f07a6099422640c791e2051400e89dd025e276c4e981ed221219e488940b5828a26ec00e89dd025e276c05a89d30372209a05ac089025e276c0638981016a027447840c78216031a0a2c251003a277409788f113b6091c4c0915313a904667b5833e81a300744ee831d065226c408b80a782a609943f9401d823200747d880a7006e045c0348342814f0464003401d814e272408c89bb025e276c00e82db16b900760a288cf0cba4c8425c8119137600dc068801d08ee409a0a2c837028a1f9c1cc4119825e276c08c855b014e272208cc11905b604bc4ed82f504a226944788247130202bc1014119a81a045c09789db13aa43340a488f0814f051c08c80a71361051e08b8147036218544ca89d5099209444dd832521a9051e0a3811711e204bc4ed8615132a275403482a91a3e0c944dd8149848e45444c04147814e26c40d881198cba0e7c05181191191029e0a480a3014e1b5c4ea8147268626ec82889d909760cc20a3c149028e26544ea814901461b5c0b8825113760c6481384bb20a227620b8c0a30dae11dc9b6880c829304bc4ed86d1022e05240d88615132a0aa44ea831f099205c20d8c23b0bb5051e47886d7073e046441b8fbd0146276446481c50cf6275429e89d6825f094c10482db0a92095447889bb038627540a3812f13ba131c88290270f6a0c747e389b104960d7c4c081a903ce06c2097c12f041326ec36a825511e23ea43b487bd22f211dc4dd8fa90ed21ef4406854913761b5412a88f1038620dc104834509d9082631393f70dba19ec10486130a3606b21a2c1b913b90d0e1548d1282d3062c0b440a181422ada188c22721610ad606c82b4861b3a9c2228d1286170dbc1db4269800a09a2181c4ff0a16189420f42f98dbe001a0b4c169022d0b66185842485ab460407742cb829244ea13ac3db10b1017e13a800b007a017c0269308858700f403242c1809a0192156ced91b2a0804743427b87820dd213ac03d24de177c62d426d8276019210ccd1f1cbe0a6c1428d7280cb086403241d58d0a0752130cad712561a2454e4245848e086c0bf423b873e0462119c069174a344a10ac19b2679046e08d878c83eb15e428941d3870e236c0e941ed9376276c478917f13a5075e223887e802709fc0098272822b071408a41d58d1606b20e7c1e90fd61a9c16141c98246437a0dcc4c713a906c683e89d2822f25bc0e092cf0362045c52790a104a2091c48390dd13f506c651892cf18fe25ba08bc253022e28c412a890704960eec4fd41178362292412a81b9022e28fa0dcc48712dd06c612a8907016228c436a87c512dd06a612a811683273804033848b23c5060636f8a5a82ff0094112413b8092012c1f84131a43617bc865410d827613a2074c37903e9028e0c980a28193001428d40c38906208200dc2270036160a051c0a321f6087405191550c2a49940518153049a001c01b40a3806e18dc002860d0c26185436b80a30186160c12381ad03620be434381ed0219030e0518615018619f411283e10435030e0518043019218fc36b8fbd000a19ac0b1818b093a1a1c1e38611079a3cd465f8f2309123be2051c63f0c6e1b5c7de8005013a028c04d80c31a1e38049ed40c3813618dc36b8fbd014a0f8c10e81a90c2a184c04e80c90c7e0014306932901861a5c1e3818102fe18442c182d5039d030e36b8fbd2652010c30a861325ce029410e81a9013a032431f80050d0e14340618131272646b41608813175e21d2061c6b7043a026c051809d000a091c06182f9005207b435d80e9118a164a064c56b019104360c58f6118160b62064c10d0dae032409881cb21e62032098c6870c2a04c412b81a9031619f487841318c2a072404e847121e1043636b80c90d2e135440640c98c7e18dc36b8fbd000a1834309861502620be4136810d0c22160c8658bf7071a010c1288471019220e47e883ae821b18fc30686d71f7a18dc86586150c260014098826d05f206b40d88687071e0e4c128824708e203241e582ad021904c686581310c663e142c1929b035a2ed416c41a984461362009c01317b505869058f750371051e1b0880c802b09440b08015028e002c06c825505b604bc3148d251cd6092401d90b103ad)))) (q (q (q (ReplayFast.packedGroup 6 0xb8450c400f802e003c03240f3803a0bb41738a9a818f32940b28e868183074c689409385e2031a012c09305ee03cc1a089bf0dbe01e401280c1036103f69a288628183189c0e088250be9009604980f3068226fc01281c1000a01e412380b3018225c42fa40c185ee4374618933d02da269a049c0f3068226fc0128079012603045068a5312e2048c99e87b90e1a12da060c025068226fc0e080f3012601e403480c101fe2b4c23f81bf2679030603c86d1068226fc06082db05ea202457b8689036103061a089bf1a26030423f8ec315a503061a089bf267a1ee43dd870d0dfa44340cc813c812703cc1a089bf004a070403c809303621b7c060829310762902060c2f5275e2872049c02500d203cc1a089bf038201e40608247016604542d1809301fe03f468f82f5063e02bc9d7871d15c612e49db4093848e02cc07980790da20d044df81c104c24374049853881fb0d044df80ff1d86344a060c02501e60d044df81c100f206c406090dd186103060348341137e06cc56c8ec3275e030468940f3804a03f44af80f300d2228c0868d1e81e703f44af80790da200944848341137e091c05985af025e256423f8ded0f721ed43a680f3127a1f3449b82e722ed03ce3a983230ca60ccc079862104b21f0c49b412f80f20d044df824701660a4c4a986df05ee20ea07ec12f0cba060407e88ce830304bc0128341137e070403c88a31256091c0598ec30b5e05ac07582f51f5624dc167812103d20814117914b0e7904be0d88025068226fc03c812f05ee0bfc1498952825f24f4484806911460b4c4954025868226fc36f80792686009449586d1048e4ed49c980b31d8603ac49b85af0526254c09781810146481c464848b127a193c3fd8958825f00941a089bf0396091c0599393126e07a49a1892b1d86257c08a8159014a256c097893d175e4192097c25b04c60c82012c341137e01e40338005048e009405980af276a0b6c9c986d1037a1a2486e94130e3a2bdc25c812f030e2bf48be8af88367296407f8ad8821b2424195892a81830bd450e8afd01822a7203cc1cd0dbe06cc0868ad700f225740dc8a57036e00144f28ec3028203ac17a81e715f62e3438c81210cb60f1c30c86110e1e1bf40f541b38372295c5c4814b039a043456b807912ba06dc4f288791d86050417a8afb02420cd438d80af0363091c059410d80f225740dc8a57036e06cc5a382f703ce2e3430a81b113ca2ca407e8b6115f61a6424382e7097204320f3c1b3168e01e44ae81b914ae06dc0df8c30837306e403c8066837306e44f241cd83662d1a0dcc11500f225740de81b3168e06e45c68159171245f40dfc7bb0dfa091c7b480b2837301e426a80a5004a010c1fa41b3837201e603c8114828301a443c8d12827f022485f407984a227945a381bf039a2e2403c8b8d0daa07c409f8a57107e1f043b58540827f028c993407983e207345c48651168e1b3c33589e5037e032c0f3834b0eca1da43b1870d0ebe1f8c0a08a5706760ca4262819d036601e409f4141968e27940a080f7107a12e433b41cd968e073426081f903e2497a0fcc1f915ae133c3df41f983e2130452b8b4713ca1b5433941f193ca121c0058b6083db0e141df912e837327944ae82ef03860d040dc8fa90ed21bfc0f581ed0e220bbc4ae81b903863ea43b486ff03d60d040918b852672095a0f6c2572672421a0f5c95d1f0e2dfa0f3cb47039b0bbc4f241c98d3a1a942ea41b990ce2d820d9c19d0eb2124486c41b1839a009425440c1865603020c0c0a3278905ae03488a31a2504be33d80a326750456097811516660074177850306b904561288957048e02cc057812f16aa094c5b9855b0b5e0452097c01d03623b0c0e0812f02d6255c129824716e602cc36893af28262bcc29d8b6e82d70944097c00b03623b0c5998fa90ed21bfc00e81c104fe255c0dc84b9030206cc5b98291025e161440680f702d602246008f9a836700740e081b11d862ccc7d487690dfe06ca0d8cac503920944129824712ae2dcc0d880b3015e1c749a18c9883932b1400e8b33037e0bbc7d487690dfe002c4ab8181037212e40e48c9903522dcc148812f101a03dca018f9a8393023c99041b9803a2ccc0df82ef1f521da43de86d509d906ce0d48180836306c43d889568363032c9a180fd0bb906064ab8f8716d50466267811681fb0bdc30a802503024eb2041c6db0396020a06dc7b70fc6106a041c24721e501e607e88031aad0036006801703d6187202bc5ad0da2450200ac39f00ce03641cf84d30362465c0d9807907de0fd402b80db10d2001403b930d1ed6046411e80bd0712005202bc869073e020c22c84a317fa0e2402b801480f306e426981b1232e21a40e483d100f215cc1c4801503b709ac03b41c9803a2fa426981b3232e0364065820105da0f620dcc39f1ed506ce008886883634e0411e8076834f0b5416c4187839605543c38175030d00a67008bbb007a0134014419d98663f648524189829e066438e417b8332053a0a4c1b30d4605220bac0d902ea05ec19e41718cea0cba0b7ccef05424bda097c2ef025d057618f82ca82a70cac0b7414988f607220a3c1a704250516312864a803f007c137413b9fb60672097c1bf104503761cf85b681af337c1008d3c81a30ce414340a19a26028410081ff19a5) (ReplayFast.packedGroup 6 0x8040664127a5aa049a15ecba50bee347a028c2891a01001600282bc802f005c028408d802e0232013c017004d009600b802482d7005c0b541a7802e069a13dc00504f5091600b8244865b005c8c04193802e064a195c0050f3505fe00b817e824f00140934329800a31d2133c01704cd017600b805c821f005c0874321802e164a043c005010d093e00b824e841b005c106430f802e211a180c01710710bfe00287d085fb00142c042fb800a0fa213bc01704ed0bce00b882e85e3005c70042eb802e228a172c005072908ae00b822a85c3001433d42d9800a195216ac01724d50b4e00291e685a300142d94257802e095a167c01710210b3600b88f48597005c47d42c7802e2072162c01710310b0600b892a8567005c49142ad802e24ca154c01712490a7600b89208533005c4964291802e239a143c017127509be00b88ea84db005c48d4265802e23fa131c017121d098600b890c84b7005c48f4259802e244a12ac0171229094600b88f28497005c4a24249802e23f211ec017128108ee00b8954846f005c4774231802e244210dc0171211086600b89468427005c4b0420b802e2532104c0171251080e00b893083f7005c48c41f9802e23920fac017124d07c600b890083d7005c47b41e7802e23a20efc0171269076e00b890483af005c47141d3802e24e20e6c01712c506fe00b891c8373005c47641b3802e25220d8c0171285063600b894e82e7005c4974171802e23e20a3c0171295019e00b806681030d4c80a853e80a308d4166825705e20d341a7805125de02020a0c2bb264504c601c81b1076d01f61f5807d07e903be0de89b8808f04c40778079139e120c753920f008e051c0a0817111ae2da20b8c0ef0262273c02381470282291403c86cd1f6e40e4191812103bd051e07793b4808f04c40778079139e120c7538b2d008e151c2638a4516d21b5c0518a5a8263273c09889cf01de1b7c0a38b6905da2afc30a8a2c828f273c03c8147148a040426481c102a21edc7e1887d162605c455f87cd05ce2bc20b8c2ed139d051e07793b5139e04c61778b2c81df051c5b489cf01de03ac16d807905ee18540984147939e03bc16d80790906131c17b850682631a6425c804681df273c0778079157e040c16d8483277103be83f8b2c81b308dc10883a281af135441e40d585c63ffc2b240cb838a443c7c3406380724d94031406181aa0aec03b823d242d002e001800b190e03bc63d80d9197e035c65d83a1088a1e2c65181310be20d8c0658ca505560edc432920509a60182098c003190e036465f80d719760e840778c7b10963312077c0d901ae2194001836300761c8206bc0d709fa3d9c43240e3807609b2065c0cb1985002e0058cbf01b3015406bccc3194a032e1008c868017032c652800319860e9c23b8363190e177c655800b107231ec2228300819704e463d826b198607fc64a4081828e020409940c7807e10e476940b9843202e468982a1051635c200bc00306c6002c06580d91ed6177c124825100ee42c4071826b26ee46342848017002a4f343bc86f5018e364c40788971856086c44f40c7a79a1de437a80cb194a031c000407b858e3f3202cc483138d011e24185068087279c5a4404189060452019c627026100ae1b18003800601640ed402983b600662ef800b175d000e01f803d0582000c2b58076802f035c6894003807e00f4014801902e600ac075818704ba0b0c00b80490096001c2ef834d0016000c12982250bbe002c02a80071e6600cc1f2802508821b1a019c5df00160104021815507ce1b1c2eb87f680570b0403b4019803200ac02a80331e65006601e8477005613f42eb806505f200640d192810c8500ae0c38076805300fc0148187005500a601f803d140200a46c28cdf1b6236f402a8db9074a061c6b080470bae13f40c68db703ae3704940801900c9011e0148d85030e358466f81730bae36f45008db100aa36e46bc881f1b6e03ac02f8005008e14dc8d085ef114a0f846a6800b0e6a095c5dd807b0489011e6dc8dbf1b7a370435588c90cea29a427c402980be00a415081731a260974019c2c5231900a6002803304aa00a406a80768067017c500818704ba00cc0d980771c5e3c6c0758055008e151479f8f330a563e3c3928729051a1d742ef839f00160dfc3f78fa104ae2eec1fb8f2d08aa08741a0834d091e03bc8f18cc31e8205940b841b3806614940fe8dff1f1e1ca43ae85df01d638c402f800b04ae2eec10e8341192a0594196832f05f619d412283e11c65061e01e82c0807f368c01f8e511dfa080497a8e93030308d427e918c807f00fc77f80eb030100fe0fa803f02ea05b201fcd29030200fc6d180330a563b141508f8f0e4a1cc48d38cb30ac6082c11381868363013c032418780aa4bd4737859a830306c4749403f9b4614ac17d8187036606e401f81811dee0ae440241819b463c0469492190e521f4c749829d056d00fe0c08cb3007e06e47498da303f60b0470b41b9830e060465986eb1a5206cc780818705f606e477b880505e646d20dccda324321ca43e98c4f1d8906ce0c382fb0be206c474982ab177e4bd20d8cefd0402368a0c3ce7105fa3b120c0c2050e5d05b601d842d00c904be87e84230565009e0138024821b0434503896705ca280a086c10d12da0b744b4410d85d6)) (q (ReplayFast.packedGroup 6 0x24a061c257046a029411240c182ca2fcc0048106816b0bf416940a380ba192204dc6fb0dee1d347e381ce8083026c00e81b1038a028c5988f870dfa1eec02081b1038a428413e84e916722cec25c8141016a196c31640a3836200740d48b39038a028c85080530f721eec0cc80ad01561c3437e813d019e00b445488ad022a03ec0a78ba88147010400e409b803a06c40e28b25090e008c59d86cd013619b43dd8b310dfa034c0578a7700c22c9407e8b3880fb2ac44c882a900c22adc03e80b10da23c143dd86fd221901f6557821f061e01f40308ab70b8e2644556825f213a456c5598ab506f6048c23f90a10f721e8c22d840f156101f65558061156e156c555899100c22adc0118ab90d9601f43c287d91f7229848ad837b156212141d5407d85522aac0308ab700462ae436587bb2031018e02e86d71f25008e033805d011e232445f802300aa2e3a02ec0c3018e0e248cc863f0036017430a80a300c60b8432080690181018e06180c70712196c31a81d52332006c30a80a30236018c03e8fb502d1018e06180c70712196c309863507ae07548cc801b0dae03847b583e300c60fd2063c01b010e4b52061c08700364b54043801b0c1a184c36b80c31402061c09340c3814618540618069078e1b5c27e865d06ee019c00d805d073e0b8432080f5032201fc0898bed1c1e30ac06f40c38c26183400d8615083e021c87b40759c1a111497b401b8036017430a80a300d2347c0018363088a031c0c98ed48037039403a80d50c2a028c03480c3019a0174081860d0c26006c168861505da344c31f82f5069a03b443a40c981ba051a03ac0e501aa183430980c30192006c16885a70972017430a80a30bfe19ac07882eb03ae07e412882cb063e02dc0dd84e90da2434c3da84531f8e1e44873807507f503c606a860d0c26030c00d84b9014603c44b281c5020903c606a860d0c26030c064801b05a203c44c1821513bd03c60db80d5097202c482384e881cb183430980c30192006c02e86150146039430686130186032400d8615014603c450989f50c2a028c0f884b90ead03c606a86150c1a184c06180c900360b442d386bd097201742ff8101036a03c4101820904c20cdc05b84e90da21ee43da87930f461e7c3d3837b08a210340fa84cf02e63e0c0a4811f08ea0a62078c1b501aa183430980c30192006c25c861501e2299c082d0dd09d103c602e84b90311035602e848301aa184c30680c30c2a032400d805d014603964b38291133645444bd40d581aa033630686130186032406640d58c1a184c06180c901aa0b4405184770036185435e841f0dae0d340728119034d039630686130186006c30a84771a224bbc05180d500ba03941c5806904ba0a2c081842f173225a40f48df281db03c413c8c67065a03b206ac05d020a030c23b8d110c1a184c00d861525de028c034825c81871a1c02e861501461b5c0d683c70712189c03480d51d4e344c061810501cb11e4241897281ab185405180d500d21b5c34381ad0c4e18941c485650c1a184c07282970502055c12381f30a95039630a80a300d2094c25c805d048e07cc06180e505d62e643ab93e081cb352c0ff8cf481ab184c34386d70c2a05f407286870dae06b43138389078e017430a80a30a4211e406a8ea681cb184c34386d7035a189c1c483c70aca017430a80a301ca0c64192817d1452285c16e8ea708f608aa072c6870dae06b4313862507120f1c2b2805d0c1a184c30a80a302fa055c34f806904662e94140810d1a0e0c7c23d89ae80bb184c30a80a30dae0094072821700ba05ac0ae817d0bed05ae0e184b901ca1b5c02e8615004a0f1c2b280a305be08cc61f816a8387039404388c682bb05f413a405d810e039436b815d004a1834309801b019201e405980a30386086c93e805d21ba1d5210dc1c3004a028c10d8c3f1469070e3068613019201e400d80b3004a028c13d821b146a070c877427b804a1834309801b019201e40598217064a066c10c421781ca009430686130c2a028c36b8a0d156209ec18d8aa502fa021c34b84b9050905f62b281ad02fa085c16c42858582006c06480b300f2066e0cd875484f7009430a8ab10582039436b8087187e057625c86968283183430980c9092d0396012861501ca2ac40518a0d0cba2a9418d865b15aa0b0425f8c3e81cb03943a987610cba009430a80a3028249f415d807904ea4252072c0e5004b094c01240e58cb619743278615014601a415d82751a3e09ec07282851d0e028c32e8615057609d436a927d00d2347c327865b04f6039414283470ed21ef435b849700f213f40ae42bb80d20af213dc9b301fe289a0aec34124fa057413ac319064a289a0aec6d109da1b4413a815d15f212fc50e4275944e4f0c58f415d82ba44f452a422b86320c944b5422384ea08aa077c1c301dd087e03082568223140408841ef810e3fc20e8c087253106ce043900c802b005454f41118a2209ea06ec40f0365021e047806680a7229c99e4015802203ac324808f06e614cc15d80eb27b2023c17d91b30b4a3494111821f1e3209fc197801500a607bc043933302220d6a029c05318b21e640e883910651005600a80dd0f320744027832986521dda197c0eb27b20bec26f8c991b763aa41008f38800b171400240cd8036095a060cdc50182) (ReplayFast.packedGroup 6 0x7e00e8037037200bc0b8801f03ae00cc043866b033a145c26d813e806f00bc0b882cd0046092432881a90d96007c0eb814b04ee444420981eb001a091c0d481f90b5e00dc00f81d70dbe043c41d82370ab6491a01bc02f02e2007c0eb84c5006500be0d4802304921b2c01b81f90b5e007c0eb827718621ed43dd8fc70fb2015c02e826f02be199c18a820500c609047dc822f03ce08dc0ff802e80c706a40fc85af03d208ba02ecc310f6e1f8c7e187b50ea6132c32983230e2a30d443e8ffd062e003202bc01f03ae43140dc40378066007c0eb90c5048e06e200fc0230492007c02b82cc803f007c0ac801c803f007c019c0230491007e0b88651006e00341668033041a007c06d917c806705c4328806703521b4436f8247276a4e4c0fc82db03ce16bc0f4875103d6189c245864300660dec1c2825117f202dc98f83fc806f007402e8249264e00dc06b405d859a4d0c02bc01f0372131c86a401f837206a4365831d04de021c10684c7003e015c12884ed0f6a3f1c11282050422439c0fc405783720c741378327001a087c0538542803f029400e400d803e0b04006821f003e0092017c2f500290036123807d001a007c011818301960194567400d81223fe43e0876b048e01f43fc8c3f0046007c043802f001a20b2017c01f028500b62bd857d1ff21edc3f18fc30f6a1e9c3c892cb0afe19443ac90a5005a03e40458ffd056e178c3f0877b0f2e1c8c37082bf08320df45c8401f80ba015c03e802f0102021c011801f04c20ab419890d5063a0034159401f805e024402b807d038e3fa43e0876b0102007c04f897a803f00bc048805700fa071c7f487c10ed61fe461f805d0046021c00682ef0175003616d92af04220b8c35a801f001a0cac112405d805e024402b807d038e3fa43e0876b00d207c461f8023013e0a0a02bc08100d2015c12389f480af091c0178081012209844bd8ff909061eec37e80910da244340cc93b505b64342017c0c70976131c0348087005e285450881170cb6018a017c091010e008c01782ad03ba029402e83b9077e015c568408180d2020425c84bb02ee038c0f7865b1592020c50840e382ee02042638069005e28540ac81dc818f120c263802313390206113821f012201a4368808103e24ed4148939305b6120c855829c81031d5c04840698046132406380910b5e06ec7f487bb0fb21edc7e187b90f3e1ef40b186d101c60b3c156806905220bac3b685d309060a4c68f85570aa615ec337867504e2114422985e70102218496140e38992031c0cd8090818f031c011824700fa06ec04884c91fd21f043b5816301c630fc0c4828281c701f461982ac818f02442648261031225ea05ec1510906433a048c09100fa057405e80af048e064a05ec023020e1b340ab815d038a034c37e87bb1e0a01e204ac121013502460ab807b80f2120c63f40778022019a036c40f03290196017909d03b901762688155031612c438983f280ab0054033403f9f3606bc84c403b835e01ea01ac0f71079006e1b183b6802b000c01a839f002a37a43bc872d0036344c7f08e86806b000c0088363006a04c464040358006005400d8d130022023c6c68ea7178e00ec004c035073e14a41b587790dea1c240428001001201bc0368109026e04d437686f701a500ee68981651afd006e00a80111d4e000c1cf803b003614a41358065009e01546ac8d8306ca1dbc3ba8773051a1f4c3e787ef1f4200fc6c3845521fa363c1218d7e80ab00fc1cf80151bb2000a01fc27f0051006e046839f002a000c008808f1b1a37a43bc872d0ede0a3401d8ea71d8209ac0328e05009e3a8400d87ef1f423ad422a812e803700ec0328e8d01224dcc65440158006004475380c7088610f400a80e31d7d0056008808d018d004604a81cd0022006c421821f039a005400783b5002202f402682470dbe03a200dc011076a00540e683f501c601541d9829f043e006c20481a116060d440d9401b8d5e1ecc0d9805d03a1005602a8015043e00441da81cd073e010400d82ef0039006e01f800b0062375c1b4876f0e62089c7568c251c9208d403b401580220734080801502d2023434c401580361b6ca06801482030ed401f80111bae0734005803107660e7c1b487790dea040407184df24260932080c11505e2003c005810102c6072c17291c10f0e21644038f24820300740b68c99022e040469d41cd80aa042c03b41c3a2b6087a0bbc227043d030e06189d1008e08ec0e28bf52142014c3dc81990e1a04f45b181010206291c9a18ac0818705dc5978bf506b900de157803680c30184061401780c2005a023c061008d009e030802680f3018403c41bf80c20a92087c061021d06de0308320812f018404b41b580c2081a0d8c061210d06a603082ca834f018453e419380c2299a0c8c061131105f60308b3e82f301844ef417380c2084a0b5c06104150576030820282af01844cd414f80c227aa0a4c061135505060308976824f01845a7411b80c2074a08cc0610399044e03081be821b018457a410780c22b72082c061143d03f603089ee81f7018453740f580c22bfa078c061138903b60308a8681cb01844f940e180c22d4a06fc061160103760308a9681ab07bc36d85ed024d034601c82b502f2099a066c4db01a1031e1868002815b02b406940938792))) (q (q (ReplayFast.packedGroup 6 0x8c019898b05b60b9c0218a70806700d40c8803d043e02cc2638ff90f761bf401b803306823e1c4c1803f043e010483f403f816611e467d8987007e25fa01ac21f006a015417b800d0166040c36684c7157900d601e821f05b60b9c9da804301f600d44fb4043843e344423b804300cd00f610f802304b600cc01e84cb097a09940ac826c807f122c01f83c300ad00f600f8037022600f4922855b046200c4089821f0da201140fd941305b6010a022c1130da21b7c245883b1a220b6c8558262807b007c01b80450226169c2e685ad04aa019c00f808704be07ec23f803c808b044c36884ed0f761f64043908525da169c2d6823104aa097c0fd847f010500f610f80111b960e7c01e8f8914020c040738d4b1e3a3b6201ec0111ea6372c29582f1001e0fdc1cf83b71e4200f4161818704d20bfc022842910de16fc1bf82670f023b64111872d199a09140f288931d05015e1c283b702220c2c1b880b48083087c02082f70085014e1f283b68087010410f801110de42c4007810b231a14243e6824480830104008886f060642c2020c21f001a0bc401480110b7621d417a9280806f07140e0801e806703b412c801d0066045c0118a89006b132c0c480b28067096410f801d037a008c9a19393151203cc5358121017a02ca018c483016500b636f821e804300dc019400b803e11fc0b94003810e0fd2000c0870002008c0da8021000600b45a484bd0ca2002c0218041146a02940e2839f00ad002e01080010046000c00581c5005a2d248be87b50f4e1e4423b8759081a00c45a1921b00860dec1c28b91044100c601080010046000c00581c5005a2d248be87b50f4e42941dc87590f22115c5c88031167900b601080010006002c25d8ff90f761bf40e281a5008601947c3822080070004005802100460004043804100a600b402c8b45014a13440d28043006a07b437b82210f22000c84740598002008c0168021038a06d4263805909d9014e0118001005a008402980598f761bf401ac001006a010a029cff91862131c51a404399f64b7a01ac001034a00840328221016216b488689bf098e507401081c5004606d427687b50f2202b400081a508aa0e7c0328221211e44243a58b91077a154c3be8380805b01645a4402180020864241801e801701e424180f08003008c00581b5000249f401a836d09d61eec37e802d147a2d2401089c6805b000401a81b524fa0db427587bb0dfa002c0168a39168a00844e1402d801606d4000927d006a0db427587bb0dfa00b402983b9008619b451940538ca244e40cb910d12d9010e93e84eb21ba101c4fc402d836a000493e803506da13ac3da87a7214a0d5c00587bb0dfa1edc7e187b90e1a010c03c89bf116a054c88687d5033204f40b2802d0131010e0da800124fa00d41b684eb0f6a1e9c85283b900161eec37e8c3b004203c486e866d138226f44be869b06f60e148b389b8804305ec069400b836a000493e803506da13ac3db87e31f861ed43d3818d028e076c3ac814b0ca2086426680c9001a007c0a682f3229e018c17381de800300040b18035036a021c005818d028e093c27387b50f4e0104052802100070ee48f480028063101c10f40218ca20e7c851818f00ad002e01a800b16a2008499e8001008600c45a081c300ca2d241bd806d169900c699e87bb0dfa02c488689c6801700d41148021267a1eec3ec806100020e7c0b180350062010405280530156000c05f800a80a74cf43dd86fd221a270a018c1b50002010404380a50ca207141cf816300ad0086000839f02c600d40da808702d603840938097038a01ba000c0410042058c01a8001012e093c4f3933d0ab61ee43dd80530f061bf43ec80ab075a033c11692ec800300840b18035036a139c3dc87bb0f061e8c37e87d90002049c5a88147117a23042ad8061038a213405680cf1d76014c8b383ad0d4e16ac0558031010a438c5d486ef024a0e0a000c20d0042058c00080a5001500060da84e70f761bf43da87a70f721e0c000816b01c219447c380d302fa02a40cb80af015644e424a81a70772171c205837b07560ea42ac8161010a10dc6494001836a139c3dd87d90f6a1e9c2ad92ed1d7616b403982c7058a063400080610dde1dec1ea920b02b6105410c40738ab63aec2d485ad09ce1eec3ec81c90f721e0c02983ad032e02ac89c90e3023a1dc2010c163006a06d4043823d01de030c0108b2b00df194402080a500ad01862ab857d0ba1015e001800b1bae02fc0378073227100d60da80610cda087c01a805702f900d603e8061043e02040da866d038a4cf402987b903321c3402084d1213a26f401a813c810306d433680571465018603e81db043e02040208011010e001c030886e8107004479a408182d608f42ad804102d608340408eba80fb01f402040818b5a4274125407d810206346f687bb0fb205ac0dd821f213a092c2d6940b0eda08640b58553031a15f411382c700fa303c143407d860a213c03e8312810306d433681bb09de1eec02086fd01a602bc0408b41213a29fa040c21f036a0104336909d02fa132c59e8189137901f6300873880d304a4096832b0b3900de1cd803680cb0e140e140638432076c91b81de80bb198401b4057a13a010201bc2b101720032009c01301260032019c27305720032017c7cd0019) (ReplayFast.packedGroup 5 0x80402a801702fd000e00680030012004c01482a2802700a4004800d0b12017a004c00d00ee0bc4004818722b20074003805f05420a240098d110f49007602a829b014100260148003001a002402a820105ad0026001800d05e205bc0d580090542083a004c0511a3d000e00681e103c6019c178800b06c6000c14a82a10512015400382f9069a00a42c480090026068c01d924f02fe006e03b806706120c1c0d6813300d608e416a809c802716f46fd400980ce023c1cf82f1035631dc685853f0ee601c40c08cfe800700a41b1800d00ce01dc047800b0026347c14d82a7051e0154003834d1db207f400d801d26f20d246ce80751c1a2f9c6f580090be203fc06c8002803b019c03b83b680372f6c22f8e148027019c0bf800b8016019c00a80110026001c17c81850216091c027801b00a60edc07583db06de031406a82f7037d006e0058067002a001c1a0810b002603ac15a817501a2058c00d801f0ce24b9c70e8cef003a05bc33c8568803f017c97b401b80ce00440c2804f0035004e0058067002a004400382f9030a0d340258049003e0ad40ba84e3111a004a00fc185009e01240058067002a001c1a6821d002200e4052801f001a0d542c48bdb00be04ac013401f8016019c2eb8014803b11a478a400b80ce080416d801105e2061408580491db20a5400680050016028c3249343019a023410e805c8017061402480110216080476c8295001a3444002c2db043e00140db4003803e00c401687410dfe117400e80890056002c00f8031006e43747fc84b9000500b6005801f006202bc0438fef18720814112821f003e00c401b90dd00460bd44d68c31003a02944b4400b80ee00b410f803d043e00b4005800d05ee06c4753400b8016087c016803100aa008c072814f05ea05243ee874f0f7a06c401b910500f1002e10f802d0082002c0b98023007a048c08c8ea705ee00fc0064041843e00b40188037004600f402a82f5008900f636f82db028a34440f981b11ac500b601e802d00f60002016c077007a00c401b80230a72010c01682f7001a0104022cf690dfa1eec04a80df22fa30c407a810502b20432021c6df0c4e0b6c32540418232010408d402d8c4e00b43254041824200fe9138078807b087c0208047007e05e42458031006e008c29c80e502922fe43a087bd22fa30c407e803d00390106018801f015e00dc06986fd0f76087c1a0802301ca33ec13e403f8062122c7cd9311023e067c0a4821f003e02bc01b86df1f7e0b6c04d80d2807b05640a04035848e00c2019c6df009a01dc0fb4031843e008c01980dd0da2262c01a805505ea29c401890aa806b)) (q (ReplayFast.packedGroup 3 0x2c006401b844e463200cc2350061005e1088030800b0bc4008821f02fe1194085823f0009004e1748000800f177c001c011000600ac09840038006001c1a7834d002609fc00c80110056089400782f10036005c01283e100fe4f6c9c8824480370bc41a7813a802f0bc401d92810592006c92740138bae0032005c06903b100264218c5a800700ac001806700ee0c02001c0030012175c15c40098026000c00485d700b500260338077011e4b9c009800b000609fc817872b0de6002476c8d311e2a3c3465b801700aa04e406040178556005c73b91a91ca90026001806700160022009c00304fe019c1cf8c2a8013) (q (ReplayFast.packedGroup 2 0x14000803301420a5c62d40058006000400a801106820014050886f027226fc222802b00b5001601a8005005e006a002c00f0622042c28482448007023c0014001811e001c00a8013011e001c0088649002a008c0008177000a0234178821d002e006400480210016059a002c0050019002600480308017) (ReplayFast.packedGroup 0 0xce00040028003276900160b68003002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28695 : (runProg 6 (evenMask 217) (s28695,get4 s28695 0) p28695).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [18, 29] [30] 0 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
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
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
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
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h40 h48 h68 h76 h82 h84 h86 h88 h94 h104 h106 h116 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s28695 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3884,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z985 20),Z5096,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2022,Z6316,Z2022,Z2022⟩,⟨Z2971,Z7338,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z237 65),Z4410,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1289,(R Z5464 u38 38),Z1289,Z1289⟩,⟨(R u48 Z2253 48),(R Z6905 u82 82),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3201,Z7623,Z3201,Z3201⟩⟩,⟨⟨Z472,Z4754,Z472,Z472⟩,⟨Z1465,Z5651,Z1465,Z1465⟩,⟨(R u113 Z2526 113),Z7097,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3399,(R (R Z7753 u40 40) u104 104),Z3399,Z3399⟩⟩,⟨⟨Z715,(R (R Z4957 u38 38) u76 76),Z715,Z715⟩,⟨Z1789,(R Z5822 u106 106),Z1789,Z1789⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7228 u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4014 u38 38),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u86 Z1112 86),Z5127,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R Z2131 u106 106),(R (R Z6468 u40 40) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3037 63),Z7360,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u86 Z289 86),Z4502,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1305,Z5522,Z1305,Z1305⟩,⟨Z2329,Z6961,Z2329,Z2329⟩,⟨(R u63 Z3234 63),Z7658,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4813,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1507,(R Z5692 u106 106),Z1507,Z1507⟩,⟨(R u49 Z2543 49),(R Z7122 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3465,(R Z7788 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z744 79),(R Z4980 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1820,(R (R Z6076 u40 40) u104 104),Z1820,Z1820⟩,⟨(R u86 Z2798 86),(R Z7249 u82 82),(R u86 Z2798 86),(R u86 Z2798 86)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4110 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1167,(R Z5150 u106 106),Z1167,Z1167⟩,⟨Z2149,Z6552,Z2149,Z2149⟩,⟨(R u124 Z3116 124),(R Z7392 u116 116),(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨(R u79 Z341 79),Z4535,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1364,Z5550,Z1364,Z1364⟩,⟨Z2354,(R (R Z7018 u40 40) u104 104),Z2354,Z2354⟩,⟨(R u127 Z3259 127),Z7687,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z589 u4 4),Z4849,(R Z589 u4 4),(R Z589 u4 4)⟩,⟨Z1606,Z5731,Z1606,Z1606⟩,⟨(R u49 Z2597 49),Z7158,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3542,(R (R (R Z7831 u40 40) u104 104) u116 116),Z3542,Z3542⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z5006 u76 76),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1900,(R Z6176 u82 82),Z1900,Z1900⟩,⟨(R u127 Z2847 127),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3764⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u76 76),Z4186,(R (R u68 Z189 68) u76 76),(R (R u68 Z189 68) u76 76)⟩,⟨Z1259,Z5420,Z1259,Z1259⟩,⟨Z2217,(R (R Z6640 u40 40) u104 104),Z2217,Z2217⟩,⟨(R u127 Z3163 127),Z7568,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4726,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1397,(R Z5589 u38 38),Z1397,Z1397⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7047 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3317,(R (R Z7720 u94 94) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z669,Z4891,Z669,Z669⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5771 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2706 49),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3614⟩,⟨⟨(R u20 Z878 20),(R (R Z5036 u76 76) u106 106),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1960,(R Z6232 u82 82),Z1960,Z1960⟩,⟨(R u49 Z2917 49),Z7299,(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3903,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1038,Z5105,Z1038,Z1038⟩,⟨(R Z2028 u104 104),Z6416,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2989 u60 60),(R Z7345 u94 94),(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨Z247,Z4428,Z247,Z247⟩,⟨Z1293,(R Z5480 u38 38),Z1293,Z1293⟩,⟨(R Z2266 u60 60),Z6917,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3211,(R Z7639 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z481,(R Z4761 u106 106),Z481,Z481⟩,⟨Z1491,(R Z5656 u106 106),Z1491,Z1491⟩,⟨(R u113 Z2530 113),(R Z7104 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3420,Z7758,Z3420,Z3420⟩⟩,⟨⟨(R Z721 u94 94),(R Z4963 u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1798,(R Z5844 u106 106),Z1798,Z1798⟩,⟨Z2782,(R Z7233 u82 82),Z2782,Z2782⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4064 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1141,Z5132,Z1141,Z1141⟩,⟨Z2137,(R Z6496 u94 94),Z2137,Z2137⟩,⟨(R u127 (R u124 Z3051 124) 127),Z7375,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z300,(R Z4517 u38 38),Z300,Z300⟩,⟨Z1317,Z5531,Z1317,Z1317⟩,⟨Z2339,Z6980,Z2339,Z2339⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z7669 u40 40) u104 104),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4818,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1516,Z5711,Z1516,Z1516⟩,⟨(R u49 Z2547 49),(R (R Z7130 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3493,(R Z7809 u116 116),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z748 79),(R Z4985 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1840 u4 4) u40 40),(R Z6092 u116 116),(R (R Z1840 u4 4) u40 40),(R (R Z1840 u4 4) u40 40)⟩,⟨(R u63 Z2808 63),(R Z7253 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4130,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5157 u38 38),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2153,(R (R Z6576 u40 40) u104 104),Z2153,Z2153⟩,⟨(R u124 (R Z3121 u116 116) 124),(R (R Z7427 u40 40) u104 104),(R u124 (R Z3121 u116 116) 124),(R u124 (R Z3121 u116 116) 124)⟩⟩,⟨⟨Z349,Z4550,Z349,Z349⟩,⟨Z1371,(R Z5554 u38 38),Z1371,Z1371⟩,⟨(R u48 Z2361 48),Z7026,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3264,(R Z7692 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z621 15),Z4853,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1630 u24 24),(R Z5737 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2633 113),Z7163,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3559,(R Z7837 u116 116),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z5012 u38 38) u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1907,(R Z6186 u82 82),Z1907,Z1907⟩,⟨Z2855,(R Z7283 u82 82),Z2855,Z2855⟩,Z3774⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),Z4326,(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨Z1265,Z5430,Z1265,Z1265⟩,⟨Z2230,(R (R Z6652 u40 40) u104 104),Z2230,Z2230⟩,⟨Z3175,(R (R (R Z7581 u40 40) u94 94) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z440 65),(R Z4738 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1405 20),(R Z5601 u106 106),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),(R Z7052 u82 82),(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,⟨Z3324,(R (R Z7727 u94 94) u116 116),Z3324,Z3324⟩⟩,⟨⟨Z690,(R Z4908 u76 76),Z690,Z690⟩,⟨(R Z1735 u38 38),Z5787,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2731 113),(R Z7187 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3618⟩,⟨⟨(R u20 Z922 20),(R Z5042 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1970,(R Z6252 u94 94),Z1970,Z1970⟩,⟨(R u49 Z2932 49),Z7306,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3993,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1051 86),Z5110,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2086,Z6432,Z2086,Z2086⟩,⟨Z2998,(R (R Z7350 u94 94) u116 116),Z2998,Z2998⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4458,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1297,(R Z5489 u106 106),Z1297,Z1297⟩,⟨Z2300,Z6922,Z2300,Z2300⟩,⟨Z3224,Z7643,Z3224,Z3224⟩⟩,⟨⟨Z502,Z4803,Z502,Z502⟩,⟨(R Z1495 u94 94),(R Z5665 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2534 113),Z7108,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3437,(R Z7763 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u15 Z727 15),(R Z4968 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1809,Z6032,Z1809,Z1809⟩,⟨(R u86 Z2789 86),(R (R Z7238 u82 82) u94 94),(R u86 Z2789 86),(R u86 Z2789 86)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4076 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1153 u24 24),(R Z5139 u38 38),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2141,(R Z6512 u94 94),Z2141,Z2141⟩,⟨(R u127 Z3062 127),(R (R Z7381 u40 40) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4522,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5535 u106 106),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2343,(R (R Z6989 u94 94) u116 116),Z2343,Z2343⟩,⟨(R u127 Z3251 127),Z7673,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4823,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5717 u38 38),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2551 49),(R Z7134 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3517,(R (R Z7823 u40 40) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4993 u38 38) u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u68 Z1848 68),(R Z6128 u94 94),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u63 Z2821 63),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4146,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5164 u38 38),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2159,Z6596,Z2159,Z2159⟩,⟨(R u63 Z3127 63),(R (R Z7446 u40 40) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4610 u38 38),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1388,Z5565,Z1388,Z1388⟩,⟨Z2383,(R Z7034 u116 116),Z2383,Z2383⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7707 u94 94),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4859 u38 38),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1655 u94 94),Z5746,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2645 u116 116),Z7169,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3579,Z7844,Z3579,Z3579⟩⟩,⟨⟨Z811,(R Z5020 u76 76),Z811,Z811⟩,⟨Z1920,(R Z6200 u82 82),Z1920,Z1920⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7287 u82 82) u116 116),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4350,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1274,Z5442,Z1274,Z1274⟩,⟨Z2238,Z6700,Z2238,Z2238⟩,⟨Z3189,(R (R Z7590 u40 40) u104 104),Z3189,Z3189⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4742 u38 38) u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1421,Z5614,Z1421,Z1421⟩,⟨(R u49 Z2509 49),(R (R Z7061 u40 40) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3375,(R (R Z7741 u40 40) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z694,(R (R Z4914 u76 76) u106 106),Z694,Z694⟩,⟨Z1751,(R (R Z5797 u38 38) u106 106),Z1751,Z1751⟩,⟨(R u113 Z2739 113),(R Z7215 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3633⟩,⟨⟨(R Z964 u84 84),(R Z5050 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1974 u104 104),(R (R Z6266 u40 40) u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2947 113),(R (R Z7325 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4005,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1059 86),Z5116,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2107,(R Z6452 u94 94),Z2107,Z2107⟩,⟨Z3009,Z7356,Z3009,Z3009⟩⟩,⟨⟨Z277,(R Z4478 u38 38),Z277,Z277⟩,⟨Z1301,Z5510,Z1301,Z1301⟩,⟨(R Z2321 u47 47),Z6928,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R Z3228 u94 94),Z7648,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4807,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1501,(R Z5677 u38 38),Z1501,Z1501⟩,⟨(R u113 Z2538 113),(R Z7115 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3458,(R (R Z7777 u40 40) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z735 15),(R Z4973 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1814,Z6056,Z1814,Z1814⟩,⟨(R u86 Z2794 86),(R (R Z7244 u82 82) u94 94),(R u86 Z2794 86),(R u86 Z2794 86)⟩,Z3703⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4092 u76 76),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u88 Z1159 88),Z5143,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2145,Z6536,Z2145,Z2145⟩,⟨(R u124 Z3107 124),Z7388,(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4528 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5541,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2348,Z7000,Z2348,Z2348⟩,⟨(R u127 Z3255 127),Z7678,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z581,Z4835,Z581,Z581⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5722 u38 38),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2593 u82 82) u116 116),(R (R Z7153 u40 40) u104 104),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3525,(R (R (R Z7827 u40 40) u104 104) u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z761 15),(R Z5002 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1871,Z6148,Z1871,Z1871⟩,⟨(R u127 Z2837 127),(R (R (R Z7273 u40 40) u82 82) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4162 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1235,(R Z5177 u106 106),Z1235,Z1235⟩,⟨(R Z2210 u47 47),Z6616,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u127 Z3152 127),(R (R Z7469 u40 40) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u88 (R u68 Z391 68) 88),(R Z4654 u106 106),(R u88 (R u68 Z391 68) 88),(R u88 (R u68 Z391 68) 88)⟩,⟨Z1393,(R Z5571 u106 106),Z1393,Z1393⟩,⟨(R (R Z2396 u106 106) u112 112),(R (R Z7042 u82 82) u94 94),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3292 127),(R (R (R (R Z7715 u40 40) u94 94) u104 104) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4883 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5758 u38 38),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u20 Z2663 20),(R Z7176 u82 82),(R u20 Z2663 20),(R u20 Z2663 20)⟩,⟨Z3596,(R Z7850 u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5024 u38 38) u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1956,(R Z6212 u82 82),Z1956,Z1956⟩,⟨(R u88 Z2889 88),(R (R Z7291 u82 82) u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4374,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1285,(R Z5457 u106 106),Z1285,Z1285⟩,⟨(R u48 Z2243 48),Z6891,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3197,Z7596,Z3197,Z3197⟩⟩,⟨⟨Z460,(R Z4746 u76 76),Z460,Z460⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5633 u106 106),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2515 49),(R Z7065 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3393,(R (R Z7749 u40 40) u104 104),Z3393,Z3393⟩⟩,⟨⟨Z706,(R Z4920 u76 76),Z706,Z706⟩,⟨(R Z1763 u106 106),(R Z5810 u38 38),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2753,(R (R (R Z7220 u40 40) u82 82) u104 104),Z2753,Z2753⟩,Z3641⟩,⟨⟨Z969,Z5091,Z969,Z969⟩,⟨(R (R Z1999 u40 40) u47 47),Z6280,(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R u113 Z2956 113),Z7331,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u20 (R Z995 u4 4) 20) u24 24),Z5102,(R (R u20 (R Z995 u4 4) 20) u24 24),(R (R u20 (R Z995 u4 4) 20) u24 24)⟩,⟨(R Z2024 u104 104),Z6402,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2984,Z7339,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z238 65),Z4418,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1290,(R Z5466 u106 106),Z1290,Z1290⟩,⟨(R u48 Z2255 48),(R (R Z6906 u82 82) u94 94),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3203,(R Z7624 u116 116),Z3203,Z3203⟩⟩,⟨⟨Z475,Z4756,Z475,Z475⟩,⟨Z1470,Z5653,Z1470,Z1470⟩,⟨(R u113 Z2527 113),Z7098,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3412,Z7754,Z3412,Z3412⟩⟩,⟨⟨(R Z718 u94 94),(R Z4958 u76 76),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1791,(R Z5838 u106 106),Z1791,Z1791⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z7229 u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4046,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z5128,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z2133 u106 106),Z6472,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 (R u124 Z3045 124) 127),Z7361,(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u86 Z290 86),Z4510,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1306,(R Z5523 u38 38),Z1306,Z1306⟩,⟨Z2330,(R (R Z6964 u40 40) u104 104),Z2330,Z2330⟩,⟨(R u63 Z3237 63),(R (R Z7660 u40 40) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z519 15),Z4814,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1510,Z5706,Z1510,Z1510⟩,⟨(R u49 Z2544 49),(R Z7123 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3467,(R (R Z7798 u40 40) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z745 79),(R Z4981 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1821,Z6080,Z1821,Z1821⟩,⟨(R u86 Z2799 86),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u86 Z2799 86),(R u86 Z2799 86)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4112 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1168,Z5152,Z1168,Z1168⟩,⟨Z2150,Z6556,Z2150,Z2150⟩,⟨(R u124 (R Z3118 u116 116) 124),Z7393,(R u124 (R Z3118 u116 116) 124),(R u124 (R Z3118 u116 116) 124)⟩⟩,⟨⟨(R u79 Z343 79),Z4536,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1366,(R Z5551 u38 38),Z1366,Z1366⟩,⟨Z2355,(R (R (R Z7019 u40 40) u104 104) u116 116),Z2355,Z2355⟩,⟨(R u127 Z3260 127),(R Z7689 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z590 u4 4),(R Z4850 u38 38),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R Z1627 u24 24),(R Z5732 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2598 49),Z7159,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3543,Z7833,Z3543,Z3543⟩⟩,⟨⟨(R u15 Z766 15),(R Z5007 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1901,(R Z6182 u82 82),Z1901,Z1901⟩,⟨(R u127 Z2849 127),(R Z7278 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3765⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u84 84),Z4314,(R (R u68 Z190 68) u84 84),(R (R u68 Z190 68) u84 84)⟩,⟨Z1260,(R Z5422 u38 38),Z1260,Z1260⟩,⟨Z2218,(R (R (R Z6642 u40 40) u104 104) u116 116),Z2218,Z2218⟩,⟨(R u127 Z3164 127),(R (R Z7571 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4733 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u20 Z1399 20),(R Z5591 u106 106),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7048 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3318,(R Z7723 u94 94),Z3318,Z3318⟩⟩,⟨⟨Z671,Z4902,Z671,Z671⟩,⟨Z1712,(R Z5773 u106 106),Z1712,Z1712⟩,⟨(R u49 Z2707 49),(R Z7183 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3615⟩,⟨⟨(R u20 Z879 20),(R (R Z5037 u76 76) u106 106),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1967,Z6244,Z1967,Z1967⟩,⟨(R u49 Z2920 49),Z7301,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3931,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1045 u22 22),(R Z5106 u38 38),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2029,Z6420,Z2029,Z2029⟩,⟨Z2990,(R (R (R Z7346 u40 40) u94 94) u104 104),Z2990,Z2990⟩⟩,⟨⟨Z249,(R Z4434 u38 38),Z249,Z249⟩,⟨Z1294,(R Z5481 u106 106),Z1294,Z1294⟩,⟨(R u124 Z2276 124),Z6919,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3214,(R (R Z7640 u94 94) u116 116),Z3214,Z3214⟩⟩,⟨⟨Z483,Z4767,Z483,Z483⟩,⟨Z1492,Z5657,Z1492,Z1492⟩,⟨(R u113 Z2531 113),Z7105,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3433,Z7759,Z3433,Z3433⟩⟩,⟨⟨(R Z722 u94 94),(R Z4965 u76 76),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1799,(R Z5846 u106 106),Z1799,Z1799⟩,⟨(R u86 Z2783 86),(R Z7234 u82 82),(R u86 Z2783 86),(R u86 Z2783 86)⟩,Z3666⟩⟩,⟨⟨⟨Z35,(R Z4068 u76 76),Z35,Z35⟩,⟨Z1142,Z5135,Z1142,Z1142⟩,⟨Z2138,(R Z6500 u94 94),Z2138,Z2138⟩,⟨(R u127 Z3056 127),(R (R Z7378 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4518 u38 38),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1318,Z5532,Z1318,Z1318⟩,⟨Z2340,(R (R (R Z6985 u40 40) u94 94) u104 104),Z2340,Z2340⟩,⟨(R u127 Z3248 127),(R (R (R Z7670 u40 40) u104 104) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4819 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1519,Z5712,Z1519,Z1519⟩,⟨(R u49 Z2548 49),Z7131,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3495,(R (R Z7818 u40 40) u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z749 79),(R Z4988 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1843 u4 4) u40 40),Z6100,(R (R Z1843 u4 4) u40 40),(R (R Z1843 u4 4) u40 40)⟩,⟨(R u63 Z2811 63),(R (R Z7254 u82 82) u116 116),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4134,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5158 u38 38) u106 106),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2154,Z6580,Z2154,Z2154⟩,⟨(R u124 (R Z3122 u116 116) 124),(R Z7434 u94 94),(R u124 (R Z3122 u116 116) 124),(R u124 (R Z3122 u116 116) 124)⟩⟩,⟨⟨Z353,Z4552,Z353,Z353⟩,⟨Z1375,(R Z5556 u38 38),Z1375,Z1375⟩,⟨(R u48 Z2364 48),Z7027,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3266 63),(R Z7693 u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4854,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1631 u24 24),Z5740,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2634 113),(R Z7164 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3560,Z7839,Z3560,Z3560⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5014 u76 76) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1913,(R Z6188 u82 82),Z1913,Z1913⟩,⟨Z2859,(R (R Z7284 u82 82) u116 116),Z2859,Z2859⟩,Z3794⟩⟩,⟨⟨⟨Z194,Z4328,Z194,Z194⟩,⟨Z1267,(R Z5434 u38 38),Z1267,Z1267⟩,⟨Z2231,Z6656,Z2231,Z2231⟩,⟨Z3177,(R Z7583 u94 94),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z441 65),(R Z4739 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1406,Z5605,Z1406,Z1406⟩,⟨(R u48 (R Z2477 u47 47) 48),Z7055,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3326,(R (R Z7730 u94 94) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z691,(R Z4909 u76 76),Z691,Z691⟩,⟨Z1736,(R (R Z5789 u38 38) u106 106),Z1736,Z1736⟩,⟨(R u113 Z2732 113),(R (R Z7191 u82 82) u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3619⟩,⟨⟨Z960,(R Z5044 u76 76),Z960,Z960⟩,⟨(R Z1971 u104 104),Z6256,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2940 113),(R Z7321 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3994,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1053 86),Z5112,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2087,Z6436,Z2087,Z2087⟩,⟨(R u124 Z3002 124),(R Z7351 u94 94),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4466,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1298,(R Z5491 u106 106),Z1298,Z1298⟩,⟨(R Z2316 u47 47),Z6924,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R Z3225 u94 94),(R (R Z7645 u40 40) u104 104),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4804 u38 38),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R Z1496 u94 94),Z5669,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2535 113),(R (R Z7111 u40 40) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3451,Z7765,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z728 15),(R Z4969 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1811,(R Z6036 u82 82),Z1811,Z1811⟩,⟨Z2791,(R (R Z7240 u82 82) u94 94),Z2791,Z2791⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4078 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1154 u24 24),Z5140,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2142,(R Z6516 u94 94),Z2142,Z2142⟩,⟨(R u127 Z3063 127),(R (R Z7382 u40 40) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z314 15),Z4524,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5536,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2344,(R (R Z6994 u40 40) u104 104),Z2344,Z2344⟩,⟨(R u127 Z3252 127),Z7674,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4825,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5718 u38 38) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2572 113),Z7136,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3521,(R (R (R Z7824 u40 40) u104 104) u116 116),Z3521,Z3521⟩⟩,⟨⟨Z758,(R (R Z4995 u76 76) u106 106),Z758,Z758⟩,⟨(R u68 Z1853 68),Z6132,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u63 Z2824 63),(R Z7264 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4148,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z5172 u106 106),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2162,Z6600,Z2162,Z2162⟩,⟨(R u63 Z3128 63),Z7448,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),(R Z4618 u38 38),(R (R (R Z378 u4 4) u24 24) u40 40),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨Z1389,(R Z5566 u106 106),Z1389,Z1389⟩,⟨Z2384,(R Z7037 u82 82),Z2384,Z2384⟩,⟨(R u63 Z3273 63),(R (R (R Z7712 u40 40) u94 94) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4861 u106 106),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5751,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u20 Z2654 20),(R Z7171 u116 116),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3589,(R Z7846 u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5021 u38 38) u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1922,(R Z6204 u82 82),Z1922,Z1922⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7288 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4358,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1280,(R Z5447 u106 106),Z1280,Z1280⟩,⟨Z2240,(R Z6884 u82 82),Z2240,Z2240⟩,⟨Z3194,Z7591,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z450 65),(R Z4743 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u124 Z1424 124),(R (R Z5618 u38 38) u106 106),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u49 Z2510 49),Z7062,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3378,Z7743,Z3378,Z3378⟩⟩,⟨⟨Z695,(R Z4915 u76 76),Z695,Z695⟩,⟨(R Z1759 u106 106),(R (R Z5799 u38 38) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2743 113),(R (R Z7216 u82 82) u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3635⟩,⟨⟨(R Z965 u84 84),(R Z5055 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1975,(R (R Z6268 u40 40) u104 104),Z1975,Z1975⟩,⟨(R u113 Z2952 113),Z7326,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4006,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1075,(R Z5118 u38 38),Z1075,Z1075⟩,⟨Z2108,Z6456,Z2108,Z2108⟩,⟨(R Z3016 u106 106),Z7357,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u86 Z281 86),Z4482,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1302,(R Z5512 u38 38),Z1302,Z1302⟩,⟨Z2326,Z6930,Z2326,Z2326⟩,⟨(R Z3229 u94 94),(R Z7649 u116 116),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R Z510 u106 106),Z4808,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1503,(R Z5679 u38 38),Z1503,Z1503⟩,⟨(R u113 Z2540 113),Z7117,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3460,(R (R (R Z7779 u40 40) u104 104) u116 116),Z3460,Z3460⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4976 u76 76),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1815,(R Z6060 u94 94),Z1815,Z1815⟩,⟨(R u86 Z2795 86),(R (R (R Z7245 u82 82) u94 94) u116 116),(R u86 Z2795 86),(R u86 Z2795 86)⟩,Z3704⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4096 u76 76) u106 106),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u88 Z1161 88),Z5145,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2146,Z6540,Z2146,Z2146⟩,⟨(R u124 Z3109 124),(R Z7389 u116 116),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R u79 Z331 79),Z4532,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1341,(R Z5542 u38 38),Z1341,Z1341⟩,⟨(R u48 Z2349 48),(R (R Z7002 u40 40) u104 104),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3256 127),(R Z7679 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z586 u4 4),Z4838,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5724 u38 38),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2594,(R (R Z7154 u40 40) u104 104),Z2594,Z2594⟩,⟨Z3536,(R (R Z7828 u40 40) u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R (R Z5003 u38 38) u76 76),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R Z1894 u38 38),Z6156,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2840 127),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4166,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1236,Z5180,Z1236,Z1236⟩,⟨(R Z2211 u47 47),Z6628,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u127 Z3153 127),(R (R (R Z7471 u40 40) u104 104) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),(R Z4662 u106 106),(R u88 (R u68 Z396 68) 88),(R u88 (R u68 Z396 68) 88)⟩,⟨Z1394,Z5580,Z1394,Z1394⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z7043 u82 82),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3294 127),(R (R (R Z7716 u40 40) u94 94) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4884 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5760 u38 38),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u20 Z2666 20),(R (R Z7177 u82 82) u94 94),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3601,(R Z7852 u116 116),Z3601,Z3601⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5026 u38 38) u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1957,(R Z6216 u82 82),Z1957,Z1957⟩,⟨(R u88 Z2900 88),Z7294,(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4378,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1286,Z5458,Z1286,Z1286⟩,⟨Z2246,(R (R Z6894 u40 40) u104 104),Z2246,Z2246⟩,⟨Z3198,Z7604,Z3198,Z3198⟩⟩,⟨⟨Z463,(R Z4748 u76 76),Z463,Z463⟩,⟨Z1447,(R Z5635 u106 106),Z1447,Z1447⟩,⟨(R u49 Z2518 49),Z7066,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3394,(R (R Z7750 u40 40) u104 104),Z3394,Z3394⟩⟩,⟨⟨Z708,(R Z4952 u76 76),Z708,Z708⟩,⟨Z1765,(R Z5815 u38 38),Z1765,Z1765⟩,⟨Z2755,(R Z7222 u82 82),Z2755,Z2755⟩,Z3642⟩,⟨⟨(R u20 Z972 20),(R Z5093 u38 38),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R (R Z2001 u40 40) u47 47),Z6288,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u113 Z2958 113),(R Z7332 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3886,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,Z5103,Z1023,Z1023⟩,⟨(R Z2025 u104 104),(R Z6408 u94 94),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2986 u60 60),Z7341,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u65 Z239 65),Z4422,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1291,(R (R Z5474 u38 38) u106 106),Z1291,Z1291⟩,⟨Z2257,(R Z6907 u82 82),Z2257,Z2257⟩,⟨Z3208,Z7626,Z3208,Z3208⟩⟩,⟨⟨Z478,Z4757,Z478,Z478⟩,⟨Z1471,(R Z5654 u38 38),Z1471,Z1471⟩,⟨(R u113 Z2528 113),(R (R Z7100 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3417,Z7755,Z3417,Z3417⟩⟩,⟨⟨Z719,(R (R Z4959 u76 76) u106 106),Z719,Z719⟩,⟨Z1796,(R Z5840 u106 106),Z1796,Z1796⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R (R Z7231 u40 40) u82 82) u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4050 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z5129 u38 38),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R Z2134 u106 106),(R Z6482 u116 116),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z7363 u40 40) u104 104),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u86 Z293 86),Z4514,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1307,(R Z5525 u106 106),Z1307,Z1307⟩,⟨Z2331,(R (R Z6975 u40 40) u104 104),Z2331,Z2331⟩,⟨(R u63 Z3238 63),Z7661,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z525 15),Z4815,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1512,(R Z5708 u38 38),Z1512,Z1512⟩,⟨(R u49 Z2545 49),(R (R Z7125 u94 94) u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3488,(R (R Z7799 u40 40) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4982 u38 38) u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1826,Z6084,Z1826,Z1826⟩,⟨Z2800,(R Z7251 u82 82),Z2800,Z2800⟩,Z3729⟩⟩,⟨⟨⟨Z88,(R Z4118 u76 76),Z88,Z88⟩,⟨Z1181,Z5154,Z1181,Z1181⟩,⟨Z2151,Z6568,Z2151,Z2151⟩,⟨(R u124 (R Z3119 u116 116) 124),Z7394,(R u124 (R Z3119 u116 116) 124),(R u124 (R Z3119 u116 116) 124)⟩⟩,⟨⟨(R u79 Z344 79),Z4542,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1369,(R (R Z5552 u38 38) u106 106),Z1369,Z1369⟩,⟨Z2358,(R (R Z7021 u40 40) u104 104),Z2358,Z2358⟩,⟨(R u127 Z3261 127),(R (R (R Z7690 u40 40) u94 94) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z591 u4 4),Z4851,(R Z591 u4 4),(R Z591 u4 4)⟩,⟨(R Z1628 u24 24),(R Z5733 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2610 49),(R Z7160 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3553,(R Z7834 u116 116),Z3553,Z3553⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5009 u76 76),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1905,(R Z6184 u82 82),Z1905,Z1905⟩,⟨(R u127 Z2850 127),(R Z7279 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3771⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u84 84),Z4318,(R (R (R u68 Z191 68) u76 76) u84 84),(R (R (R u68 Z191 68) u76 76) u84 84)⟩,⟨Z1262,(R Z5424 u106 106),Z1262,Z1262⟩,⟨Z2219,(R (R (R Z6644 u40 40) u104 104) u116 116),Z2219,Z2219⟩,⟨(R u127 Z3165 127),Z7577,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4736 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1400,Z5598,Z1400,Z1400⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7049 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3320,(R (R Z7724 u94 94) u116 116),Z3320,Z3320⟩⟩,⟨⟨Z688,(R Z4906 u76 76),Z688,Z688⟩,⟨(R Z1733 u38 38),Z5778,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2719 49),(R Z7184 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3616⟩,⟨⟨(R Z889 u22 22),(R (R Z5039 u76 76) u106 106),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1968,Z6248,Z1968,Z1968⟩,⟨(R u49 Z2921 49),Z7303,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3939 u38 38),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1046 u22 22),(R Z5108 u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2083,(R (R Z6424 u40 40) u104 104),Z2083,Z2083⟩,⟨(R u124 Z2992 124),(R Z7348 u94 94),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4442 u106 106),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1295,Z5487,Z1295,Z1295⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6920,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3217,(R Z7641 u94 94),Z3217,Z3217⟩⟩,⟨⟨Z484,Z4799,Z484,Z484⟩,⟨Z1493,Z5660,Z1493,Z1493⟩,⟨(R u113 Z2532 113),Z7106,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3434,(R Z7760 u116 116),Z3434,Z3434⟩⟩,⟨⟨(R Z723 u94 94),(R Z4966 u76 76),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1800,(R Z5851 u106 106),Z1800,Z1800⟩,⟨Z2787,(R Z7236 u82 82),Z2787,Z2787⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4072 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1145,Z5137,Z1145,Z1145⟩,⟨Z2139,(R Z6504 u94 94),Z2139,Z2139⟩,⟨(R u127 Z3057 127),(R (R Z7379 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4519 u38 38),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1324,(R Z5533 u38 38),Z1324,Z1324⟩,⟨Z2341,(R Z6987 u94 94),Z2341,Z2341⟩,⟨(R u127 Z3249 127),(R (R Z7671 u40 40) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4820,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1521 u22 22),Z5714,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u49 Z2549 49),Z7132,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3496,(R (R (R Z7820 u40 40) u104 104) u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z750 79),(R Z4990 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1844 u4 4) u40 40),(R Z6104 u82 82),(R (R Z1844 u4 4) u40 40),(R (R Z1844 u4 4) u40 40)⟩,⟨(R u63 Z2814 63),(R Z7255 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4138,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u88 Z1216 88),(R Z5160 u38 38),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2155,Z6584,Z2155,Z2155⟩,⟨(R u124 (R Z3123 u116 116) 124),(R Z7440 u94 94),(R u124 (R Z3123 u116 116) 124),(R u124 (R Z3123 u116 116) 124)⟩⟩,⟨⟨(R (R Z374 u4 4) u24 24),(R Z4554 u38 38),(R (R Z374 u4 4) u24 24),(R (R Z374 u4 4) u24 24)⟩,⟨Z1376,(R Z5558 u38 38),Z1376,Z1376⟩,⟨Z2367,(R Z7028 u116 116),Z2367,Z2367⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z7694 u94 94) u116 116),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4856,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u88 Z1649 88),Z5742,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2635 113),Z7166,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3575,(R Z7841 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z792 79),(R Z5015 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1918,(R (R Z6192 u82 82) u94 94),Z1918,Z1918⟩,⟨Z2860,(R Z7285 u82 82),Z2860,Z2860⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4334 u38 38),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1268,(R Z5436 u106 106),Z1268,Z1268⟩,⟨Z2236,Z6660,Z2236,Z2236⟩,⟨Z3183,(R (R Z7585 u94 94) u116 116),Z3183,Z3183⟩⟩,⟨⟨(R u65 Z446 65),(R Z4740 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1408 20),Z5607,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R Z7057 u94 94),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨Z3327,(R (R Z7731 u94 94) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z692,(R Z4910 u76 76),Z692,Z692⟩,⟨(R Z1737 u38 38),(R Z5791 u38 38),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2733 113),(R Z7192 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3620⟩,⟨⟨Z961,(R Z5046 u76 76),Z961,Z961⟩,⟨(R Z1972 u104 104),Z6260,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2943 113),Z7322,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3998,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1057 86),Z5114,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2089,Z6448,Z2089,Z2089⟩,⟨(R u124 Z3004 124),(R Z7352 u94 94),(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4470,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1299,(R Z5493 u106 106),Z1299,Z1299⟩,⟨(R Z2318 u47 47),(R (R Z6925 u40 40) u104 104),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R Z3226 u94 94),Z7646,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4805,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1497 u94 94),Z5671,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2536 113),Z7112,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3452,(R Z7766 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4970 u38 38) u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1812,Z6040,Z1812,Z1812⟩,⟨(R u86 Z2792 86),(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4080 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1156 88),(R Z5141 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2143,(R Z6520 u94 94),Z2143,Z2143⟩,⟨(R u124 Z3100 124),Z7383,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4525 u106 106),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1337 u94 94),Z5537,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2345,Z6995,Z2345,Z2345⟩,⟨(R u127 Z3253 127),Z7676,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z569,Z4827,Z569,Z569⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5719 u38 38),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2573 113),(R (R Z7138 u40 40) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3522,(R (R Z7825 u40 40) u104 104),Z3522,Z3522⟩⟩,⟨⟨(R u15 Z759 15),(R Z4996 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u68 Z1859 68),Z6136,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u63 Z2826 63),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4154 u38 38),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5173 u106 106),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2189,(R (R Z6604 u40 40) u104 104),Z2189,Z2189⟩,⟨(R u63 Z3140 63),(R Z7450 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),(R Z4622 u106 106),(R (R (R Z379 u4 4) u24 24) u40 40),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨Z1390,(R Z5567 u106 106),Z1390,Z1390⟩,⟨Z2394,(R Z7040 u82 82),Z2394,Z2394⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R (R Z7713 u40 40) u94 94) u104 104),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4867,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5754 u38 38) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u20 Z2657 20),(R Z7173 u82 82),(R u20 Z2657 20),(R u20 Z2657 20)⟩,⟨Z3593,(R Z7847 u116 116),Z3593,Z3593⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5022 u38 38) u76 76) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1923,(R (R (R Z6206 u40 40) u82 82) u104 104),Z1923,Z1923⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7289 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4366,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1282,Z5454,Z1282,Z1282⟩,⟨Z2241,Z6885,Z2241,Z2241⟩,⟨Z3195,Z7592,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4744 u76 76) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u124 Z1427 124),(R Z5622 u38 38),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u49 Z2511 49),Z7063,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3380,(R Z7745 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z702,(R Z4916 u76 76),Z702,Z702⟩,⟨(R Z1760 u106 106),(R (R Z5801 u38 38) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2744 113),(R Z7217 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3637⟩,⟨⟨(R Z966 u84 84),Z5088,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1976 u104 104),Z6272,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2953 113),Z7328,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4007,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5120 u106 106),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2121,Z6460,Z2121,Z2121⟩,⟨Z3018,Z7358,Z3018,Z3018⟩⟩,⟨⟨(R u86 Z287 86),(R Z4486 u106 106),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1303,(R Z5514 u106 106),Z1303,Z1303⟩,⟨Z2327,Z6931,Z2327,Z2327⟩,⟨(R u63 Z3232 63),Z7651,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4810,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1504,(R Z5687 u106 106),Z1504,Z1504⟩,⟨Z2541,(R Z7118 u94 94),Z2541,Z2541⟩,⟨Z3462,(R (R Z7780 u40 40) u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z742 79),(R Z4978 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1817,Z6064,Z1817,Z1817⟩,⟨Z2796,(R (R Z7246 u82 82) u94 94),Z2796,Z2796⟩,Z3708⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4098 u76 76),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u88 Z1162 88),Z5147,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2147,(R (R Z6544 u40 40) u104 104),Z2147,Z2147⟩,⟨(R u124 Z3110 124),Z7390,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u79 Z335 79),Z4533,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1357,(R Z5544 u106 106),Z1357,Z1357⟩,⟨(R u48 Z2351 48),(R (R Z7009 u40 40) u104 104),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3257 127),(R Z7682 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z587 u4 4),(R Z4842 u106 106),(R Z587 u4 4),(R Z587 u4 4)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5725 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2595 49),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3539,(R (R Z7829 u40 40) u104 104),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z763 15),(R Z5004 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1896 u38 38),Z6168,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2841 127),(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z180 68),Z4170,(R u68 Z180 68),(R u68 Z180 68)⟩,⟨Z1247,Z5186,Z1247,Z1247⟩,⟨(R Z2212 u47 47),(R (R Z6632 u40 40) u104 104),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3154 127),Z7479,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z406,(R Z4670 u106 106),Z406,Z406⟩,⟨Z1395,Z5585,Z1395,Z1395⟩,⟨(R Z2399 u106 106),(R Z7044 u82 82),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R (R Z7717 u40 40) u94 94) u104 104),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4886 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5768 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2668 u60 60),(R Z7178 u82 82),(R Z2668 u60 60),(R Z2668 u60 60)⟩,Z3602⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5028 u38 38) u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1958,(R Z6220 u82 82),Z1958,Z1958⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7296 u94 94),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4380,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1287,Z5461,Z1287,Z1287⟩,⟨(R u48 Z2247 48),Z6896,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3199,(R (R Z7613 u40 40) u104 104),Z3199,Z3199⟩⟩,⟨⟨Z470,(R Z4750 u76 76),Z470,Z470⟩,⟨Z1452,(R Z5637 u106 106),Z1452,Z1452⟩,⟨(R u49 Z2524 49),Z7067,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3395,(R (R (R Z7751 u40 40) u104 104) u116 116),Z3395,Z3395⟩⟩,⟨⟨Z710,(R Z4955 u76 76),Z710,Z710⟩,⟨Z1785,(R Z5818 u106 106),Z1785,Z1785⟩,⟨Z2764,(R Z7226 u82 82),Z2764,Z2764⟩,Z3644⟩,⟨⟨(R u20 Z974 20),Z5094,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R Z2002 u40 40) u47 47),Z6292,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨Z2961,Z7333,Z2961,Z2961⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3895,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1037,Z5104,Z1037,Z1037⟩,⟨(R Z2027 u104 104),Z6412,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2987 u60 60),(R Z7343 u94 94),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨Z244,Z4426,Z244,Z244⟩,⟨Z1292,(R Z5478 u38 38),Z1292,Z1292⟩,⟨(R u48 Z2260 48),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3209,(R (R (R Z7636 u40 40) u94 94) u104 104),Z3209,Z3209⟩⟩,⟨⟨Z480,(R Z4759 u38 38),Z480,Z480⟩,⟨Z1490,Z5655,Z1490,Z1490⟩,⟨(R u113 Z2529 113),Z7102,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3418,(R Z7756 u116 116),Z3418,Z3418⟩⟩,⟨⟨(R Z720 u94 94),(R Z4960 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1797,(R Z5842 u106 106),Z1797,Z1797⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7232 u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4062 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1129,(R Z5131 u106 106),Z1129,Z1129⟩,⟨Z2135,Z6492,Z2135,Z2135⟩,⟨(R u127 (R u124 Z3050 124) 127),Z7365,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z295,Z4516,Z295,Z295⟩,⟨Z1308,Z5526,Z1308,Z1308⟩,⟨Z2338,(R Z6979 u116 116),Z2338,Z2338⟩,⟨(R u63 Z3241 63),(R (R Z7668 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4817 u38 38),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1513,(R Z5710 u106 106),Z1513,Z1513⟩,⟨(R u49 Z2546 49),(R Z7127 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3491,(R (R (R Z7800 u40 40) u104 104) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4984 u76 76) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1832,Z6088,Z1832,Z1832⟩,⟨Z2806,(R Z7252 u82 82),Z2806,Z2806⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4120 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z5156,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2152,Z6572,Z2152,Z2152⟩,⟨(R u124 Z3120 124),Z7397,(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R u79 Z346 79),Z4544,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1370,(R Z5553 u38 38),Z1370,Z1370⟩,⟨(R u48 Z2360 48),Z7022,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3263 127),(R Z7691 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z618,(R Z4852 u106 106),Z618,Z618⟩,⟨Z1629,(R Z5735 u106 106),Z1629,Z1629⟩,⟨(R u113 Z2632 113),Z7162,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3557,Z7836,Z3557,Z3557⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z5011 u76 76),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1906,(R Z6185 u82 82),Z1906,Z1906⟩,⟨(R u127 Z2852 127),(R Z7282 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3773⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u84 84),Z4322,(R (R (R u68 Z192 68) u76 76) u84 84),(R (R (R u68 Z192 68) u76 76) u84 84)⟩,⟨Z1264,Z5428,Z1264,Z1264⟩,⟨Z2224,(R (R Z6648 u40 40) u104 104),Z2224,Z2224⟩,⟨(R u127 Z3166 127),(R Z7578 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4737 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u20 Z1402 20),(R Z5599 u38 38),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),(R (R Z7050 u82 82) u116 116),(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,⟨Z3321,(R Z7726 u94 94),Z3321,Z3321⟩⟩,⟨⟨Z689,(R Z4907 u76 76),Z689,Z689⟩,⟨(R Z1734 u38 38),Z5782,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2727 113),(R Z7186 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3617⟩,⟨⟨Z917,(R (R Z5041 u76 76) u106 106),Z917,Z917⟩,⟨Z1969,(R Z6249 u94 94),Z1969,Z1969⟩,⟨(R u49 Z2926 49),Z7305,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3978,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1048 u22 22),Z5109,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2084,Z6428,Z2084,Z2084⟩,⟨(R u124 Z2995 124),(R Z7349 u94 94),(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R Z269 u38 38),Z4450,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1296,(R Z5488 u106 106),Z1296,Z1296⟩,⟨Z2295,(R Z6921 u94 94),Z2295,Z2295⟩,⟨Z3220,(R Z7642 u94 94),Z3220,Z3220⟩⟩,⟨⟨Z491,Z4800,Z491,Z491⟩,⟨(R Z1494 u94 94),Z5662,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2533 113),(R Z7107 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3436,Z7762,Z3436,Z3436⟩⟩,⟨⟨(R u15 Z726 15),(R Z4967 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1808,Z5914,Z1808,Z1808⟩,⟨(R u86 Z2788 86),(R Z7237 u82 82),(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4074 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1151 u24 24),Z5138,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2140,(R (R (R Z6508 u40 40) u94 94) u104 104),Z2140,Z2140⟩,⟨(R u127 Z3061 127),(R (R (R Z7380 u40 40) u104 104) u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4520 u38 38),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1330,Z5534,Z1330,Z1330⟩,⟨Z2342,(R Z6988 u94 94),Z2342,Z2342⟩,⟨(R u127 Z3250 127),(R (R Z7672 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4821,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1526 u22 22),Z5716,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2550 49),Z7133,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3508,(R (R Z7822 u40 40) u104 104),Z3508,Z3508⟩⟩,⟨⟨(R u79 Z751 79),(R Z4991 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1846,Z6108,Z1846,Z1846⟩,⟨(R u63 Z2815 63),(R Z7256 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4142,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u88 Z1218 88),(R Z5162 u38 38),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2156,Z6588,Z2156,Z2156⟩,⟨Z3124,(R (R Z7441 u94 94) u116 116),Z3124,Z3124⟩⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),(R (R Z4594 u38 38) u106 106),(R (R (R Z376 u4 4) u24 24) u40 40),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨Z1381,(R Z5559 u106 106),Z1381,Z1381⟩,⟨Z2382,Z7030,Z2382,Z2382⟩,⟨(R u63 Z3268 63),(R Z7696 u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4858,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u88 Z1650 88),Z5744,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2636 113),(R Z7167 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3578,(R Z7843 u116 116),Z3578,Z3578⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5018 u76 76),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1919,(R Z6196 u82 82),Z1919,Z1919⟩,⟨(R Z2881 u24 24),(R Z7286 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4342 u106 106),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1273,Z5440,Z1273,Z1273⟩,⟨Z2237,Z6672,Z2237,Z2237⟩,⟨Z3186,(R Z7587 u94 94),Z3186,Z3186⟩⟩,⟨⟨(R u65 Z447 65),(R Z4741 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1411 20),(R Z5610 u106 106),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),Z7058,(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,⟨Z3372,(R (R Z7734 u40 40) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z693,(R (R Z4912 u38 38) u76 76),Z693,Z693⟩,⟨Z1750,(R (R Z5796 u38 38) u106 106),Z1750,Z1750⟩,⟨(R u113 Z2738 113),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3632⟩,⟨⟨Z962,(R Z5048 u76 76),Z962,Z962⟩,⟨(R Z1973 u104 104),Z6264,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2946 113),Z7324,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4002,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1058 86),Z5115,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2104,(R Z6450 u94 94),Z2104,Z2104⟩,⟨(R u124 Z3006 124),(R (R Z7355 u40 40) u104 104),(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4472,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1300,Z5507,Z1300,Z1300⟩,⟨(R Z2319 u47 47),Z6927,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3227 u94 94),Z7647,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4806 u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1499,(R (R Z5673 u38 38) u106 106),Z1499,Z1499⟩,⟨(R u113 Z2537 113),Z7114,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3456,(R Z7767 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4972 u76 76) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1813,Z6052,Z1813,Z1813⟩,⟨Z2793,(R (R Z7243 u82 82) u94 94),Z2793,Z2793⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4086 u38 38) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1158 88),Z5142,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2144,(R Z6532 u94 94),Z2144,Z2144⟩,⟨(R u124 Z3101 124),Z7387,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4526 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5539,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2347,(R Z6998 u116 116),Z2347,Z2347⟩,⟨(R u127 Z3254 127),Z7677,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z578,(R Z4831 u106 106),Z578,Z578⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5720 u38 38),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2575 113),Z7144,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3524,(R (R Z7826 u40 40) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z760 15),(R Z5001 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z6144 u40 40) u104 104),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u127 Z2834 127),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4158,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5175 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2191,Z6608,Z2191,Z2191⟩,⟨(R u127 Z3151 127),(R (R Z7461 u40 40) u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),(R Z4652 u106 106),(R u88 (R u68 Z385 68) 88),(R u88 (R u68 Z385 68) 88)⟩,⟨Z1392,(R Z5569 u106 106),Z1392,Z1392⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z7041 u82 82),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R (R Z7714 u40 40) u94 94) u104 104),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4869 u38 38) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5756 u38 38),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u20 Z2660 20),(R Z7175 u82 82),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3595,(R Z7849 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5023 u38 38) u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1955,(R (R (R Z6208 u40 40) u82 82) u104 104),Z1955,Z1955⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7290 u82 82) u116 116),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4370,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1283,(R Z5455 u38 38),Z1283,Z1283⟩,⟨Z2242,Z6888,Z2242,Z2242⟩,⟨Z3196,(R Z7594 u116 116),Z3196,Z3196⟩⟩,⟨⟨Z459,(R Z4745 u76 76),Z459,Z459⟩,⟨(R u124 Z1433 124),(R Z5632 u106 106),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u49 Z2514 49),Z7064,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3392,(R (R Z7748 u40 40) u104 104),Z3392,Z3392⟩⟩,⟨⟨Z704,(R Z4918 u76 76),Z704,Z704⟩,⟨(R Z1762 u106 106),(R Z5806 u38 38),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2745 113),(R Z7218 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3639⟩,⟨⟨(R Z967 u84 84),Z5089,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1977,Z6276,Z1977,Z1977⟩,⟨(R u113 Z2955 113),Z7330,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4008,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z5124,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R Z2130 u106 106),Z6464,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3036 63),(R Z7359 u116 116),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z288,Z4494,Z288,Z288⟩,⟨Z1304,Z5521,Z1304,Z1304⟩,⟨Z2328,(R (R Z6939 u40 40) u104 104),Z2328,Z2328⟩,⟨(R u63 Z3233 63),(R (R Z7653 u40 40) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z512,Z4812,Z512,Z512⟩,⟨Z1506,(R Z5688 u106 106),Z1506,Z1506⟩,⟨(R u49 Z2542 49),(R (R (R Z7121 u40 40) u94 94) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3463,(R (R Z7781 u40 40) u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z743 79),(R Z4979 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1818,Z6068,Z1818,Z1818⟩,⟨(R u86 Z2797 86),(R (R Z7247 u82 82) u94 94),(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4100 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1165 88),(R Z5148 u38 38),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2148,Z6548,Z2148,Z2148⟩,⟨(R u124 Z3113 124),Z7391,(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R u79 Z340 79),Z4534,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1362,Z5548,Z1362,Z1362⟩,⟨(R u48 Z2352 48),(R (R Z7017 u40 40) u104 104),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3258 127),Z7684,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z588,Z4848,Z588,Z588⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5729,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2596 49),(R (R Z7157 u40 40) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3540,(R (R (R Z7830 u40 40) u104 104) u116 116),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5005 u76 76) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1899,(R Z6172 u82 82),Z1899,Z1899⟩,⟨(R u127 Z2846 127),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3763⟩⟩,⟨⟨⟨(R (R (R u68 Z188 68) u76 76) u84 84),Z4178,(R (R (R u68 Z188 68) u76 76) u84 84),(R (R (R u68 Z188 68) u76 76) u84 84)⟩,⟨Z1248,Z5191,Z1248,Z1248⟩,⟨(R Z2214 u47 47),(R (R Z6636 u40 40) u104 104),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3162 127),(R Z7567 u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4706,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u20 Z1396 20),Z5587,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R (R Z2400 u106 106) u112 112),(R (R (R Z7046 u40 40) u82 82) u104 104),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z7718 u94 94),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4888 u106 106),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5769 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,(R Z7180 u82 82),Z2700,Z2700⟩,Z3613⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5033 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1959,(R (R Z6222 u82 82) u116 116),Z1959,Z1959⟩,⟨Z2912,Z7297,Z2912,Z2912⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4386 u38 38),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1288,Z5463,Z1288,Z1288⟩,⟨(R u48 Z2249 48),(R Z6901 u82 82),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3200,(R (R Z7617 u40 40) u104 104),Z3200,Z3200⟩⟩,⟨⟨Z471,Z4753,Z471,Z471⟩,⟨Z1464,Z5644,Z1464,Z1464⟩,⟨(R u113 Z2525 113),Z7069,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3397,(R (R Z7752 u40 40) u104 104),Z3397,Z3397⟩⟩,⟨⟨Z712,(R Z4956 u76 76),Z712,Z712⟩,⟨Z1788,(R Z5820 u106 106),Z1788,Z1788⟩,⟨(R Z2775 u22 22),(R (R Z7227 u82 82) u94 94),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3647⟩,⟨⟨(R u20 Z979 20),(R Z5095 u106 106),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2015,Z6312,Z2015,Z2015⟩,⟨Z2965,(R (R Z7336 u40 40) u104 104),Z2965,Z2965⟩,Z3883⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28695 ok28695)
