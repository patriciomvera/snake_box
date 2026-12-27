import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s37475 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1007727) (lf 801734195516096520) (lf 57349)) (node (lf 92370051022980) (lf 16107462768) (lf 8560181060790966075442) (lf 92370051022980)) (node (lf 57729796874311) (lf 136352864600136) (lf 57729796874311) (lf 57729796874311)) (node (lf 843811) (lf 860278798225293332) (lf 843811) (lf 843811))) (node (node (lf 1155085) (lf 3408159) (lf 7674584201973245181964) (lf 1155085)) (node (lf 1053944578863022218) (lf 1008911876090232848) (lf 8560199086184591867974) (lf 1053944578863022218)) (node (lf 8781650092566125265038) (lf 864793387331960884) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7315742763) (lf 1004406082137194534) (lf 7315742763) (lf 7315742763))) (node (node (lf 14295408787) (lf 3539273) (lf 6567806583544469602324) (lf 14295408787)) (node (lf 93696104730989123407757334) (lf 1116978477548535836) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51132995624981) (lf 8855446071655795523656) (lf 51132995624981) (lf 51132995624981)) (node (lf 1990771) (lf 909835982755938374) (lf 1990771) (lf 1990771))) (node (node (lf 121506840682645) (lf 3211625) (lf 828752497295687716) (lf 121506840682645)) (node (lf 68723839311901) (lf 8265096200508301541416) (lf 68723839311901) (lf 68723839311901)) (node (lf 1810525) (lf 105013292728328) (lf 1810525) (lf 1810525)) (node (lf 66527500640313) (lf 127550328922200) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1204363) (lf 8658067569) (lf 846777889042399240) (lf 1204363)) (node (lf 127005875364007) (lf 864776894657298448) (lf 9002956961756329164850) (lf 127005875364007)) (node (lf 127557309112518) (lf 138552290541646) (lf 127557309112518) (lf 127557309112518)) (node (lf 1892455) (lf 105013293285396) (lf 1892455) (lf 1892455))) (node (node (lf 5301739535) (lf 3244331) (lf 8560090967907697573900) (lf 5301739535)) (node (lf 7583834159) (lf 1080977167783411728) (lf 8560235117180634153034) (lf 7583834159)) (node (lf 62128917192781) (lf 1008926169741606964) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129722662989) (lf 1098983323579875366) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 14429642899) (lf 3211601) (lf 7305757411287486660628) (lf 14429642899)) (node (lf 66524279136309) (lf 9150593952646429409308) (lf 66524279136309) (lf 66524279136309)) (node (lf 134705007206549) (lf 981902372551442508) (lf 134705007206549) (lf 134705007206549)) (node (lf 9224480056519836713138) (lf 1062972120894373958) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 778273) (lf 3424627) (lf 7748569349845961801764) (lf 778273)) (node (lf 1581247) (lf 119858445107246) (lf 1581247) (lf 1581247)) (node (lf 68725718556749) (lf 122608834625544) (lf 68725718556749) (lf 68725718556749)) (node (lf 2056315) (lf 1099005860212703327) (lf 2056315) (lf 2056315)))) (node (node (node (lf 2617319431) (lf 3326211) (lf 1044943972181000200) (lf 2617319431)) (node (lf 57727112241161) (lf 12214255632) (lf 8117477220718175928376) (lf 57727112241161)) (node (lf 128656686538890) (lf 136354475212896) (lf 128656686538890) (lf 128656686538890)) (node (lf 1908841) (lf 1004396186398179364) (lf 1908841) (lf 1908841))) (node (node (lf 2214731785) (lf 3424565) (lf 8117459182130410602508) (lf 2214731785)) (node (lf 133603213631667) (lf 95667980976156) (lf 9003002014245277368400) (lf 133603213631667)) (node (lf 132506252353737) (lf 900825483691229248) (lf 132506252353737) (lf 132506252353737)) (node (lf 7449960527) (lf 846774592856358962) (lf 7449960527) (lf 7449960527))) (node (node (lf 6107389979) (lf 3178841) (lf 9002947938064399990804) (lf 6107389979)) (node (lf 136902151184553) (lf 138549740404776) (lf 136902151184553) (lf 136902151184553)) (node (lf 66526426882133) (lf 8855401038958056620110) (lf 66526426882133) (lf 66526426882133)) (node (lf 139104933028083) (lf 1062960569982378058) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1564823) (lf 3375485) (lf 8707664934791293583398) (lf 1564823)) (node (lf 1736904) (lf 16643981364) (lf 1736904) (lf 1736904)) (node (lf 139103053717661) (lf 134153237331976) (lf 139103053717661) (lf 139103053717661)) (node (lf 68727732084845) (lf 747678904554258440) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 9740205152083120300036) (lf 3490065) (lf 1044956066809085960) (lf 9740205152083120300036)) (node (lf 127554691580068) (lf 900815587817930768) (lf 8560199080687033729084) (lf 127554691580068)) (node (lf 44535523139655) (lf 7896071250339426730030) (lf 44535523139655) (lf 44535523139655)) (node (lf 132506789404841) (lf 990882084351082532) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12013723795) (lf 3350935) (lf 9003056020057410568204) (lf 12013723795)) (node (lf 33538930286613) (lf 837755296490618908) (lf 33538930286613) (lf 33538930286613)) (node (lf 133605092925651) (lf 9150593972437638709312) (lf 133605092925651) (lf 133605092925651)) (node (lf 7584211049) (lf 1004423675531460664) (lf 7584211049) (lf 7584211049))) (node (node (lf 51131384569877) (lf 3342685) (lf 8560036937906308562980) (lf 51131384569877)) (node (lf 138001394393243) (lf 8264979106917989695528) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626072629275) (lf 8855446079352376918102) (lf 67626072629275) (lf 67626072629275)) (node (lf 16712130803) (lf 115461539430482) (lf 16712130803) (lf 16712130803))) (node (node (lf 1843361) (lf 131948912074768) (lf 1098971775352111146) (lf 1843361)) (node (lf 98531217785703672605851654) (lf 12885524544) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332555800657) (lf 1004417075508805644) (lf 53332555800657) (lf 53332555800657)) (node (lf 139105067180221) (lf 828752495148040200) (lf 139105067180221) (lf 139105067180221))))) (node (node (node (node (lf 90119) (lf 2056439) (lf 1062942977795899400) (lf 90119)) (node (lf 56627600613383) (lf 900825483422752832) (lf 909824987169898546) (lf 56627600613383)) (node (lf 57729259986953) (lf 14362001484) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925351) (lf 801722101760671764) (lf 1925351) (lf 1925351))) (node (node (lf 42333143965709) (lf 3195173) (lf 9002749775282748817420) (lf 42333143965709)) (node (lf 7449468967) (lf 927851479636181008) (lf 9002947965552190685254) (lf 7449468967)) (node (lf 53331750412365) (lf 1008911876090232884) (lf 53331750412365) (lf 53331750412365)) (node (lf 16846266603) (lf 1004413778718703654) (lf 16846266603) (lf 16846266603))) (node (node (lf 14295408773) (lf 3260747) (lf 6936777493816350752788) (lf 14295408773)) (node (lf 101717107859607) (lf 7896161312436369653788) (lf 101717107859607) (lf 101717107859607)) (node (lf 64327403610133) (lf 963883575726948428) (lf 64327403610133) (lf 64327403610133)) (node (lf 7852679219) (lf 945864779774967878) (lf 7852679219) (lf 7852679219))) (node (node (lf 103914386137229) (lf 3342697) (lf 7674692301558441803812) (lf 103914386137229)) (node (lf 139100906021021) (lf 8855446054063609479208) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332555816989) (lf 90166329114632) (lf 53332555816989) (lf 53332555816989)) (node (lf 113643491687329514818043960) (lf 134153237332056) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1409359877) (lf 8658034785) (lf 1044936275599491080) (lf 1409359877)) (node (lf 8486322021408760414342) (lf 11274616848) (lf 8560280139982768406578) (lf 8486322021408760414342)) (node (lf 50033081278475) (lf 131955623329876) (lf 50033081278475) (lf 50033081278475)) (node (lf 7449927751) (lf 1004423673115541524) (lf 7449927751) (lf 7449927751))) (node (node (lf 11745222795) (lf 3211569) (lf 828739303156154380) (lf 11745222795)) (node (lf 7583637521) (lf 981902372551442448) (lf 9003056054142271029322) (lf 7583637521)) (node (lf 53331750363153) (lf 8855301946572114755638) (lf 53331750363153) (lf 53331750363153)) (node (lf 13429734148749317144652) (lf 1004411579963850794) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 12416376981) (lf 3342673) (lf 846758099712180244) (lf 12416376981)) (node (lf 35737953542185) (lf 100066832859176) (lf 35737953542185) (lf 35737953542185)) (node (lf 48934106587207) (lf 1135024762163740748) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727597867093) (lf 936859779543466058) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 778263) (lf 3277173) (lf 9002947946860493013028) (lf 778263)) (node (lf 1581121) (lf 138550143057966) (lf 1581121) (lf 1581121)) (node (lf 105181121531399715726983244) (lf 122609505796104) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 8255135803) (lf 666609712007053320) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 11208351879) (lf 3178761) (lf 1098989367538040840) (lf 11208351879)) (node (lf 31338833158153) (lf 622608) (lf 936849883469054008) (lf 31338833158153)) (node (lf 59928820162635) (lf 138555109113976) (lf 59928820162635) (lf 59928820162635)) (node (lf 66528037642313) (lf 891817740586237988) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1543675923) (lf 3424567) (lf 8560199054298754662412) (lf 1543675923)) (node (lf 1089973376418857106) (lf 105563585773596) (lf 8560280157574954451026) (lf 1089973376418857106)) (node (lf 131956429430990) (lf 981890277923455040) (lf 131956429430990) (lf 131956429430990)) (node (lf 16175194347) (lf 105015306551346) (lf 16175194347) (lf 16175194347))) (node (node (lf 14698127515) (lf 3293529) (lf 1044916484390453268) (lf 14698127515)) (node (lf 1531963) (lf 8855220874082240544808) (lf 1531963) (lf 1531963)) (node (lf 53332287332425) (lf 9150593980134220103758) (lf 53332287332425) (lf 53332287332425)) (node (lf 1135043461982863572) (lf 945870277333106768) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 8191210140627507527822) (lf 3506557) (lf 7748569350945473429542) (lf 8191210140627507527822)) (node (lf 1736836) (lf 12214435894) (lf 1736836) (lf 1736836)) (node (lf 1135028616763703452) (lf 1004384090159480844) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 68727329235005) (lf 846758097832804360) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 2885902347) (lf 3195157) (lf 1099005860212703240) (lf 2885902347)) (node (lf 1400875) (lf 1080959575597105168) (lf 9002947960054632546364) (lf 1400875)) (node (lf 114912858300615) (lf 900815588086579246) (lf 114912858300615) (lf 114912858300615)) (node (lf 136905372803273) (lf 1044957720103157796) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 14161436819) (lf 3506497) (lf 6567779561946705330196) (lf 14161436819)) (node (lf 64325255864341) (lf 7379562406379015110684) (lf 64325255864341) (lf 64325255864341)) (node (lf 133605361377491) (lf 981894675969966152) (lf 133605361377491) (lf 133605361377491)) (node (lf 7584194641) (lf 1098979471933562936) (lf 7584194641) (lf 7584194641))) (node (node (lf 85837127663781805736280084) (lf 3440993) (lf 6936777502612443775012) (lf 85837127663781805736280084)) (node (lf 9224227824150620029082) (lf 900812289551695912) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510733439179) (lf 9150593986731289870426) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577880279) (lf 1004423677276291154) (lf 16577880279) (lf 16577880279))) (node (node (lf 352291) (lf 1008895937198424092) (lf 828760193877082162) (lf 352291)) (node (lf 127007486189767) (lf 119859653066816) (lf 127007486189767) (lf 127007486189767)) (node (lf 106390194929471083827036192) (lf 76972190007308) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 139104664395965) (lf 936838887815544840) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2023663) (lf 891810587452260360) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 123156241842252) (lf 7748569357542543196210) (lf 88859811084653856798556166)) (node (lf 57730333745161) (lf 16643981388) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925283) (lf 891794096455729172) (lf 1925283) (lf 1925283))) (node (node (lf 9887797112474236461060) (lf 3326245) (lf 8560036924712169029644) (lf 9887797112474236461060)) (node (lf 1071961176664260774) (lf 116553870311440) (lf 1098987168514900038) (lf 1071961176664260774)) (node (lf 62127843434569) (lf 116553870311476) (lf 62127843434569) (lf 62127843434569)) (node (lf 16040943787) (lf 1004418176765280294) (lf 16040943787) (lf 16040943787))) (node (node (lf 3691175955) (lf 3457357) (lf 7748434233061047418900) (lf 3691175955)) (node (lf 7010591510958326464662) (lf 8265105201110486532124) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832804051) (lf 1117005965339246668) (lf 14832804051) (lf 14832804051)) (node (lf 16846332147) (lf 122608834773062) (lf 16846332147) (lf 16846332147))) (node (node (lf 6936696433977169445004) (lf 3260781) (lf 9002857874867945439268) (lf 6936696433977169445004)) (node (lf 1135012671898730652) (lf 100067235512366) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 51133398229021) (lf 122606955347976) (lf 51133398229021) (lf 51133398229021)) (node (lf 136905775554745) (lf 1044957723861254236) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 2483200005) (lf 3162371) (lf 103359999082504) (lf 2483200005)) (node (lf 31338833174565) (lf 92364077334544) (lf 846777890921480248) (lf 31338833174565)) (node (lf 99740291233316286277107722) (lf 123159664394326) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15638257863) (lf 1062972117538930708) (lf 15638257863) (lf 15638257863))) (node (node (lf 13892968591) (lf 3326257) (lf 7305757406889440149516) (lf 13892968591)) (node (lf 1369155862459121680) (lf 1008926169741606928) (lf 8560235120479169036368) (lf 1369155862459121680)) (node (lf 101553310987325458780586000) (lf 9150548930943806783542) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 139104396091627) (lf 93464864423978) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12349259924) (lf 3277139) (lf 9002857866071852417044) (lf 12349259924)) (node (lf 11511308765289750364200) (lf 11274911784) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 135804116164759) (lf 1080987063388209228) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329300533) (lf 111063492919370) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1319055) (lf 3408249) (lf 1044925280483475492) (lf 1319055)) (node (lf 869299194305118368) (lf 13422362676) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 139103322218715) (lf 14965997576) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980598971) (lf 846753699786227720) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13356032135) (lf 3326217) (lf 1044949469739221000) (lf 13356032135)) (node (lf 7046766601) (lf 14630469648) (lf 8707809059874974351416) (lf 7046766601)) (node (lf 59928551710733) (lf 954858784151732270) (lf 59928551710733) (lf 59928551710733)) (node (lf 108807751488355205487820872) (lf 1004413778584485924) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 3422773267) (lf 3178809) (lf 8707800028486463782924) (lf 3422773267)) (node (lf 64325255864371) (lf 116558702215196) (lf 1062977062656868440) (lf 64325255864371)) (node (lf 50033618231379) (lf 8855365002464456196160) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040943823) (lf 1098976173398417458) (lf 16040943823) (lf 16040943823))) (node (node (lf 14698111115) (lf 3473755) (lf 9003001981259928535060) (lf 14698111115)) (node (lf 94905178124558541550665770) (lf 864783491727261736) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103972048137830297584173128) (lf 9150548947436481200212) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 138555110105300) (lf 122609505861712) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 6509830173) (lf 3408255) (lf 1044926379995103270) (lf 6509830173)) (node (lf 43435608825863) (lf 136351656640566) (lf 43435608825863) (lf 43435608825863)) (node (lf 778331) (lf 765688908842614796) (lf 778331) (lf 778331)) (node (lf 114852675792889672658288700) (lf 81369766199304) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11476770955) (lf 3326229) (lf 7674512144379207122956) (lf 11476770955)) (node (lf 90068884532267569981440010) (lf 123151745187856) (lf 990895278289256508) (lf 90068884532267569981440010)) (node (lf 114912858267791) (lf 8855401021365870575662) (lf 114912858267791) (lf 114912858267791)) (node (lf 1117024664621465800) (lf 1098968476817285156) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 46732801187861) (lf 3211591) (lf 7674584206371291693076) (lf 46732801187861)) (node (lf 64324987297813) (lf 8043681221830785957916) (lf 64324987297813) (lf 64324987297813)) (node (lf 1089988771796639890) (lf 7896161336625625464904) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 132507192107217) (lf 1004413780195098684) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 86322065875085) (lf 3539297) (lf 7748434241857140441124) (lf 86322065875085)) (node (lf 35738222026805) (lf 927833887450169384) (lf 35738222026805) (lf 35738222026805)) (node (lf 121510733373595) (lf 9298276029010826690656) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577650871) (lf 1062972121699680338) (lf 16577650871) (lf 16577650871))) (node (node (lf 1400995) (lf 11678277678) (lf 8117414167024857743410) (lf 1400995)) (node (lf 127008023109831) (lf 138551351017536) (lf 127008023109831) (lf 127008023109831)) (node (lf 1013431976714698912) (lf 1044912086343999500) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1139548161054572732) (lf 1062939679260966920) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1335429) (lf 1958079) (lf 97862440861704) (lf 1335429)) (node (lf 127005338443943) (lf 1008922875703066708) (lf 9002947954557074407474) (lf 127005338443943)) (node (lf 14027399367) (lf 119860592590926) (lf 14027399367) (lf 14027399367)) (node (lf 7047258149) (lf 936830092729516052) (lf 7047258149) (lf 7047258149))) (node (node (lf 10470137994) (lf 3309863) (lf 6789203536828359393292) (lf 10470137994)) (node (lf 4362461225) (lf 131948912148496) (lf 9003074066341757288518) (lf 4362461225)) (node (lf 62127843434513) (lf 1008922871206674484) (lf 62127843434513) (lf 62127843434513)) (node (lf 9224444023324234301610) (lf 1004423674323501094) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1237139) (lf 3457359) (lf 8707664924895688933396) (lf 1237139)) (node (lf 9076653868811560468630) (lf 8265123215508996046876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14295916693) (lf 1008922871206674508) (lf 14295916693) (lf 14295916693)) (node (lf 16577880243) (lf 1044943978019749958) (lf 16577880243) (lf 16577880243))) (node (node (lf 8117414155484147122316) (lf 3441009) (lf 9002902910864219226148) (lf 8117414155484147122316)) (node (lf 532543) (lf 11677564974) (lf 532543) (lf 532543)) (node (lf 53332555767837) (lf 105015708942344) (lf 53332555767837) (lf 53332555767837)) (node (lf 1121531563521933496) (lf 1099000919389798492) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 11074183301) (lf 3260675) (lf 909835981346619400) (lf 11074183301)) (node (lf 2751782921) (lf 1080956277062172688) (lf 891813887195267128) (lf 2751782921)) (node (lf 129206509461643) (lf 123159932829786) (lf 129206509461643) (lf 129206509461643)) (node (lf 16577781959) (lf 860278799299035172) (lf 16577781959) (lf 16577781959))) (node (node (lf 18143082815497) (lf 3309875) (lf 8560136003903971360780) (lf 18143082815497)) (node (lf 32439284441139) (lf 1117015860944044048) (lf 1062963868517204048) (lf 32439284441139)) (node (lf 101553901350691461164236816) (lf 900822185156345914) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16913375466) (lf 1044957720505810986) (lf 16913375466) (lf 16913375466))) (node (node (lf 3959660571) (lf 3359063) (lf 9002920916466635718676) (lf 3959660571)) (node (lf 12416639145) (lf 119858042454056) (lf 12416639145) (lf 12416639145)) (node (lf 1108007568553853078) (lf 1135043453861691468) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 112434676557187077582258228) (lf 1004423676739420234) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1269903) (lf 3506553) (lf 9003056033251550101540) (lf 1269903)) (node (lf 581699) (lf 14362001460) (lf 581699) (lf 581699)) (node (lf 139103053766813) (lf 127556167467016) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846250171) (lf 990868890009567240) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 9740205138888510980100) (lf 3260685) (lf 120952453791752) (lf 9740205138888510980100)) (node (lf 128105521160359) (lf 16912449552) (lf 8560280143281303289912) (lf 128105521160359)) (node (lf 59929625468941) (lf 8855256906177794457646) (lf 59929625468941) (lf 59929625468941)) (node (lf 108807751488355205487591464) (lf 1004418176631062564) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10134659219) (lf 3391803) (lf 1062926485121859596) (lf 10134659219)) (node (lf 29140480991253) (lf 131951865233436) (lf 9003074085033454960744) (lf 29140480991253)) (node (lf 102158438002440724053245970) (lf 8855401031261475225664) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040714415) (lf 1004411580903374904) (lf 16040714415) (lf 16040714415))) (node (node (lf 18143888187405) (lf 3195229) (lf 6789149506826970382372) (lf 18143888187405)) (node (lf 103916399648923) (lf 8264961092519480180776) (lf 103916399648923) (lf 103916399648923)) (node (lf 12691900407449987498056) (lf 9150593983432754987092) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 8121147479) (lf 1044957723055947856) (lf 8121147479) (lf 8121147479))) (node (node (lf 1319069) (lf 3539327) (lf 7674647268860702900266) (lf 1319069)) (node (lf 56630151012359) (lf 123157785346106) (lf 56630151012359) (lf 56630151012359)) (node (lf 1827035) (lf 1004411577950584844) (lf 1827035) (lf 1827035)) (node (lf 139105067245805) (lf 1098959680723648520) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 11476885643) (lf 3473693) (lf 6567779557548658819084) (lf 11476885643)) (node (lf 129205167022219) (lf 1116992771199516688) (lf 9003002003250161090620) (lf 129205167022219)) (node (lf 131405532684431) (lf 954863182198259764) (lf 131405532684431) (lf 131405532684431)) (node (lf 1117024664621220008) (lf 1004400584578973734) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 10182981059645083369476) (lf 3342663) (lf 9002749779680795328532) (lf 10182981059645083369476)) (node (lf 1499191) (lf 954848888547278876) (lf 1499191) (lf 1499191)) (node (lf 51133264076883) (lf 8265105225299742343240) (lf 51133264076883) (lf 51133264076883)) (node (lf 132507124990184) (lf 990895278490615868) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 121506572230797) (lf 3260771) (lf 8707664933691781955620) (lf 121506572230797)) (node (lf 68723570860085) (lf 1080956277062467624) (lf 68723570860085) (lf 68723570860085)) (node (lf 8191345281055680184474) (lf 105015977697340) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926621122665) (lf 120959097602136) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10773348927599102173218) (lf 12885450816) (lf 7674737345251296985138) (lf 10773348927599102173218)) (node (lf 1035945575462789254) (lf 117661166649416) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 942181) (lf 1098955282677751820) (lf 942181) (lf 942181)) (node (lf 1056887) (lf 91265370996744) (lf 1056887) (lf 1056887)))))) (node (node (node (node (node (lf 90117) (lf 1007711) (lf 891806189405683720) (lf 90117)) (node (lf 11074289796) (lf 16107044931) (lf 9002902918560800620594) (lf 11074289796)) (node (lf 44535120453641) (lf 138551887888456) (lf 44535120453641) (lf 44535120453641)) (node (lf 942187) (lf 1004393986301149204) (lf 942187) (lf 942187))) (node (node (lf 15944059559947) (lf 3440927) (lf 738667310608580620) (lf 15944059559947)) (node (lf 8633913991695749628042) (lf 1080969471201902608) (lf 7748569368537659473990) (lf 8633913991695749628042)) (node (lf 8781650092016033906830) (lf 1135009369000722484) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8255266891) (lf 891817740720455718) (lf 8255266891) (lf 8255266891))) (node (node (lf 117108525670547) (lf 3162443) (lf 6936741465019331723284) (lf 117108525670547)) (node (lf 101717107957927) (lf 1134992876326453276) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327135158293) (lf 9150593976835685220424) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986913395) (lf 1004413780866187334) (lf 7986913395) (lf 7986913395))) (node (node (lf 103914654638221) (lf 3228009) (lf 8560118002699601379364) (lf 103914654638221)) (node (lf 68723570810909) (lf 9150539916047970631720) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555817045) (lf 81370235961352) (lf 53332555817045) (lf 53332555817045)) (node (lf 113643749955258445950943320) (lf 127558314950744) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 729663413244969092) (lf 8658067553) (lf 891813885987192840) (lf 729663413244969092)) (node (lf 6715398561535624495238) (lf 927827290380009488) (lf 990889780731117618) (lf 6715398561535624495238)) (node (lf 1663051) (lf 117661971955796) (lf 1663051) (lf 1663051)) (node (lf 7449944167) (lf 81370236518420) (lf 7449944167) (lf 7449944167))) (node (node (lf 3154239495) (lf 3309867) (lf 9002812825677532119052) (lf 3154239495)) (node (lf 7583686673) (lf 1117005965339246608) (lf 1044946171204403274) (lf 7583686673)) (node (lf 53331750395921) (lf 1080987063388209204) (lf 53331750395921) (lf 53331750395921)) (node (lf 68727060930637) (lf 1098969576328912934) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12282159239) (lf 3244369) (lf 7453331363877431509012) (lf 12282159239)) (node (lf 35737953558569) (lf 9298167905236374257692) (lf 35737953558569) (lf 35737953558569)) (node (lf 16443416725) (lf 1008923970718318668) (lf 16443416725) (lf 16443416725)) (node (lf 2007157) (lf 1098987173548294214) (lf 2007157) (lf 2007157))) (node (node (lf 221207) (lf 3539315) (lf 936838888352776228) (lf 221207)) (node (lf 1564859) (lf 123156980039726) (lf 1564859) (lf 1564859)) (node (lf 51132995575837) (lf 111057050353672) (lf 51132995575837) (lf 51132995575837)) (node (lf 8389615731) (lf 1099005867393450088) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 4764803079) (lf 3350935) (lf 1062958370958917640) (lf 4764803079)) (node (lf 3825541157) (lf 12482723856) (lf 8560199078488010473528) (lf 3825541157)) (node (lf 128657491845258) (lf 138553498501216) (lf 128657491845258) (lf 128657491845258)) (node (lf 66528037642343) (lf 860285396368900132) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5435957257) (lf 3506485) (lf 8560181039900245147660) (lf 5435957257)) (node (lf 837769598262853778) (lf 10469408796) (lf 9003056057440805912656) (lf 837769598262853778)) (node (lf 1080987069898670280) (lf 8855337980866691924032) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 7449927759) (lf 891817741525762098) (lf 7449927759) (lf 7449927759))) (node (node (lf 10537361555) (lf 3211609) (lf 8560235087493820203028) (lf 10537361555)) (node (lf 16711688377) (lf 783718697629237288) (lf 16711688377) (lf 16711688377)) (node (lf 53332287348809) (lf 9150548944137946316878) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905641320661) (lf 1062972121162809418) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1826967) (lf 3391869) (lf 9002812839971183280166) (lf 1826967)) (node (lf 14228717700) (lf 16912449588) (lf 14228717700) (lf 14228717700)) (node (lf 1135030266232520916) (lf 134148203995144) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 70926889558125) (lf 765693303332175880) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1138699) (lf 3522833) (lf 1062970465587003400) (lf 1138699)) (node (lf 1044936279962468516) (lf 954858784151683088) (lf 936852082492309564) (lf 1044936279962468516)) (node (lf 100948774286038799349235726) (lf 8265006131814288850990) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 136904835915977) (lf 1004423674189283364) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14161207443) (lf 3375425) (lf 9003074034455920082956) (lf 14161207443)) (node (lf 64325524332597) (lf 864776894657495068) (lf 64325524332597) (lf 64325524332597)) (node (lf 118211795902611) (lf 9150666030031676768320) (lf 118211795902611) (lf 118211795902611)) (node (lf 62129722695761) (lf 1044940129259290680) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 51131384569869) (lf 3318163) (lf 6567806592340562624548) (lf 51131384569869)) (node (lf 138001260109979) (lf 9297996775047603634216) (lf 138001260109979) (lf 138001260109979)) (node (lf 104576584825608357357961290) (lf 9150593984532266614870) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16712130791) (lf 115455096979538) (lf 16712130791) (lf 16712130791))) (node (node (lf 15101075617) (lf 10940022812) (lf 6936804531906789441586) (lf 15101075617)) (node (lf 98531217821732469624815622) (lf 113262583201856) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 106390194929471084095537232) (lf 945832893937762316) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 139105067049149) (lf 846766893925957640) (lf 139105067049149) (lf 139105067049149))))) (node (node (node (node (lf 155655) (lf 2056431) (lf 1098971775351734280) (lf 155655)) (node (lf 30239724199943) (lf 1080969471201927232) (lf 8117477217419641045042) (lf 30239724199943)) (node (lf 57730333810761) (lf 14630469708) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990887) (lf 801722103908155412) (lf 1990887) (lf 1990887))) (node (node (lf 9887580933094851559428) (lf 3227941) (lf 6567788564747913576460) (lf 9887580933094851559428)) (node (lf 96218744414351) (lf 1008916274136809488) (lf 8560235114981610897478) (lf 96218744414351)) (node (lf 62127843434573) (lf 1080969471201902644) (lf 62127843434573) (lf 62127843434573)) (node (lf 15906726091) (lf 936853736994242598) (lf 15906726091) (lf 15906726091))) (node (node (lf 117108525670533) (lf 3293515) (lf 7305712375291212873748) (lf 117108525670533)) (node (lf 135802102669479) (lf 8043735265026314502172) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327672045589) (lf 981897974504865868) (lf 64327672045589) (lf 64327672045589)) (node (lf 7718199347) (lf 1004418178912763974) (lf 7718199347) (lf 7718199347))) (node (node (lf 121506572181645) (lf 3178861) (lf 846766895805202468) (lf 121506572181645)) (node (lf 139101174472861) (lf 9150593959243499175976) (lf 139101174472861) (lf 139101174472861)) (node (lf 51133398294605) (lf 122606552645640) (lf 51133398294605) (lf 51133398294605)) (node (lf 113643749955258445145505848) (lf 134148203995224) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 2483101701) (lf 8658034753) (lf 1062950674377408520) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 783718697226534928) (lf 9003001997752602951730) (lf 8486322024707295297670)) (node (lf 99740291233317385855918146) (lf 136353669906516) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 6912794663) (lf 1044916484390510612) (lf 6912794663) (lf 6912794663))) (node (node (lf 13892706443) (lf 3244337) (lf 8117396131735627300876) (lf 13892706443)) (node (lf 7583834129) (lf 1008923970718318608) (lf 9003074068540780544074) (lf 7583834129)) (node (lf 62127843385361) (lf 9150449851752004452406) (lf 62127843385361) (lf 62127843385361)) (node (lf 13429788193594314408012) (lf 936842187357421610) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 12416458901) (lf 3162451) (lf 8117414150532183326740) (lf 12416458901)) (node (lf 66524816023605) (lf 102265856147496) (lf 66524816023605) (lf 66524816023605)) (node (lf 103367511432038939215151126) (lf 1008926169741606988) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727597867061) (lf 1004417079669555274) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 86441664369572614215221262) (lf 3309941) (lf 8560235096289913225252) (lf 86441664369572614215221262)) (node (lf 4362575929) (lf 12214255668) (lf 4362575929) (lf 4362575929)) (node (lf 105180088500219139439820828) (lf 115455096930312) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16980599027) (lf 738667307118723080) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13355835527) (lf 3211529) (lf 945870276460675080) (lf 13355835527)) (node (lf 57727112224777) (lf 13825064976) (lf 8117504242315940200504) (lf 57727112224777)) (node (lf 44535388921869) (lf 819750793317351470) (lf 44535388921869) (lf 44535388921869)) (node (lf 66528037642281) (lf 891802892548751396) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1812111379) (lf 3473719) (lf 936825694213242892) (lf 1812111379)) (node (lf 8929061901273685835922) (lf 109961632350236) (lf 9003056058540317540434) (lf 8929061901273685835922)) (node (lf 1080987069898670280) (lf 1008911876090331200) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16175194343) (lf 97862910935090) (lf 16175194343) (lf 16175194343))) (node (node (lf 12550627475) (lf 3342681) (lf 1062930883168370708) (lf 12550627475)) (node (lf 33539064487979) (lf 9150368779262130241576) (lf 33539064487979) (lf 33539064487979)) (node (lf 66526963769429) (lf 9150666037728258162766) (lf 66526963769429) (lf 66526963769429)) (node (lf 138555110105330) (lf 1004418179583852624) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1318945) (lf 3539325) (lf 936839987864404006) (lf 1318945)) (node (lf 1630279) (lf 116560447045686) (lf 1630279) (lf 1630279)) (node (lf 1135030266232471708) (lf 738667311078342668) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 68726792364093) (lf 891794094777597960) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 5033517067) (lf 3227925) (lf 1099008059235991560) (lf 5033517067)) (node (lf 58827831894059) (lf 1116988373152940048) (lf 945859281747066940) (lf 58827831894059)) (node (lf 131405666967755) (lf 8855337970971087274030) (lf 131405666967755) (lf 131405666967755)) (node (lf 136905372803241) (lf 1062939679261450276) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 7748434236364146507923) (lf 3522881) (lf 6789140490831622602772) (lf 7748434236364146507923)) (node (lf 33538661720085) (lf 8043645193033766928412) (lf 33538661720085) (lf 33538661720085)) (node (lf 120410953375891) (lf 1008916274136842312) (lf 120410953375891) (lf 120410953375891)) (node (lf 7584161873) (lf 1099000916973879352) (lf 7584161873) (lf 7584161873))) (node (node (lf 85837127663781805736280076) (lf 3473761) (lf 7305712384087305895972) (lf 85837127663781805736280076)) (node (lf 9224227824150619963546) (lf 7896107275837910876200) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 138003542139091) (lf 9298167939321234718810) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577880247) (lf 1044950569250971730) (lf 16577880247) (lf 16577880247))) (node (node (lf 417827) (lf 11274616867) (lf 9002839868166017318962) (lf 417827)) (node (lf 113812943986823) (lf 123158187999296) (lf 113812943986823) (lf 113812943986823)) (node (lf 123709890896033) (lf 122604942458892) (lf 123709890896033) (lf 123709890896033)) (node (lf 139104127525053) (lf 90165859352584) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 1106053) (lf 2023647) (lf 909824986230177800) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 963883580894396494) (lf 936846584934170674) (lf 88859811120682653817520134)) (node (lf 12101532535098593321030) (lf 16912449612) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 133056612319394) (lf 1004411578487455764) (lf 133056612319394) (lf 133056612319394))) (node (node (lf 85771370446980) (lf 3162407) (lf 9002758782482003574796) (lf 85771370446980)) (node (lf 1071961176664260750) (lf 117653516156944) (lf 8560280150977884684358) (lf 1071961176664260750)) (node (lf 44535523123217) (lf 1008919572671742004) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846250187) (lf 105014501244966) (lf 16846250187) (lf 16846250187))) (node (node (lf 5838659603) (lf 3359055) (lf 801722103438393364) (lf 5838659603)) (node (lf 9076653869361651925158) (lf 8855401011470265925660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134705007206611) (lf 1135020364117164108) (lf 134705007206611) (lf 134705007206611)) (node (lf 16443662547) (lf 990900776048754758) (lf 16443662547) (lf 16443662547))) (node (node (lf 8117288054694580748428) (lf 3309933) (lf 7674737337554715590692) (lf 8117288054694580748428)) (node (lf 1135012671898730652) (lf 102266258800686) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 68725718605853) (lf 105015306240008) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905775456441) (lf 1062970465587028060) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 990895278289027080) (lf 10000375941)) (node (lf 22542605918217) (lf 927833887449874448) (lf 8560136028093227171896) (lf 22542605918217)) (node (lf 99740291233317385788735498) (lf 131955757547606) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15638257831) (lf 1098983322371915796) (lf 15638257831) (lf 15638257831))) (node (node (lf 927837190347636870) (lf 3162419) (lf 7453331359479384997900) (lf 927837190347636870)) (node (lf 1369155863667130384) (lf 1080983764853276688) (lf 9002956978249003581520) (lf 1369155863667130384)) (node (lf 101553901283135817486237712) (lf 9150593966940080570422) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 138554573168874) (lf 122606955724842) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 12349341846) (lf 3293523) (lf 8560181044298291658772) (lf 12349341846)) (node (lf 106115288719529) (lf 113260972589096) (lf 106115288719529) (lf 106115288719529)) (node (lf 1108007568553951430) (lf 1117015860944044108) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329169461) (lf 111057050468426) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1564833) (lf 3424633) (lf 1098968476817227812) (lf 1564833)) (node (lf 106115624304824) (lf 622644) (lf 106115624304824) (lf 106115624304824)) (node (lf 123709890977949) (lf 120952655151112) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846315739) (lf 891789696731021320) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 891803995751956615) (lf 3178765) (lf 1098992666072973320) (lf 891803995751956615)) (node (lf 57728185999369) (lf 15033171984) (lf 1044936275599753272) (lf 57728185999369)) (node (lf 59929625501773) (lf 1080959575597154350) (lf 59929625501773) (lf 59929625501773)) (node (lf 108807751488355205487820840) (lf 936838888822538276) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5570256915) (lf 3211577) (lf 8560235083095773691916) (lf 5570256915)) (node (lf 33538661834789) (lf 117658213859356) (lf 1099005860212703320) (lf 33538661834789)) (node (lf 50033618214931) (lf 8855392024062220468288) (lf 50033618214931) (lf 50033618214931)) (node (lf 16040943791) (lf 1098983324385181746) (lf 16040943791) (lf 16040943791))) (node (node (lf 14698373275) (lf 3490139) (lf 9003056024455457079316) (lf 14698373275)) (node (lf 94905178124558541550665754) (lf 900812289283096616) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12691792317210438565960) (lf 8265123246295321624660) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2023543) (lf 990906273606893648) (lf 2023543) (lf 2023543))) (node (node (lf 4362346513) (lf 3441023) (lf 1098969576328855590) (lf 4362346513)) (node (lf 56630687899719) (lf 138550679928886) (lf 56630687899719) (lf 56630687899719)) (node (lf 778327) (lf 801717705861644300) (lf 778327) (lf 778327)) (node (lf 114852675792889672121417788) (lf 990873288056143880) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13624254603) (lf 3375389) (lf 666609716570521612) (lf 13624254603)) (node (lf 102816082649227) (lf 131948911951888) (lf 1044938474623008828) (lf 102816082649227)) (node (lf 131405532717255) (lf 8855446057362144362542) (lf 131405532717255) (lf 131405532717255)) (node (lf 1117024664621465768) (lf 1099000915631702052) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 10182836931262867980292) (lf 3227975) (lf 738671708655091732) (lf 10182836931262867980292)) (node (lf 93091568025198314593337380) (lf 8265042150715703230492) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1089990970819895442) (lf 8265096218100487585864) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 132507192074449) (lf 936852082962071612) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 103914386186389) (lf 3162467) (lf 801730899531415588) (lf 103914386186389)) (node (lf 35738222026781) (lf 963862685006004264) (lf 35738222026781) (lf 35738222026781)) (node (lf 138003407855819) (lf 9298276037806919712880) (lf 138003407855819) (lf 138003407855819)) (node (lf 9150697582724241866934) (lf 1098993770618060882) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1466531) (lf 548916) (lf 8560136024794692288562) (lf 1466531)) (node (lf 1035945575865450695) (lf 13422395464) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 123709957996704) (lf 1044957718492545036) (lf 123709957996704) (lf 123709957996704)) (node (lf 1139548160517701820) (lf 1098968476816801800) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 1138823) (lf 1827007) (lf 990889780730806280) (lf 1138823)) (node (lf 100616656707719) (lf 1008923975214694486) (lf 945853784188928050) (lf 100616656707719)) (node (lf 15638012103) (lf 123159127523406) (lf 15638012103) (lf 15638012103)) (node (lf 7852630117) (lf 1004417076045676564) (lf 7852630117) (lf 7852630117))) (node (node (lf 85771370446980) (lf 3326247) (lf 6936777489418304241676) (lf 85771370446980)) (node (lf 3154452497) (lf 138546787221520) (lf 936859779073704010) (lf 3154452497)) (node (lf 53331750395977) (lf 1080980466318344244) (lf 53331750395977) (lf 53331750395977)) (node (lf 1941613) (lf 1044940128051331110) (lf 1941613) (lf 1941613))) (node (node (lf 1237127) (lf 3490127) (lf 9002812830075578630164) (lf 1237127)) (node (lf 1515577) (lf 9150566931048665137180) (lf 1515577) (lf 1515577)) (node (lf 134704470319253) (lf 1080980466318344268) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846315731) (lf 1044943972181205062) (lf 16846315731) (lf 16846315731))) (node (node (lf 8117414157133615890572) (lf 3457393) (lf 909817290588504100) (lf 8117414157133615890572)) (node (lf 516155) (lf 113261375242286) (lf 516155) (lf 516155)) (node (lf 68725987057741) (lf 103360468844552) (lf 68725987057741) (lf 68725987057741)) (node (lf 136905708437688) (lf 1062977062656868447) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 1220741) (lf 3285391) (lf 936857579513495560) (lf 1220741)) (node (lf 7046766631) (lf 1116985074618007568) (lf 8560181064089500958776) (lf 7046766631)) (node (lf 129207314768011) (lf 131956025983066) (lf 129207314768011) (lf 129207314768011)) (node (lf 16577781927) (lf 747687704472633380) (lf 16577781927) (lf 16577781927))) (node (node (lf 1140957193) (lf 3326259) (lf 8707709956493916209164) (lf 1140957193)) (node (lf 92487031301390908245950482) (lf 1135030259721961488) (lf 1098992666073038928) (lf 92487031301390908245950482)) (node (lf 123709085573321) (lf 954865381221695546) (lf 123709085573321) (lf 123709085573321)) (node (lf 16913400045) (lf 1098971775352168490) (lf 16913400045) (lf 16913400045))) (node (node (lf 6107144219) (lf 3424599) (lf 936830092259754004) (lf 6107144219)) (node (lf 136901614297257) (lf 123156577386536) (lf 136901614297257) (lf 136901614297257)) (node (lf 9076798001593970114710) (lf 8265096221399022469198) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 112434528969722038816768052) (lf 1044946177043005514) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1564827) (lf 3539321) (lf 9003074047650059616292) (lf 1564827)) (node (lf 614467) (lf 14630469684) (lf 614467) (lf 614467)) (node (lf 139103322218709) (lf 127550328922120) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846119099) (lf 1044912086343319560) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 79791760605864921497911300) (lf 3293453) (lf 127550328864776) (lf 79791760605864921497911300)) (node (lf 128105521160357) (lf 95661001654288) (lf 9003074058645175894072) (lf 128105521160357)) (node (lf 12249124504285802504266) (lf 7379535394676855488558) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 108807751488355205353373736) (lf 105014367027236) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 10403094675) (lf 3440955) (lf 1098955282677694476) (lf 10403094675)) (node (lf 64324987412517) (lf 136349911810076) (lf 64324987412517) (lf 64324987412517)) (node (lf 102158438020455122562727954) (lf 9150548936441364922432) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1974385) (lf 936849883938816056) (lf 1974385) (lf 1974385))) (node (node (lf 51129505521677) (lf 3244381) (lf 7674593222366639472676) (lf 51129505521677)) (node (lf 138001394393267) (lf 9150404808059149271080) (lf 138001394393267) (lf 138001394393267)) (node (lf 1794139) (lf 8265123247394833252438) (lf 1794139) (lf 1794139)) (node (lf 8121147447) (lf 1062963868517261392) (lf 8121147447) (lf 8121147447))) (node (node (lf 12953329821) (lf 1335312) (lf 801734198066298922) (lf 12953329821)) (node (lf 56630687883271) (lf 131953878499386) (lf 56630687883271) (lf 56630687883271)) (node (lf 1827031) (lf 909804096918732812) (lf 1827031) (lf 1827031)) (node (lf 139105067245789) (lf 747687700647411720) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 13624369291) (lf 3490077) (lf 6789140486433576091660) (lf 13624369291)) (node (lf 837765199679471754) (lf 900825483422728208) (lf 8707908141265799938108) (lf 837765199679471754)) (node (lf 8781650092566125297862) (lf 1008906378532012084) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1925227) (lf 860288695038050342) (lf 1925227) (lf 1925227))) (node (node (lf 83418980840616371454885892) (lf 3375433) (lf 6567788569145960087572) (lf 83418980840616371454885892)) (node (lf 31339772796967) (lf 963856087936237596) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327403610195) (lf 9150548940839411433544) (lf 64327403610195) (lf 64327403610195)) (node (lf 132507124990160) (lf 1044938474623066172) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 121508719730843) (lf 3309923) (lf 9002812838871671652388) (lf 121508719730843)) (node (lf 68723570860061) (lf 8265069178910537269288) (lf 68723570860061) (lf 68723570860061)) (node (lf 9224371956933029675162) (lf 76972189384712) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 66528306077785) (lf 120952655151192) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10773348921001831055364) (lf 13423108168) (lf 7748524321546269409330) (lf 10773348921001831055364)) (node (lf 1035945575865442438) (lf 119860189937736) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 876647) (lf 1099000914021089292) (lf 876647) (lf 876647)) (node (lf 1056879) (lf 990883183660941320) (lf 1056879) (lf 1056879)))))) (node (node (node (node (node (lf 155653) (lf 974959) (lf 909820588183601160) (lf 155653)) (node (lf 1368103) (lf 16912769148) (lf 7674755359649806499890) (lf 1368103)) (node (lf 57730333745223) (lf 13825065036) (lf 57730333745223) (lf 57730333745223)) (node (lf 942115) (lf 765693306889125908) (lf 942115) (lf 942115))) (node (node (lf 42332338626571) (lf 3490079) (lf 8117306059743079727116) (lf 42332338626571)) (node (lf 1433647) (lf 1116998268757737488) (lf 936857580050448454) (lf 1433647)) (node (lf 1712209) (lf 900825483422728244) (lf 1712209) (lf 1712209)) (node (lf 7181262891) (lf 891803992060379174) (lf 7181262891) (lf 7181262891))) (node (node (lf 10537312389) (lf 3195211) (lf 9002776801278559600660) (lf 10537312389)) (node (lf 101717107957911) (lf 8265069172313467502620) (lf 101717107957911) (lf 101717107957911)) (node (lf 64327672078421) (lf 9298276015816687157320) (lf 64327672078421) (lf 64327672078421)) (node (lf 8255348851) (lf 936857580520210502) (lf 8255348851) (lf 8255348851))) (node (node (lf 121506840682637) (lf 3260777) (lf 8707691955289546227748) (lf 121506840682637)) (node (lf 106115557187741) (lf 8265105207707556298792) (lf 106115557187741) (lf 106115557187741)) (node (lf 53332555817037) (lf 122605478772744) (lf 53332555817037) (lf 53332555817037)) (node (lf 113643749955258445950943288) (lf 129755190755416) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 1089541) (lf 8658067521) (lf 936849882931986440) (lf 1089541)) (node (lf 8486322024707362447522) (lf 1008892084880637968) (lf 1044932977064869938) (lf 8486322024707362447522)) (node (lf 50033081294923) (lf 119860995244116) (lf 50033081294923) (lf 50033081294923)) (node (lf 7047274567) (lf 122605479329812) (lf 7047274567) (lf 7047274567))) (node (node (lf 5301723143) (lf 3326251) (lf 7305739392490930634764) (lf 5301723143)) (node (lf 4362412049) (lf 963886874261880848) (lf 1062960569982320714) (lf 4362412049)) (node (lf 62127843418129) (lf 7822284278442500816950) (lf 62127843418129) (lf 62127843418129)) (node (lf 110016824881924623630630988) (lf 1099000915765919782) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 14429642887) (lf 3260753) (lf 7674692292762348781588) (lf 14429642887)) (node (lf 66524816023607) (lf 95668786282536) (lf 66524816023607) (lf 66524816023607)) (node (lf 1098999269653364884) (lf 1080981565829988428) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727597867123) (lf 1098987168514957382) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 221199) (lf 3178869) (lf 8117504231320823922724) (lf 221199)) (node (lf 1564855) (lf 131953073193006) (lf 1564855) (lf 1564855)) (node (lf 68725718556701) (lf 122609103093768) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389615707) (lf 1099008059235991647) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 4765048839) (lf 3408135) (lf 1098987168514752520) (lf 4765048839)) (node (lf 2751766537) (lf 12885426192) (lf 9002920936257845018680) (lf 2751766537)) (node (lf 1053962173398212746) (lf 136355548954736) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 66528037642341) (lf 860288694903832612) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 82209907356971112272592904) (lf 3359031) (lf 7674755338759085572108) (lf 82209907356971112272592904)) (node (lf 1089973376620322978) (lf 100066027552796) (lf 9003074071839315427408) (lf 1089973376620322978)) (node (lf 123159329751240) (lf 9298059838636526469184) (lf 123159329751240) (lf 123159329751240)) (node (lf 7449927727) (lf 1004411580500721714) (lf 7449927727) (lf 7449927727))) (node (node (lf 10537361547) (lf 3227993) (lf 9002956945263654748180) (lf 10537361547)) (node (lf 16711622825) (lf 6715398561528040243240) (lf 16711622825) (lf 16711622825)) (node (lf 66526963769431) (lf 8265123242996786741326) (lf 66526963769431) (lf 66526963769431)) (node (lf 139104664576213) (lf 1098989367538212938) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1564815) (lf 3416479) (lf 7674674288259443916838) (lf 1564815)) (node (lf 1638532) (lf 105565330604086) (lf 1638532) (lf 1638532)) (node (lf 1008927827197329564) (lf 134155384815624) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 68727329366109) (lf 801722100888010760) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 2885787659) (lf 3391763) (lf 1098999263142838280) (lf 2885787659)) (node (lf 127555698237606) (lf 963865983540641808) (lf 8117504244514963456060) (lf 127555698237606)) (node (lf 100949364644900102929465358) (lf 8855301942174068244526) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136904835915945) (lf 1044940127917113380) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 12013756563) (lf 3408193) (lf 6125057704176870785044) (lf 12013756563)) (node (lf 31339638464533) (lf 900805692213329948) (lf 31339638464533) (lf 31339638464533)) (node (lf 133605361361107) (lf 927851479636213832) (lf 133605361361107) (lf 133605361361107)) (node (lf 7584194665) (lf 1044936275599810616) (lf 7584194665) (lf 7584194665))) (node (node (lf 85835946946058649289785356) (lf 3375457) (lf 9002776810074652622884) (lf 85835946946058649289785356)) (node (lf 7010609527555859234970) (lf 8855301938875533361192) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 104576584825608357357961242) (lf 9298167937122211463254) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130775) (lf 122609640079442) (lf 16712130775) (lf 16712130775))) (node (node (lf 303139) (lf 10469531676) (lf 7305739413381651562546) (lf 303139)) (node (lf 98531217821735768159698950) (lf 116561118134336) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 106390194929471084095537184) (lf 1004418175020449804) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 139104664527069) (lf 891802890870751240) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 155659) (lf 2056415) (lf 828760191729549320) (lf 155659)) (node (lf 56628540203047) (lf 1008916278633300040) (lf 8560199075189475590194) (lf 56628540203047)) (node (lf 48933703852041) (lf 15033172044) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892515) (lf 846758100181942292) (lf 1892515) (lf 1892515))) (node (node (lf 9887797105876965343236) (lf 3260709) (lf 7674593209172499939340) (lf 9887797105876965343236)) (node (lf 131403384971431) (lf 1080973869248479248) (lf 990900775847395398) (lf 131403384971431)) (node (lf 44535523155985) (lf 1135012667535654964) (lf 44535523155985) (lf 44535523155985)) (node (lf 15906726059) (lf 936839988334166054) (lf 15906726059) (lf 15906726059))) (node (node (lf 954848892909928580) (lf 3342667) (lf 7453286327881157722132) (lf 954848892909928580)) (node (lf 135802102669463) (lf 8265096193911231774748) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726248130400632852) (lf 1008919572671742028) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 111830139851395719213236274) (lf 108864469663814) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 121508719730837) (lf 3195245) (lf 8117414159328276348964) (lf 121508719730837)) (node (lf 105565801365660) (lf 9298167911833444024360) (lf 105565801365660) (lf 105565801365660)) (node (lf 51133398294557) (lf 105014500835336) (lf 51133398294557) (lf 51133398294557)) (node (lf 113643749955257345633878072) (lf 134155384815704) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 1409392645) (lf 8657969249) (lf 1098979471933243400) (lf 1409392645)) (node (lf 1384489) (lf 864783491727163408) (lf 9003056040948131495986) (lf 1384489)) (node (lf 99739700883462732043010058) (lf 138552693194836) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040927463) (lf 1044957719029415956) (lf 16040927463) (lf 16040927463))) (node (node (lf 11745222791) (lf 3260721) (lf 8560117989505461846028) (lf 11745222791)) (node (lf 1369129474180055056) (lf 1080981565829988368) (lf 945870276863344720) (lf 1369129474180055056)) (node (lf 62128917192721) (lf 9150539923744552026166) (lf 62128917192721) (lf 62128917192721)) (node (lf 13429788191944845590604) (lf 1004417077522071594) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 10738647188) (lf 3195219) (lf 8560136008302017871892) (lf 10738647188)) (node (lf 66524279119913) (lf 105564391079976) (lf 66524279119913) (lf 66524279119913)) (node (lf 103367511432038939215052822) (lf 1117012562409111628) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528306044981) (lf 945866978798223434) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1319067) (lf 3252619) (lf 9002956954059747770404) (lf 1319067)) (node (lf 96718788228421268288241696) (lf 12482723892) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 105181121531399715726983196) (lf 12818513928) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 16980599019) (lf 801717702841434120) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11208417415) (lf 3227913) (lf 114355115524104) (lf 11208417415)) (node (lf 3825541129) (lf 14227767312) (lf 8560226100085774745656) (lf 3825541129)) (node (lf 59929625469003) (lf 864786790262145070) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129453998121) (lf 1004411579561197604) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3422724115) (lf 3506487) (lf 8117504218126684389388) (lf 3422724115)) (node (lf 33538930286643) (lf 10469605404) (lf 1044956066809086040) (lf 33538930286643)) (node (lf 131956429430984) (lf 1080969471202000960) (lf 131956429430984) (lf 131956429430984)) (node (lf 16175194319) (lf 1004423675128807474) (lf 16175194319) (lf 16175194319))) (node (node (lf 14698111123) (lf 3359067) (lf 1098959680724205588) (lf 14698111123)) (node (lf 33539064487963) (lf 819747494782468136) (lf 33539064487963) (lf 33539064487963)) (node (lf 66526426865737) (lf 8043744303011894837332) (lf 66526426865737) (lf 66526426865737)) (node (lf 136355885498580) (lf 114362027802704) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 2214830097) (lf 3359103) (lf 8117504232420335550502) (lf 2214830097)) (node (lf 47834058006599) (lf 123157516910646) (lf 47834058006599) (lf 47834058006599)) (node (lf 1826911) (lf 1004392886252634124) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658419804) (lf 909808493555515400) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 9597722763) (lf 3277077) (lf 6051198665889813790732) (lf 9597722763)) (node (lf 10994736874783047434250) (lf 100059182432272) (lf 8560235109484052758588) (lf 10994736874783047434250)) (node (lf 114912858300559) (lf 954858784151928878) (lf 114912858300559) (lf 114912858300559)) (node (lf 132506789159081) (lf 1062972118612672548) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1220629) (lf 3547567) (lf 6936714443421567451156) (lf 1220629)) (node (lf 64325524299813) (lf 8265006121918684200988) (lf 64325524299813) (lf 64325524299813)) (node (lf 1089990970954121427) (lf 1080973869248512072) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 111225898279995991999184976) (lf 891816086688284732) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 85837127663780156267462668) (lf 3490145) (lf 7453286336677250744356) (lf 85837127663780156267462668)) (node (lf 9224227823600260169882) (lf 8265042157312772997160) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 121510733439131) (lf 9298276025712291807322) (lf 121510733439131) (lf 121510733439131)) (node (lf 16577781975) (lf 1044957723190165586) (lf 16577781975) (lf 16577781975))) (node (node (lf 1351843) (lf 11275624488) (lf 7674692309255023198258) (lf 1351843)) (node (lf 127008023060679) (lf 131954281152576) (lf 127008023060679) (lf 127008023060679)) (node (lf 123709958095056) (lf 990868890211549196) (lf 123709958095056) (lf 123709958095056)) (node (lf 1139548161054703836) (lf 990882084149297160) (lf 1139548161054703836) (lf 1139548161054703836))))) (node (node (node (node (lf 1138821) (lf 2023615) (lf 936846584397053960) (lf 1138821)) (node (lf 100617059377319) (lf 981897979403911246) (lf 8117504239017405317170) (lf 100617059377319)) (node (lf 12101460473106039095304) (lf 116562057658446) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 7315726437) (lf 909808494965243924) (lf 7315726437) (lf 7315726437))) (node (node (lf 85771370446980) (lf 3211559) (lf 7674611223571009454092) (lf 85771370446980)) (node (lf 1071961176664227982) (lf 119852807847952) (lf 8707908146763358076998) (lf 1071961176664227982)) (node (lf 62128917192783) (lf 1080977167783411764) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846250155) (lf 122606687289382) (lf 16846250155) (lf 16846250155))) (node (node (lf 5838659591) (lf 3408207) (lf 8117369114535909539860) (lf 5838659591)) (node (lf 9076653869361651925142) (lf 9150548916650155622428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510330785941) (lf 963886874261880908) (lf 121510330785941) (lf 121510330785941)) (node (lf 16443662515) (lf 1004423676470984774) (lf 16443662515) (lf 16443662515))) (node (node (lf 8117414157133615939732) (lf 3342701) (lf 891802892078989348) (lf 8117414157133615939732)) (node (lf 138551150198940) (lf 105564793733166) (lf 138551150198940) (lf 138551150198940)) (node (lf 53332555767885) (lf 97862910623752) (lf 53332555767885) (lf 53332555767885)) (node (lf 136905641238713) (lf 1062972122370768988) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 11074117765) (lf 3195139) (lf 1044938474622779400) (lf 11074117765)) (node (lf 57727112241189) (lf 963862685005709328) (lf 9002857885863061717048) (lf 57727112241189)) (node (lf 129207314800843) (lf 136353804124246) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911047) (lf 1098959680724262932) (lf 16040911047) (lf 16040911047))) (node (node (lf 9346855575561) (lf 3195187) (lf 7674692288364302270476) (lf 9346855575561)) (node (lf 1369155863667081232) (lf 1135026961187029008) (lf 990906273405534288) (lf 1369155863667081232)) (node (lf 101553901350691461298487312) (lf 9150666024534118629430) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 138554573168874) (lf 1004423674591936554) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 12349341844) (lf 3342675) (lf 9002902902068126203924) (lf 12349341844)) (node (lf 12953526455) (lf 116559507521576) (lf 12953526455) (lf 12953526455)) (node (lf 999917328870719638) (lf 1135030259721961548) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 112434676557187077582389332) (lf 122609103208522) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1826977) (lf 3449251) (lf 8560280132286187012132) (lf 1826977)) (node (lf 106115624304800) (lf 13825065012) (lf 106115624304800) (lf 106115624304800)) (node (lf 139103053766869) (lf 122610311200776) (lf 139103053766869) (lf 139103053766869)) (node (lf 16846315707) (lf 936825693675814920) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 40134926016521) (lf 3195149) (lf 1044950569250865160) (lf 40134926016521)) (node (lf 101716168335525) (lf 16107044880) (lf 1062950674377670712) (lf 101716168335525)) (node (lf 51132727140365) (lf 1135002771930906670) (lf 51132727140365) (lf 51132727140365)) (node (lf 108807456308923179341512744) (lf 945860936114782244) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5570453523) (lf 3309881) (lf 990868890010189836) (lf 5570453523)) (node (lf 33538661834773) (lf 119857237147676) (lf 1099008059235991640) (lf 33538661834773)) (node (lf 102158438020456222141603906) (lf 9150539929242110165056) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040911055) (lf 1098976173398679602) (lf 16040911055) (lf 16040911055))) (node (node (lf 8043618171440365453450) (lf 3539291) (lf 9003074038853966594068) (lf 8043618171440365453450)) (node (lf 94905178124558541550600218) (lf 1008898681950601256) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12691900407449987498068) (lf 9150566961834990714964) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 8121147507) (lf 1004423677142073424) (lf 8121147507) (lf 8121147507))) (node (node (lf 6509830161) (lf 3473791) (lf 8560280133385698639910) (lf 6509830161)) (node (lf 56630687948871) (lf 105565599039546) (lf 56630687948871) (lf 56630687948871)) (node (lf 778319) (lf 846753702135431180) (lf 778319) (lf 778319)) (node (lf 114852565098911132447113276) (lf 1044916484389896200) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 11476787339) (lf 3391773) (lf 8559955859918876213260) (lf 11476787339)) (node (lf 129205167055019) (lf 864791188308672528) (lf 1098981670956761148) (lf 129205167055019)) (node (lf 113813078204559) (lf 9150666020136072118318) (lf 113813078204559) (lf 113813078204559)) (node (lf 1080992019110232232) (lf 1004396186532397094) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 10182981046450943836164) (lf 3260743) (lf 8560027921910960783380) (lf 10182981046450943836164)) (node (lf 93091568025198314593337364) (lf 9150485866255372320796) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1089990970954113170) (lf 9150539933640156676168) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 132507057856721) (lf 105015977639996) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 121506572230805) (lf 3195235) (lf 8117369123332002562084) (lf 121506572230805)) (node (lf 68723839311931) (lf 981877083783921704) (lf 68723839311931) (lf 68723839311931)) (node (lf 120410684874907) (lf 105013293342740) (lf 120410684874907) (lf 120410684874907)) (node (lf 2039929) (lf 1098993765584724050) (lf 2039929) (lf 2039929))) (node (node (lf 1351717) (lf 12885426211) (lf 9002857882564526833714) (lf 1351717)) (node (lf 963883583378350214) (lf 113263120072776) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 843877) (lf 1062926485121916940) (lf 843877) (lf 843877)) (node (lf 1139544861982818492) (lf 828753594659684360) (lf 1139544861982818492) (lf 1139544861982818492))))) (node (node (node (node (lf 1204359) (lf 1126035162746568894) (lf 1044932977064558600) (lf 1204359)) (node (lf 127005875314855) (lf 1008926174237950042) (lf 8117513246216660074546) (lf 127005875314855)) (node (lf 128107132035271) (lf 131955220676686) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693605) (lf 945837291984273428) (lf 7315693605) (lf 7315693605))) (node (node (lf 10470137988) (lf 3162411) (lf 801717705391882252) (lf 10470137988)) (node (lf 7583686697) (lf 954876376337989648) (lf 8117504252211544850506) (lf 7583686697)) (node (lf 62127843418185) (lf 1135023662652096564) (lf 62127843418185) (lf 62127843418185)) (node (lf 68727060930667) (lf 1044926379995160614) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1499287) (lf 3539279) (lf 6936804515414115024916) (lf 1499287)) (node (lf 35737953558581) (lf 9298140883638609985564) (lf 35737953558581) (lf 35737953558581)) (node (lf 16443482325) (lf 1117009263874179148) (lf 16443482325) (lf 16443482325)) (node (lf 16846315699) (lf 1044957722384859206) (lf 16846315699) (lf 16846315699))) (node (node (lf 270363) (lf 3482023) (lf 8560199067492894195748) (lf 270363)) (node (lf 516151) (lf 116559910174766) (lf 516151) (lf 516151)) (node (lf 53332555702301) (lf 122608163454984) (lf 53332555702301) (lf 53332555702301)) (node (lf 136905708339384) (lf 1062977070374420584) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 1351813) (lf 3293443) (lf 108857557303304) (lf 1351813)) (node (lf 31338833174537) (lf 11677319184) (lf 8707755016679445807160) (lf 31338833174537)) (node (lf 128657491869899) (lf 138553095848026) (lf 128657491869899) (lf 128657491869899)) (node (lf 15503777959) (lf 1004393987374891044) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361882121) (lf 3375413) (lf 9002857861673805905932) (lf 44531361882121)) (node (lf 92487031319405306755432466) (lf 1117024657037197328) (lf 8560280156475442823248) (lf 92487031319405306755432466)) (node (lf 132505178595529) (lf 8265105217603160948794) (lf 132505178595529) (lf 132505178595529)) (node (lf 1957999) (lf 1099000916034355242) (lf 1957999) (lf 1957999))) (node (node (lf 3959644179) (lf 3490135) (lf 8117504222524730900500) (lf 3959644179)) (node (lf 16711622839) (lf 131952670539816) (lf 16711622839) (lf 16711622839)) (node (lf 53332287348821) (lf 8043744299713359953998) (lf 53332287348821) (lf 53332287348821)) (node (lf 112434676543674628493180980) (lf 1044946171204460618) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1826971) (lf 3187075) (lf 7305712385186817523750) (lf 1826971)) (node (lf 680003) (lf 15033172020) (lf 680003) (lf 680003)) (node (lf 123709890928797) (lf 127558314950664) (lf 123709890928797) (lf 123709890928797)) (node (lf 9298289549712696230074) (lf 1098955282677071880) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 9740205152082650513412) (lf 3326221) (lf 129749620555784) (lf 9740205152082650513412)) (node (lf 101166412513444) (lf 819750793317302288) (lf 7453376421863937851452) (lf 101166412513444)) (node (lf 12249124504285802504204) (lf 7379562416274619760686) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 136905372803303) (lf 90166329540644) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 12013707411) (lf 3506491) (lf 8560280119092047478796) (lf 12013707411)) (node (lf 64324987412501) (lf 138548935098396) (lf 64324987412501) (lf 64324987412501)) (node (lf 102158438020456222074355730) (lf 8265123235300205346880) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 62129856946281) (lf 105015709204536) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 33537050976269) (lf 3277149) (lf 747687704002871332) (lf 33537050976269)) (node (lf 103916399583387) (lf 7379535391378320605224) (lf 103916399583387) (lf 103916399583387)) (node (lf 51133398278219) (lf 9150566962934502342742) (lf 51133398278219) (lf 51133398278219)) (node (lf 7986798679) (lf 1062972121565462608) (lf 7986798679) (lf 7986798679))) (node (node (lf 15100813469) (lf 123156241842192) (lf 9002812842170206535722) (lf 15100813469)) (node (lf 98531217821735768226848834) (lf 138550948364346) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1827023) (lf 1004413776973873164) (lf 1827023) (lf 1827023)) (node (lf 139105067245757) (lf 765702099425329160) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 13624500363) (lf 3522845) (lf 6936714439023520940044) (lf 13624500363)) (node (lf 1053944579064422562) (lf 954868679756480528) (lf 9003056046445689634876) (lf 1053944579064422562)) (node (lf 8191291231262545068174) (lf 1080963973643681844) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8255283307) (lf 1004403883113906214) (lf 8255283307) (lf 8255283307))) (node (node (lf 10182981059645553156100) (lf 3408201) (lf 6936723450620822208532) (lf 10182981059645553156100)) (node (lf 93696104730989123407855654) (lf 981870486714155036) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 48933972369429) (lf 8265123239698251857992) (lf 48933972369429) (lf 48933972369429)) (node (lf 132507124957392) (lf 1044957721713770556) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 88521223348365) (lf 3342691) (lf 6936804524210208047140) (lf 88521223348365)) (node (lf 35738221977629) (lf 8855364989270316662824) (lf 35738221977629) (lf 35738221977629)) (node (lf 9224371956933029609626) (lf 122604941836296) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 66528306077753) (lf 122610311200856) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88255274414891845003001860) (lf 15033720928) (lf 891810588660383794) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 123158724870216) (lf 1646665) (lf 1646665)) (node (lf 942183) (lf 738671709124853780) (lf 942183) (lf 942183)) (node (lf 1056863) (lf 1044926379994693640) (lf 1056863) (lf 1056863)))))) (node (node (node (node (node (lf 286725) (lf 115457138689183988937637950) (lf 93464394285064) (lf 286725)) (node (lf 30239724216359) (lf 138546787147828) (lf 7748542335944778924082) (lf 30239724216359)) (node (lf 48933166964745) (lf 14227767372) (lf 48933166964745) (lf 48933166964745)) (node (lf 106994141370981130044981282) (lf 1004396185324437524) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42333143932939) (lf 3178789) (lf 8560027917512914272268) (lf 42333143932939)) (node (lf 3154468903) (lf 109956263641104) (lf 8117504250012521594950) (lf 3154468903)) (node (lf 44535523156041) (lf 954868679756480564) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040960235) (lf 1004411579695415334) (lf 16040960235) (lf 16040960235))) (node (node (lf 14295474325) (lf 3244363) (lf 6789203541226405904404) (lf 14295474325)) (node (lf 135802102669491) (lf 8855364982673246896156) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133264076821) (lf 954876376337989708) (lf 51133264076821) (lf 51133264076821)) (node (lf 7852679251) (lf 1004417079401119814) (lf 7852679251) (lf 7852679251))) (node (node (lf 121508719763613) (lf 3309929) (lf 9002839860469435924516) (lf 121508719763613)) (node (lf 139101174472891) (lf 9150548923247225389096) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725987057755) (lf 105014366601224) (lf 68725987057755) (lf 68725987057755)) (node (lf 113643749955258445950812216) (lf 129749620613208) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 872488965) (lf 8658034801) (lf 101160975794184) (lf 872488965)) (node (lf 8486285992611741450374) (lf 1080949679992307728) (lf 1098976173398622258) (lf 8486285992611741450374)) (node (lf 50032947060747) (lf 123159530176596) (lf 50032947060747) (lf 50032947060747)) (node (lf 7047274535) (lf 990873288258060308) (lf 7047274535) (lf 7047274535))) (node (node (lf 5301985295) (lf 3178801) (lf 7674674273965792755724) (lf 5301985295)) (node (lf 7583834153) (lf 1080980466318344208) (lf 8560280153176907939914) (lf 7583834153)) (node (lf 62128917192777) (lf 8265006136212335362102) (lf 62128917192777) (lf 62128917192777)) (node (lf 13429788193594314408036) (lf 891806191083634730) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 14429905047) (lf 3293521) (lf 7748479269057321205780) (lf 14429905047)) (node (lf 66524279136297) (lf 11274715176) (lf 66524279136297) (lf 66524279136297)) (node (lf 1761367) (lf 1117010363385823308) (lf 1761367) (lf 1761367)) (node (lf 68727329415221) (lf 1099000917913403462) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 778267) (lf 3195253) (lf 8560226089090658467876) (lf 778267)) (node (lf 1564847) (lf 136351119769646) (lf 1564847) (lf 1564847)) (node (lf 68725718491165) (lf 114355585286152) (lf 68725718491165) (lf 68725718491165)) (node (lf 8389615675) (lf 1099008066416705644) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 79187223900077411688054791) (lf 3457287) (lf 1044946171204288520) (lf 79187223900077411688054791)) (node (lf 7046766629) (lf 13422362640) (lf 7748569360841078079544) (lf 7046766629)) (node (lf 51132727140427) (lf 138554572243056) (lf 51132727140427) (lf 51132727140427)) (node (lf 66527500738633) (lf 846766896274964516) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1204243) (lf 3408183) (lf 909804096448970764) (lf 1204243)) (node (lf 1089971177395601554) (lf 102265050841116) (lf 1044950569250914386) (lf 1089971177395601554)) (node (lf 131955422773448) (lf 927847081589702720) (lf 131955422773448) (lf 131955422773448)) (node (lf 7449731119) (lf 936846585403932722) (lf 7449731119) (lf 7449731119))) (node (node (lf 12550643867) (lf 3277145) (lf 990873288056700948) (lf 12550643867)) (node (lf 1116998273120780456) (lf 7084333443002902364200) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 66526426882121) (lf 8855446074954330406990) (lf 66526426882121) (lf 66526426882121)) (node (lf 139104933028053) (lf 1099000918181838922) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1826959) (lf 3473789) (lf 7674737338654227218470) (lf 1826959)) (node (lf 14228717700) (lf 109963377180726) (lf 14228717700) (lf 14228717700)) (node (lf 1135030266232520860) (lf 666609717040283660) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 68727329366077) (lf 828743699054886920) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 5033271307) (lf 3178773) (lf 1062977062656868360) (lf 5033271307)) (node (lf 127555698237604) (lf 1008901980485435408) (lf 8560226102284798001212) (lf 127555698237604)) (node (lf 100949364644900102929432590) (lf 9150449847353957941294) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 128108608430249) (lf 1044925280483532836) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 14161240211) (lf 3440961) (lf 6272631656766815633428) (lf 14161240211)) (node (lf 64325255864357) (lf 1134992876326256668) (lf 64325255864357) (lf 64325255864357)) (node (lf 120410819158163) (lf 963880277192048712) (lf 120410819158163) (lf 120410819158163)) (node (lf 8657969261) (lf 1098983324787834936) (lf 8657969261) (lf 8657969261))) (node (node (lf 85837127537679366701088780) (lf 3408225) (lf 6789203550022498926628) (lf 85837127537679366701088780)) (node (lf 9224227824150620029098) (lf 9150449844055423057960) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 104576584825608357357895706) (lf 8855446081551400173658) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130743) (lf 990907373118521426) (lf 16712130743) (lf 16712130743))) (node (node (lf 319523) (lf 864776894858919964) (lf 7674674294856513683506) (lf 319523)) (node (lf 118211393167559) (lf 117660629778496) (lf 118211393167559) (lf 118211393167559)) (node (lf 106390194929471084095471648) (lf 105012756414476) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 139104664527037) (lf 909817289648668680) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 286739) (lf 2056383) (lf 846774590507466760) (lf 286739)) (node (lf 56628003266567) (lf 117653516156963) (lf 9002920932959310135346) (lf 56628003266567)) (node (lf 57729796874249) (lf 16107044940) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990891) (lf 1004406080929234964) (lf 1990891) (lf 1990891))) (node (node (lf 9887797112474035109892) (lf 3309861) (lf 747674509863337996) (lf 9887797112474035109892)) (node (lf 855780147877691534) (lf 113254932774928) (lf 1044943972181147718) (lf 855780147877691534)) (node (lf 53331750412361) (lf 1135017065582231604) (lf 53331750412361) (lf 53331750412361)) (node (lf 16040943819) (lf 945860936248999974) (lf 16040943819) (lf 16040943819))) (node (node (lf 1237015) (lf 3375437) (lf 7674647256766074994708) (lf 1237015)) (node (lf 135801968418983) (lf 8043744272225569259548) (lf 135801968418983) (lf 135801968418983)) (node (lf 12544308438262711230484) (lf 1080977167783411788) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 16577896691) (lf 108858027212870) (lf 16577896691) (lf 16577896691))) (node (node (lf 121508719730829) (lf 3244397) (lf 8560136017098110894116) (lf 121508719730829)) (node (lf 138551351550138) (lf 11677368366) (lf 138551351550138) (lf 138551351550138)) (node (lf 68725718605901) (lf 122606686879752) (lf 68725718605901) (lf 68725718605901)) (node (lf 136905775554793) (lf 1044956066809110620) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 2483134469) (lf 8657838145) (lf 909830483788398600) (lf 2483134469)) (node (lf 2751782949) (lf 900812289282998288) (lf 9003074055346641010738) (lf 2751782949)) (node (lf 99740291179273090748661770) (lf 119861129461846) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577798375) (lf 1062930883168428052) (lf 16577798375) (lf 16577798375))) (node (node (lf 13892706439) (lf 3309873) (lf 9002839847275296391180) (lf 13892706439)) (node (lf 1369155863667130408) (lf 1135024762163740688) (lf 8117513262709334491216) (lf 1369155863667130408)) (node (lf 101553901350691461298487368) (lf 8265105215404137693238) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 13429788193594314358860) (lf 105014769680426) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 101165808402580) (lf 3227987) (lf 8707709960891962720276) (lf 101165808402580)) (node (lf 66524816023593) (lf 109962437656616) (lf 66524816023593) (lf 66524816023593)) (node (lf 135804116164807) (lf 1135026961187029068) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528305913909) (lf 1004418179181199434) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1319063) (lf 3375481) (lf 990882084149723172) (lf 1319063)) (node (lf 106115557171361) (lf 12885426228) (lf 106115557171361) (lf 106115557171361)) (node (lf 123709890978005) (lf 6376062984) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980599003) (lf 828739301008310280) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 13355901063) (lf 3293449) (lf 990906273405468680) (lf 13355901063)) (node (lf 7046897705) (lf 14362001424) (lf 9002947957855609290808) (lf 7046897705)) (node (lf 51132458688525) (lf 95662612316206) (lf 51132458688525) (lf 51132458688525)) (node (lf 66527500509225) (lf 909817291058266148) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 5570207763) (lf 3522871) (lf 8560226075896518934540) (lf 5570207763)) (node (lf 31339638579237) (lf 113260167282716) (lf 1098999263142838360) (lf 31339638579237)) (node (lf 1728595) (lf 8265069192104676802624) (lf 1728595) (lf 1728595)) (node (lf 16175194287) (lf 1044940128856637490) (lf 16175194287) (lf 16175194287))) (node (node (lf 12550627467) (lf 3391835) (lf 8560280123490093989908) (lf 12550627467)) (node (lf 94902964506261946789871642) (lf 837761893560385576) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 66526963769417) (lf 8265105231896812109908) (lf 66526963769417) (lf 66526963769417)) (node (lf 138554908754132) (lf 114355585351760) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 4362346525) (lf 3383707) (lf 9002947947960004640806) (lf 4362346525)) (node (lf 56630151028807) (lf 131953610063926) (lf 56630151028807) (lf 56630151028807)) (node (lf 794719) (lf 1004393985764278284) (lf 794719) (lf 794719)) (node (lf 114852675792889672658419772) (lf 936830091722391560) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 10403029131) (lf 3293461) (lf 6936642381429482881036) (lf 10403029131)) (node (lf 10994736881380117200906) (lf 105557411659792) (lf 9002956967253887303740) (lf 10994736881380117200906)) (node (lf 131405666967751) (lf 8855392014166615818286) (lf 131405666967751) (lf 131405666967751)) (node (lf 136904835670185) (lf 1098983323445657636) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 46731190509587) (lf 3162439) (lf 7305649324896429572116) (lf 46731190509587)) (node (lf 64325524299797) (lf 7896107269240841109532) (lf 64325524299797) (lf 64325524299797)) (node (lf 981902380739747986) (lf 8265069196502723313736) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 132507192107241) (lf 1004411581171810364) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 85837127663781805736230924) (lf 3514795) (lf 7674647265562168016932) (lf 85837127663781805736230924)) (node (lf 1548349) (lf 9150485872852442087464) (lf 1548349) (lf 1548349)) (node (lf 138003542139083) (lf 9150666047623862812768) (lf 138003542139083) (lf 138003542139083)) (node (lf 16577781943) (lf 1062964968028889170) (lf 16577781943) (lf 16577781943))) (node (node (lf 1368227) (lf 11274838056) (lf 846774592386596914) (lf 1368227)) (node (lf 118210990497927) (lf 136352327729216) (lf 118210990497927) (lf 118210990497927)) (node (lf 123709958095008) (lf 1004423672578670604) (lf 123709958095008) (lf 123709958095008)) (node (lf 1139548161054703804) (lf 1044925280483049480) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 1204357) (lf 1958111) (lf 945853783786012680) (lf 1204357)) (node (lf 96218610196615) (lf 1008919577168183374) (lf 8560226096787239862322) (lf 96218610196615)) (node (lf 99135754527527676485877768) (lf 117661569302606) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7852597349) (lf 1004413777510744084) (lf 7852597349) (lf 7852597349))) (node (node (lf 9463480452) (lf 3227943) (lf 765688908372852748) (lf 9463480452)) (node (lf 8781505959233624260750) (lf 123151745384464) (lf 9003056051943247773766) (lf 8781505959233624260750)) (node (lf 53331750412305) (lf 963886874261880884) (lf 53331750412305) (lf 53331750412305)) (node (lf 15772246187) (lf 990896932522786854) (lf 15772246187) (lf 15772246187))) (node (node (lf 5838921751) (lf 3440975) (lf 8560090972305744085012) (lf 5838921751)) (node (lf 9076653869361651826838) (lf 9298122869240100470812) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443416787) (lf 981901273039798348) (lf 16443416787) (lf 16443416787)) (node (lf 16577880275) (lf 1044943972181000255) (lf 16577880275) (lf 16577880275))) (node (node (lf 8117414157133615939724) (lf 3285391) (lf 8560181053094384680996) (lf 8117414157133615939724)) (node (lf 138551351550108) (lf 109962840309806) (lf 138551351550108) (lf 138551351550108)) (node (lf 68725987057749) (lf 122607492284424) (lf 68725987057749) (lf 68725987057749)) (node (lf 136905708437736) (lf 1098999263142862940) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 1155205) (lf 3219847) (lf 1098981670956531720) (lf 1155205)) (node (lf 3825541159) (lf 1008898681950502928) (lf 7674737348549831868472) (lf 3825541159)) (node (lf 120410416439435) (lf 138552827412566) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040911015) (lf 1099000914557960212) (lf 16040911015) (lf 16040911015))) (node (node (lf 1140973577) (lf 3227955) (lf 846753701665669132) (lf 1140973577)) (node (lf 1466419) (lf 1080987063388209168) (lf 1044949469739286608) (lf 1466419)) (node (lf 101553901350691461298454544) (lf 7379562422871689527354) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16108069098) (lf 1044928579018416170) (lf 16108069098) (lf 16108069098))) (node (node (lf 1269787) (lf 3490133) (lf 8560199058696801173524) (lf 1269787)) (node (lf 136902151184567) (lf 117659019165736) (lf 136902151184567) (lf 136902151184567)) (node (lf 1108007568553951382) (lf 1117024657037197388) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 112434676557187077582389300) (lf 990902975072010314) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1269911) (lf 3473785) (lf 9003001990056021557284) (lf 1269911)) (node (lf 106115624272032) (lf 14227767348) (lf 106115624272032) (lf 106115624272032)) (node (lf 121510733455517) (lf 127550328659976) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846250203) (lf 76971719622664) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 9740061023700435124228) (lf 3244301) (lf 1098993765584617480) (lf 9740061023700435124228)) (node (lf 128104447402149) (lf 16643981328) (lf 1098979471933505592) (lf 128104447402149)) (node (lf 59928820162573) (lf 7084369475098456277038) (lf 59928820162573) (lf 59928820162573)) (node (lf 108807751456828358694338600) (lf 945846088077295652) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 82814444134824463330082835) (lf 3359035) (lf 1044912086343942156) (lf 82814444134824463330082835)) (node (lf 64325524299827) (lf 123155772080156) (lf 9003056064037875679324) (lf 64325524299827)) (node (lf 102157552558725185994768402) (lf 8265105220901695832128) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040911023) (lf 891813887665029176) (lf 16040911023) (lf 16040911023))) (node (node (lf 1286173) (lf 3178845) (lf 6567788577942053109796) (lf 1286173)) (node (lf 103916399648939) (lf 7084369471799921393704) (lf 103916399648939) (lf 103916399648939)) (node (lf 12691900403601495457864) (lf 9298140914424935563348) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 8121147495) (lf 1044949469739343952) (lf 8121147495) (lf 8121147495))) (node (node (lf 6510092321) (lf 3506559) (lf 7305712387385840779306) (lf 6510092321)) (node (lf 47834057990151) (lf 116560715481146) (lf 47834057990151) (lf 47834057990151)) (node (lf 1843423) (lf 891789698409218060) (lf 1843423) (lf 1843423)) (node (lf 114852675792886373586534460) (lf 1062930883167813640) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 13624270987) (lf 3440925) (lf 9002677717688710758412) (lf 13624270987)) (node (lf 129204361715851) (lf 1080963973643681808) (lf 8560280145480326545468) (lf 129204361715851)) (node (lf 131405532717199) (lf 864791188308672564) (lf 131405532717199) (lf 131405532717199)) (node (lf 1117020816129196200) (lf 860285396503117862) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 10182981059645553156114) (lf 3293511) (lf 8707601874500905631764) (lf 10182981059645553156114)) (node (lf 93091568025198314593222676) (lf 9298059818845317169180) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1744981) (lf 8043744296414825070664) (lf 1744981) (lf 1744981)) (node (lf 1085498367919587536) (lf 103360469073980) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 103914386186381) (lf 3228003) (lf 8560090981101837107236) (lf 103914386186381)) (node (lf 33539064504349) (lf 1008898681950797864) (lf 33539064504349) (lf 33539064504349)) (node (lf 9224371956933029675210) (lf 105015306608690) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 66528440393817) (lf 1099000918718709842) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10773132748219717271556) (lf 12886237248) (lf 7453376416366379712562) (lf 10773132748219717271556)) (node (lf 1035941177416278150) (lf 116561655005256) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 876645) (lf 1062972117002059788) (lf 876645) (lf 876645)) (node (lf 1056891) (lf 936839987327189000) (lf 1056891) (lf 1056891))))) (node (node (node (node (lf 1335431) (lf 8658067577) (lf 1098976173398310920) (lf 1335431)) (node (lf 100617059360903) (lf 10469212176) (lf 8560235103986494619698) (lf 100617059360903)) (node (lf 15638077641) (lf 136353267253326) (lf 15638077641) (lf 15638077641)) (node (lf 7852564517) (lf 1004418175557320724) (lf 7852564517) (lf 7852564517))) (node (node (lf 1171471) (lf 3195179) (lf 8117369110137863028748) (lf 1171471)) (node (lf 4362461201) (lf 1008919572671741968) (lf 8560226109981379395658) (lf 4362461201)) (node (lf 44535388905489) (lf 1008923970718318644) (lf 44535388905489) (lf 44535388905489)) (node (lf 68726792478797) (lf 1062972118746890278) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1761431) (lf 3178833) (lf 9002839851673342902292) (lf 1761431)) (node (lf 31339772813353) (lf 8855446047466539712540) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832803989) (lf 1135023662652096588) (lf 14832803989) (lf 14832803989)) (node (lf 16309182643) (lf 1062958370959122502) (lf 16309182643) (lf 16309182643))) (node (node (lf 270359) (lf 3506545) (lf 9002920925262728740900) (lf 270359)) (node (lf 516143) (lf 117659421818926) (lf 516143) (lf 516143)) (node (lf 68725987057693) (lf 108858027065352) (lf 68725987057693) (lf 68725987057693)) (node (lf 136905574121656) (lf 1099005865245966440) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 1105927) (lf 3318163) (lf 990900775847247880) (lf 1105927)) (node (lf 57728185999399) (lf 426000) (lf 909828285704781880) (lf 57728185999399)) (node (lf 119860593516682) (lf 131956428636256) (lf 119860593516682) (lf 119860593516682)) (node (lf 9076870068535266164902) (lf 765702102982148132) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 5435957261) (lf 3391797) (lf 891789697939456012) (lf 5435957261)) (node (lf 102816619585683) (lf 92369446043676) (lf 8707854109065387671632) (lf 102816619585683)) (node (lf 132506252353743) (lf 9150548933142830039098) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584211023) (lf 860290894866645042) (lf 7584211023) (lf 7584211023))) (node (node (lf 3959644171) (lf 3539287) (lf 8560226080294565445652) (lf 3959644171)) (node (lf 12953526441) (lf 136350717116456) (lf 12953526441) (lf 12953526441)) (node (lf 48934106603593) (lf 8265105228598277226574) (lf 48934106603593) (lf 48934106603593)) (node (lf 112434676557187076642734132) (lf 1044957722653294666) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1237135) (lf 3219847) (lf 7674647266661679644710) (lf 1237135)) (node (lf 14295834757) (lf 16107044916) (lf 14295834757) (lf 14295834757)) (node (lf 139103322218653) (lf 129749620613128) (lf 139103322218653) (lf 139103322218653)) (node (lf 2072701) (lf 738671705165299720) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9740205152083120300038) (lf 3457297) (lf 134148203937800) (lf 9740205152083120300038)) (node (lf 1044936279962468516) (lf 864786790262095888) (lf 8560181066288524214332) (lf 1044936279962468516)) (node (lf 1695823) (lf 7822284274044454305838) (lf 1695823) (lf 1695823)) (node (lf 132506789404873) (lf 122606553071652) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14161191059) (lf 3522875) (lf 9003001976861882023948) (lf 14161191059)) (node (lf 33538930286629) (lf 819740897712701468) (lf 33538930286629) (lf 33538930286629)) (node (lf 120410953392339) (lf 8855446067257749012544) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584211053) (lf 122607895248952) (lf 7584211053) (lf 7584211053))) (node (node (lf 51129237020685) (lf 3293533) (lf 8117315080136474017828) (lf 51129237020685)) (node (lf 138001394393259) (lf 7822257249148155150376) (lf 138001394393259) (lf 138001394393259)) (node (lf 67626072694859) (lf 9298140915524447191126) (lf 67626072694859) (lf 67626072694859)) (node (lf 7986667575) (lf 1098992666073096272) (lf 7986667575) (lf 7986667575))) (node (node (lf 1581217) (lf 131948911812624) (lf 936842186887659562) (lf 1581217)) (node (lf 98530627489893313900199942) (lf 109964048269376) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1843297) (lf 936825694683004940) (lf 1843297) (lf 1843297)) (node (lf 139105067180253) (lf 801730896981164040) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 7453250302387237781643) (lf 3359007) (lf 7453223273088327909388) (lf 7453250302387237781643)) (node (lf 1053937981793255562) (lf 963875879145439248) (lf 9003074060844199149628) (lf 1053937981793255562)) (node (lf 8781650092566125297806) (lf 1135007169977434164) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315742795) (lf 860290894061338662) (lf 7315742795) (lf 7315742795))) (node (node (lf 10537312403) (lf 3457353) (lf 9002758786880050085908) (lf 10537312403)) (node (lf 93696104730989123407855638) (lf 1008892084881031196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327672045651) (lf 9150566955237920948296) (lf 64327672045651) (lf 64327672045651)) (node (lf 132506990739664) (lf 1098981670956818492) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 103914654638229) (lf 3178857) (lf 7674674287159932289060) (lf 103914654638229)) (node (lf 68723839311925) (lf 7896161319033439420456) (lf 68723839311925) (lf 68723839311925)) (node (lf 9224371956382669815962) (lf 81368088477704) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 66528305946681) (lf 127556167467096) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10773348927598900822020) (lf 15033172035) (lf 8117459203021131530290) (lf 10773348927598900822020)) (node (lf 48933703852103) (lf 131954818023496) (lf 48933703852103) (lf 48933703852103)) (node (lf 843843) (lf 1004392886789505044) (lf 843843) (lf 843843)) (node (lf 1007735) (lf 1098969576328445960) (lf 1007735) (lf 1007735)))))))
set_option maxRecDepth 524288 in
private def p37475 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1be2a34c11d068e04c2a33c1d9025951960ed83b4a8c7077c1da5461a7ee26aaa2fc04928ae089aa2ec6b10c25516e0a8932aa8b3014431e83faa8af02b40548022a8ab0e943b3811d0629514e2e7882f0bc951462dd85eea78312849e0544f823e50e2a26c8290a96166481981d112e205a443ec8ed10f9512e51482ab167951263d883668bd3173c2f454478a9615045c254458c6619daa21c6cb0d92184a188c3a5023a0c42a20c1d10b32173c41493eb0f0650fe4b489b3936a26ca819c5cf03a216642f24fa9a06650fc0b081631f5150fe7e9815d1f7150f63198672a0673f247d8815f206550ee40487eca86b1c7ca1a54398bb61db41f68538a86f0784097543581d213c2a19d39d284a184aa18c6970c2550be2eb942e86d30e8c1b4542f83c217ba452c8e1114950b601e83c8a85707640db8194a853037c27954279cc6396427c8e5e89db17642ed84eca84b18ec31b881c857707ac15d4c678546319aa11c7b106d150863128043283f195c02e941d930e213e4b1884ea837047418b541983de18cc112436b87460daaa0bc3a30f620daaa0ac147032d504e34b807d050150462df84cca81f207c39587d0852b0e9c14a540d8522502e36b86d30c25155e2948556a81307a4032826e8be713042f95407817e030c7d7540590121e72a01c11f0a6d50061d187110e2a0db29ffc1ad036e04b29fec1e900d609ba101c1ed04054fee0d681b702654fe6067803105e2140c41d933ea7ef258c4374203806a080a9fac7e70e9521c64708870a7e700f498c53f18c12182c3de52fb8c7a4bea9f7c0f102d14fb631993b6a7d7152c2f253e983c60ed29f3c38b07694f9641283aca7c7186c015935aa7c301949b453df8c361f1c35653dd8c3a1a040f4806526be09b49edc89d110d4f669db881ca7af17742ed83faa7ab1e4c40e53d38a1203e29e8c06b04d94f3e2d785b1185922ce4de88b2840307b401c820094bf0a741538a5e826b175c0f185f2826304c40d78134a79b03a427a42ff873a0bfa9e5c04b01620fea9e4c1e903d647629e3c03526314f16039843ea78705240a2843ea78312b424a8a8ea77f173c2f38167277b259c43ac9c510e94eee0ef93b9823e04ca9dbc7ad276b1eac309409d8b12302a04cc099002a0272113c1ef044d4ece0398440a5f707bc97d43b787420eda9d8c7470ce54ebe3ca8672a75b04ec2b3447f8bba02c423f53ab80e6110a9d4c7b309ca15ea9d3c68b0d6d4e96474896d92de25b29d1c11d03be0cd409953a18f5205041a9539f87461ee49cec6c910394e6e2eb85bd0bdd4e662ec83a30f7620729cbc03b07894e560f183b6a7271c7c07482c683371c3c30987630e9906660cc81ad03354d9630393650d594e4630c81fca71f18ac02283e2a71b08cc9c5c1fb2713016c9c3c889109726fc42553858d9e1bea9c1c03301294e0637286a6a6ff006c04a537d82ae156c9bdc7bf0b914de6019818901394dde0199375831602729b9c7b110394dc60c7809aa6df263c445536d849607ea9b5c7c508b21ab29b4c02708ae02f404653678fd61aea9b2c98b137a25ca9b1c7c50a161cf29b0c4f701f14d7e0f2802f03fd4d7633f86a8a6b707949acc2ed03fd4d5e0ef812e8127024c0b8817d0391263e4d6898ea6ab0bb49a9c7c70e794d4612381faa69f1dc40938314a69b15a4279534b8db6131a9a4c46907ed240e48189bd110d4d1e00a83c4a68b1bbc40e53438e3a1eec16453418a06033c07d533f8c3e0bc40ff533d8ee2049c29b533b877a1c1c06784daa67303ec99bc88d10db265c436483b911a20ec43680f8a66b1e3c40e5333806e0f12998c6cd0df54cbe0d881af052a204418b532d8d9e0a52995c7af0af54ca60388092a64f1a5430953258bae17ca357c63304b20c2402682288d571abc2fb86aaa64704ac990c129039120fe34b807d088120de30b884b109e20dc41f89a7130e1cec2fe8656a63f1ee41b3531b8bf61952003c007000a4c6a06cc0db01b2072223fc6d908fd0a4e1d38292a63b177436c8482a5ef07cc97b531b8e120aea44dc5dd08fd210e421889a9133226447bc96311ed23be4de8902906720cc477531983da080298bc8ef137a25fa488c99d122122764de889ca62b23c44825313800e000c340826ca623047c0e44931907624c24c0c837130123c641b88f0912b26fc44a530f883e0f12986c52307910a3e1d3828ea61710641e2490b907e242a984c895137e227a449c9bd112522de45b88a1935a2282983c1ed04054c163138656a60725ac42fc99d10bd4c06090812500454bfe08d811900450ed61d083b4a5fb1ebc0a4857aa5f7014411452f9870a076c1da4cab81ba0b1a5adccab06560c741948b5a99574be4655831f16cd4be6190832d16ad4bde06e8715058d4bd60d781b7032d4bce0ec92f1823a04ca977c1b10372065a0fdc1e503f54bb60f7860b058208aa166c2cd25da4bc48c882cf23e90b3697782e3059a0b7c8bd52f185a20b9c8b452eda5da4bbe97782d705da459a977d18705a647aa976d17d23c60b6c91a52eb99d612b45434d019a02128c54644878936127c2438a9ea5d3012402681c8a5cf0a841558a6aa5cb0ce408e8130a5c700dc1e452e18066043296fd2dd25be009c015906ca5bf4b747df802f1f514b76014802d00623eaa96dc1d70759) (ReplayFast.packedGroup 6 0x4c92a79c21f057e008aa78c7190ee5050e0a18145004553be08f8538922b253c48a54ed828e505aa75c8090fe51ab604786ad29d321744ca54e78ed22072a72c4250d8e1192a71c7b506d2538638c881ca9bf00e498354dd93022222a6dc7091105536647494d792da17a2a6ac7b906d5534e4048536a9a31c3c3a654cf8b3e208c2f354cd90160daaa65c68d04f94c462ed9310a993268c47254c791fe25aaa62c10501fe008aa61c93b0a59525604f81a5292953060838130a97f137ca0154bd806e0f0aa5dc28f052a1b4c14054b98b6217baa5bc7a9084a159aa5ac0a708cd52ce33686fca957077ca5554b18a8652be1e6875f022e14b2a56c11d0629527635188210b4e04ec3d284250fa652742b354ab867e0edaa54c94d10e5272e0a9857c90fb21f44e554a7836206fc0965451a8a2179aa52c633044d528e0ee9324a94305242be549f8c7a0fe2a4ec8e11391526e9b786aca93307640838192a92f054c3dd857ca92b0d5413482928b7f16fca415493823e5246076812ca91f04741a3548da74a179aa45c11d025d5226039809aa90f05ac9de85e6a90b1afc1e68466a90707742f75481879a105a2b2c4d10ac925564318954a8ff1b3c14948798db20a4a42fc85f10f151d63d28564a8bf041c09654518fa651064d18966a867268c3e9539587424e52a10c8a510fd506e41e8864a81b077c1db497b835625ea9fcc3e70a714fb63d289aca7d71b3437e53e58d9e0a429e9c8df12e14f4646b8352a77f03a438f82c8a75b08a4096939d80260074086539193461f5a9c6c3a728e94dae0f79432812700cc0495363874a506a9aac3a728194d462049420a67f07449df532f80564e3296dc1ef28bd297e2a5944093b300a49e949d790524faa4eac61b26c5274e30f935493a3186c9b549cf8bae51424e6c7ad273927161548a5e938707bc9f649bf87324f924dec1e527f126d634293d0935b17449d649a983664cba4cec031267d25be30f935a92c707949c849538c324d420fbc1e503ed09be0f4826e84e307a4138426d83d209b2219c3bb0865179e2e785e687bb0ee41ee43e387720f8a180c39d0601084e0f382128423079c108442f877610ba17ec39d05f90d461cd835083fb07940fe41f983ca07e20ffc1e503fd0af60f582bc91db0e6496d43ad87320eb226cc3bd09b10f7e1dc83de87c30ee41f043e587720f9226ac3bd09a913761de84dc89af0ef426b45678ba2159a232c5d508c9158e2e8856291d723b447548df91da237a467c8ed119d218e4768862835725bc0d5493792de24da43dc96f10f5246e4b7891a91c325bc4a9486192de2182008c8e1002122c647088b091232384448485d91c22172428c8e110a122ee47088ba907b258c41e495f92c6257a4a4c9631291249e4b1892690b7258c42d493392c624ca420c99d1081266e4ce899a9233267448c48ff933a23fa4bac9b512e923064da88c0927726d449d40d7938a035a4d1c9c51385253e4e2894e91b3271446c48bf938a22fa4bbc9cf12ed21164e78844929b273c4a64939939e24e2489c9cf1225235e4e788d6918b273c4624997932e26a24aec99712b9251e4cb894692b726b44ad4923935a248a483c9ad120d22ae4d688aa90af26b442b4943937e250a490c9bf1241234e4df88d2915326fc4544883937a220a418c9bd106124ae4de892a900f275440349a193b2201a4bec9d1100d25ee4eb880692f3274c4034977939a201a386c9a30e1925d64d0870c8c0f25e4303497392ee181a442c9750c0d220e4b9860690ff25f4303486592f6181a0d5c8850355211e44181aa908b21fc0d540d790ca035a023c845008d2106423804680232104008483d907a004241cc839002120d641a8010906320c4008535983ca186c9ac547d8076147c1e4434f87360d3a1a9c39b06a50d561cd83548acb17442b2452b8ba614aa296c5d30a59118e2ea846288cf1754233442d877610b2218c3bb086110ae1dd842a89b70ef426d45e58b9e17922f1c5cf0bc5516e2ec945aa8a7075ca29544987465122995c5d9265517ce2eb85f2a807176ca01543183e250c2a11c3a328454ff634293fca79b1c7c9e6535f8c3a4d7a9cdc1dd27354d0e0f99342a7430e6c9d0538f87724e3a9d4c5d927514cb61d3932ca63f0e8c98f52fd8b724bf2148c3a705210a5e1d3829689071774241427b83e209ea13fc1f104fd09f60f8827c8aef17642bb4cab83e632aa23ec5dd08f911ee2ee847a890317742404313874a0c4a18bc3a5062d0c661d2831886db0e8c1b6436787460d9a1b2c3a306c908a60f78228844b07bc112422b83de08aa140c1f105010b0e0f982c2858f07cc163422383de088a29dc5db0a7514e62ed85388a6f176c29b4315874a0c5297cc3a325f10b2e0f982ca858b07cc16242c983e60b22141c1f1050514ce2ed85328a6b176c29a43b387420eca1d8c3a1076117be2eb85ee8aff17642bf457b8bb215ea2bcc5d90af115f62ec857c8bdb175c2f645f18bae17c2a2ac33d28a9504e0f89412a7cf076c9f3533d8bb64cf29c9c1f327254d3e1d2934ea8f700dc98746af83de1aba986c03b261951e636786fca8ef037c0864881910206aaa3ac0df01b2500c9e5486f92c621bc07c54738ce651c6305874aa8df047c096546d919a24f64b7893c919326d4464546b8d9e)) (q (ReplayFast.packedGroup 6 0x4d441f185291ee5392640a87971c923c326c9cdc11b26576c6c34e499e3239247618f232bb71dec16d8bc0abb3258caebd38700b957569c381faa6a3185c3bd9350a697117c9a555d38e1256d2ae8c933111d573e41e888e95132a242438cef091a2a2aae6c80f0376145c28e857aab970e941d38ee78c7a01441154edd9dba3b9c7c4877d1efd3b9e3c0877f1f3d3b7676e8ee30ef63b9aae4c6690f2d571e304801b04554eae34593aaab8b107c9cb55c3910e223c44588ef10b6263c217808d09321aa2ae0c0672b7f223c42d808eab7b11a441f55bb8c4a0f72adcc067011d56de41d81feab6b1dec284873aab670e8c1d3868d0792005414155b18e261d22ad7c51d25c556b61d183a501d21c7c16548b7931e1a9a001c003000a09bc45b82bcab531efc3594cb787460e9c65b4ea187460e9ca654e9781f2518439d4e7f8c2a39ee37286a88e6f1cdc7454c5399160a7c6294e398e2a0b1239bc73729be38e273bc345026538061a2879c9b1b062ca444b5790ae222a39bcb571cee1cdc16c8e0105b64c347504c518012015a39bd5a90e6e39ec5ab8e7703820e8c0d983a1025a00ec6c6888d132e3144291851f020e3a8474b861f0e121cf43df87c9072239fa628c3a70742321c62883c7054219b464d4d8d8e6e3634015822d03ed56a627b81c103660f2401d812cab4b1c4c3a6546d83164b8274dd46d2aed3a4e3898e8f8fca1d3a571c19102ba2b8c570837515cd3a0e3bd8bc09cf71cdc0fa8260996f01c413d4c5b88121894625c04307c52d360188b4c96c718c41fc4b5f8e16035426c4b578e6e08b41d183a5058a0b0c9c995310e2a031c7478e011d42140c17880310c3e2d3641d81fc8e6f1cdc73b95a516992d460ff8b4f8e762d164cb888c8e6f4fcc71c8b4f0e6e0e941d383a1169a0b3c5b18e7b068e363401595a916ae2d14ad681fa969b0e9439b83a118ee2d341d38b5096bb2d7c1a34b4f969e3a8430f8cb6969f2d3c9868e0096a30a646254b4f81da3a2a5a1c7e7071d1cde62d8e391b1a09141d283a303660e84ad581c1025a54c473b8e831b1a2d0c74d87951d421c2462d8e390c3e00ac749877516ba2d3c5a881fd111a265c39d87370a0a1efc1ba8e971cfe06341c84b4398b638e40158e9307422d741d384110496258c5a88b432b5b223c427829f00c156ae0e081b30265569e38994289d1707040d9812c9d072d741d283a117820d1c73d8325064e2d425afc8150f2d2d76ad38b5f16ba2d8c65bcc5b1c712d8ead28e77074a0e8416782db1cf63a841a387951d2636342088e9a96bf569473b83a3074a0e8462d8e39059e0b6416d82d31cf638047508e7f068e1dd43ca8d8d1d3656a4015861926a23a0c5b18b5f020e1d1c1c84b639d260e8c0d98b630fd217bc74b8b610bc210647454b6387460e845b18391031a520c74b859716c1316e0e081b3040204b25aed5a707460e9c1d08cb718b60a645ae55a587460e94ad255a984960b6c74d87951d41569e1d183a5057239dcad2c2c5058654c438a80171c024c6475082f11c71568e25f9324ab430dfc4df559f87361e9c4bb559d83e207bc148559b8cd61be2a70c71d29c156663ad82b906420bf2acbc7a70fa5565601881f682d702240e6816aab274c940d8889aab23219c07c558f836e15faac6c9310c0d562e40886f8aa6f075405095370bd1562601582490c3e0b9c02e9587a70e07f2ac2c1530f7615eaac1c7470f3554ae411952aab0304e43d38352aaff078c2f8557d9046161c2f3557b898e4c92abcc1d5095217a2abbc75f022e0c021a0c341076d55d6448887eaae751043eb5571aae209441229182aae340a41238fe0aadf25a44b589b313361e2c40286ecaadb233c4b8556ba60214e2ab4c75b06010d5609c837b0f4e0d52839c16102c641caab3c5870b3e2b52ab2c1270a75039e3ac878681c7039c07181c8aac71a8c6244b1d8b3616742c28b1caac3137c299555f832e50540a28280aabb004c9bf555b83ba16f42f854fb8746051c0e44d6f815e1b34a7d4d49828e0daa69bc7b515731ee43094aa3954634dc6b74aa3954612b424c8d4895472ae424a8aa2aab31b640588480aa43045ca9055578836099aaaad5310599554e03894ed8d1a09fa6a5c38929d90d5646b835495131224251849b151134de69b84891a9555460a39422aa9f0c7453c554d8a461d32aa5d4232a931c543a653ef827616349f75547815a087c14a554582020424011554389be14daa9cd539029a0b0aaa0c041042554fe26395238db2548aa9cd3932a720b12a9ec695050154eea9d8b210b4e34caa9dc59f0b362c02a9cc71d0af554de2329535923225aaa99c2b9274154c606e82c2aa5f049c29c552d85522cfaa95c5e52a5351043e85527919e2682a28c82328a15496a2b8294aa4702c414a55218ebe0bfaa8fc47f282621e2a8ec1330262042497f54c3a986245aa8dc57d2a3306e444d551786660edaa8ac87d02d54ca60199328aa27047c9fc55118736235c4228353021e0adc18a550f85ce4692a86c1b90af9542e4c08884aa0f0854148828f1022541aa84c215052a541e0df8316aa0b137c99e4879816221e2a81c1dd0be5538e1d194e2aa03148c1e354ffa5fe04caa7ec60f0e99272e13f827b0d2e272aa7dc3eb090153e643d88e8a9ef07640c854f58362) (q (ReplayFast.packedGroup 6 0x5a167f684cf0d121a2c7f396838aee59fe2ae844f1a2d59de7f684cf2cee1ae4344868b1fce15dc2ae8d16acef11542278fe91fce1a2c22084bd0d65591e34686b8aacb1a3435b4d1b9a3613f482f4d1b9a3641a401e8ff313aa033c1e083fd004a006400b80150026591c20c904520be14a4b3f90450c4a18640f280cf077a133c33d860f0d1a402cb3d8887113a59dc44194091a2a1c2c1a495650596407ab3fd0450c4a1864123967f2d03221c0fd567fa0be411429484cf125659dc26c8d150e0214ccb3ec76d0c2559ee30c81ff03f60b64172822d046a407c8168fff0606592c3058228acef20cc49583dd09ae117c21293db2091591e30c80cf20a659dc829868b2092112cb235677acba40dcb2384552c264192b2ec2eb02ba4ce40ff5647a0a602fc54853db8d16110268dc9d5019e0f041fe80150026133c20f841b20be414c82284fd0a52346c22590490d161104221845f2ab2156cb2386210c563ffc113905d8cda4e9a4eac3c1007a009426789d5083e106c82e906b20be414c82284fd20cd417606787070a064f6c0f2965d20ba410c29484d9126a22444ce565d85e2140c0679640a7b7133c7f88feb1fd23f94833c4570a52346eb1f8d1493ab033c1e083fd007a00949ed87070a0627547f78ff10c2e419c496892b1302269468d84571fd210647f28feb0c4a1dec9bec73526f71a8c3284d1b807a3fc47f783c1099e346c3718fe90832418c7f58d150ef614cc3b28d1c9a3700f47f7861707fa346c37f84191fca3fac312877b0ca1419e01e8ff11fde1c1c1e080150026136426d852720c6156c7f484570dc6346c37b86cd20ce10fc7f350678d9a1b2c1fd8d0708c23f92831c03d08323f942948fea93ab140c38380cf05e2187c831906726be221c447888d12564fdc4cb84db2682275439e855b02ae4dec83050638c3e0bc42818707019e5974b3b90632cf2221c447888d12564fdc4cb84db26824df439e567983ca2672b3bc2f103ca057c9a0886d111a2672b39c6970885597630f82f10a0659729edc3c120d641a49ed905308ae59cc82f5675a9ba07eab39d06920d6414c37184fd0dfe346a9edc03d1fe6079430a80cf07fa009400b80150832411482f86250a5213f4b3983dd08be59d49ed9640aceb0ef4380860f09b2110449890490cfe181ab39c615019e23e447a889112624d7c26c870127b559c622b86e30d51024622b80bd012159be33f84512c8a4d2c354566d80ce1144046566b89f63f42b34c5c30b96599e0a4857eaccb0d5c164564580ce19fcb22566380ce1144047566185920d241ab96571f85508634094212cad597e1a483572cae3f72b2ec707019e4d7c443888f111a24ac9fb899709b64d0439e95b513aa156c0ab87bf0b924162b2dc6250812010c1f0565985de4d4c0ae89ab27ee4d02b2bc681281159561818228aa83189caa05653908621fab28c6250812195ab27c40f0dc6195241ac895106959361fc9044a7b70b64175901f206e592c1648fff06920d5c11a93db2015592e17282c7060640b2b23d64707b95926030808901e9591e6c984d6ac8b1144217564386060b1ab12d62512694f6e34081fb27b65022b20c83b26bd58fe08f8534ac7b24cc47b845f09060f7c1ee8443001617f42ad84dcaacb1dc4ab2563b845e07eab1cc737050e3abab1bc61f0e1207f415d88b3110d58d642288e28507035438584da84171cdc0f383a3074e0834105887f106219ec0318282ac670e8c1d09631975a2ebc1b98ac2ac5f1a2c35c561bac361cdab16c8eb137558ae4cb8990ac530af445d887eac4f055c1c6562590e203e2b11c60f0e9158861438c54ac3f224c108561d802e008404b561b845e07f2b0cc6810d51585e00d8096ac2b005c0108094ac271fac35c53538a061c1c9a9561187460e94a98560f850e0abab06c04100b9577e1d183a70d1a577a4e8c68113a1582e2ae8430a6df4dbc35456098812578aa0ec05b283a1952b03c7810cad58163758654ac07189432a560190a623bc21755ff85461aa204dc189013557f637a8670abf723dc43253fd8d0a50849fe55f9810e20c2afbca3f171e0a7c5d755f58c121ae2ae3c3a3074a0e9c13e95c704f557ce1d383a12be32c9414f8b2cabdf182435955ed8c1e1aca62fc2ab0546317aaf5c68b276557a63f28748abcf183c3a555e58e26037c28d84f096bb0e941d08b5c8d3f1a7c44155e380860172af0c2c50586182c00e822aabbf01c414155dd80ca0232aedc03f00b9576602195d6aba71a5c03e8282ab971b9432a550b90a20172a6bc02b05b6258a7cfd50b0cad3dce4a994dd0ca93c8eaeb81fa9cab14640964cbf85b2258a39bce55197e1cda72ac737038206cc1d283a71caa506278cc01307893c3600983c89d9f09541004ec38c121102466d4d7119939be2ae8afc9cab09640994cbf838206cc096803b272e32fc1e44e4987460e9471c4e438c2e0b74ae94db987c617f426c4dad89b2364e49888f4997f2054ae581c10a720e8c0d983a5074204cc096930d0a321e5ca988347045a09547248cbf1b72364c6d64cbf902a1e5c1fe8043197e3dfc7c48ec91cb60b6c01595d8997f0e8c1d28ec3005639947378e551c861dec2948bc1197e0ae46584ec38086017442588891d863e7c7328ecf0c3e0b6c0fe4ec38086017442488330c4a) (ReplayFast.packedGroup 6 0x1c649a29433067619c21e8c86726c102ce01d8fd9019e00f47f98187077e13dc0128017002602cc1e8905f20d220ecac84fffa7aa19da41dc06703ca033c1de892b1062555c41d85f92c7920ee06795b681f7019c067815f089e157407d886711de24ac218860309b50f46067883b2cf502ce1e8906b00ce00f47f981e500763f640678dc11b8a061c1df8025002e004c1de82d905d60b9480f9037205a02cc227844b20ca414c3f589d520161a14adf90690c3259ec443889d28120d2416482c30e020c0c8338ffeab7f1bd435986090d121a1c9ea95fc8167005401e8ff300763f6416c901f05d640dc172902d07a241ac03381e5019e061c1df84f7004a005c00980b32cf6508483485f70bf2570c42995bf20bd570e0098017004a061c1df803b1fb200f47f983d120d6005416c901f05d640dc0f282e5205a02cca1085f90bee59ec8348067019e13dc1de808d20be570c4868909002224c4aab963d89b2149c294964cab87019c217845f2b8602fc82955c38dea131aadfc3bd11de24ac418842f09b2555c22f852907ee4112059c0671b823714443888f113a23bc42d808f02ae057c83287eb13aa402c3429409136a10bc2188349050a117c2ad82c3072205540598305075e0722a10c2e5205a0bac81b82d9203e37046e2967b03f641a411694330dde5384b258993845e3ffa1e8c03b1fb200f47f98187077e13dc01280170026187482f899307a24d7a4c9c451110e222ca1088ef131e59bc82943d180ce114430e80cf2cba0b9481682d9203e40dc33f81e51b8237141de967b03f641a411694330db61aa44c5899311de20c44a4964508be555c33b83f70eea41141e88556aaaf18cc3188fff008a4112a19c6750cf2182c31682c906b64f52a10c0670cfe570a99cc2c906920d5c99c535b8c620fda99cd657201532ee65d80faa0cf1a1444e88311106083c4da4fd3a6724d7a65dc4db18db24ac4334c2587ea3f92584c61b05ba3f7c164834906ae3f740f494209523117c23088b987ee3f9215ec34906ae3f7c16e82bc8abf0fe47e5446b926622e20c3c03b030e11ac7ec446d90221bda235c3c1007a00ec7df861f08d63f5c2af846d1fa917266c984d48abf00ec2358fd70782133c20f841b1fa23f3c7e584fb20cd11b601e803b1f7e0ff401286e5048e07ec4458889131e260432a85fb0c4a59c47e584191f9d11ae01d966b0e0e00f401d8fbf0c3e0f040128017002a004c2678b091f8601942e4855f1522156c612844108d621e49ad8c6d2c2609acac28cba88d7005401d8fc3184a11041e0803d1f7e0ff401296131fa611547e78419083e11b42358fcb1faa3f444a985292c7a223a9adc03b1f8600f47df8025002621e49ad888703f6254c116822f1faa52947e0535b807600f47df81e500260ef444e892b110609b414184d50c420a1c7e28fc1044e08ac18195571a373f2c2948fd0984b005401d83c11522156c01e8fbf03ca00941de8fcd0d0a30942258fcf0832107c7e58fd50c4a55d44a94c258d0a0194218890d114a2174448826d011a0a6c0fd4a9188863f3468d87eb0d66170c2608fcf017e112c548455f80ca19ec304860f0d121a2c3438fcd1f523f4c3f58c252b7e157c64e4c259f9a1c1c30f81e5099e156c2bf8153184a221c9ad81fe984b0ef4477892b110610cc26a845f07aa149c1fd8fca8abf0dbc34d87070c3e07946bf8d83077a30942af95bf03fe221c446889d1106265c136873b0d8a207c3ab943312f956fe6c28d8105b60b9c7e28fc7058e0c1c40e535b85920b6c7e24fa9899e1604b4145c9807a00ec7df8fc30c3e00947e482ed12de221c446889d132e1cf43df86b90cf61a2ca048fcd06f61722584c03d00763efc30f83c1004a0054267868d16123f3422084430ab63ea449a889120c64d6c7e450638d1a2754ac282809f531a3438384db050600347e28fa91f920d5c1404fa988be1a3430f83fd05da07fc447888d10b6249c4cb873d0f7e1f243598fd30db612f4b448fce96131a34383803d00763efc30f83c1006e0094584815720c63f247d482ed03fe22344cb873d0f7e0e0435985cb09824fa47e780bf14f9418e21184cf2c8e1f844ea85771a3759fc7e94b098d1a0f0401d80150b923f24b2389d505023f4c1c4844f15f11726033803d00763efc30f802505da17240ff844b111a3f3c4cb841f0e763f543bd8fd093ab1facb2345c98c3e0bb4adf81fe830f0f0401e8025002a033c4ea8d1b0e0e140c4de96772d163f9c0c38fe305de5a14433892b09b2418c7f4844b1921061eb47803d137a005401283c12cee5a2c7f387eb2c8e3f743428b090b92170c0c385f30d752c2601e8fe700ce140c38380cf004a005c267855b09b624d44978871120e4d0421882dd08963f7c7f493430832418c2bf81b702922c22b47c03d137a005401283c12cee5a2c7f380670a061c1c06783fd02ae05747f187eb2c8e17242e58fdd0ab6177c34284db125a24bc4a189070862112c7f4841f20c63fbc7f5968d8ef61542b45c5030e0e033c34584430ab6136c49a88712d0a584c7f15689817e022c25b81570bbe172ab42c2ef02ba4d02b3bc03d137a362c28183c1002a133c7f6815f2cee5a14b44844326564bf40db8af908aa3fa420c9063161314d458456899fda133c7f3855d089e345cb43c7af0aed)))) (q (q (ReplayFast.packedGroup 6 0x13dc0128017002608240fd8887111a222444e892b132e260426c85271fa214a47e583f90c16188431880871faa3f5c3bd86530e6a083e36d95a8841308b410796550411083e30582c7060608261178fc0822b02cc01d8025002603540678fc5022a221c30f81ff05ce3f1c0fd822d12a608bc7ea8fc102b318ccb2a4115802a00ec02380cf01aa3f1400680b30c3e07943838187077e005c00983bd099e2274477892b022a0bb47e481591fae598430587190412110c7e6867f08a25914218888308be134c1fb8fcb0a660f3c67342098e0e0efc27b803b0026156c26a852707f2346a0acc0cf007602cc0c38047022a0bb47e484cf0d721fac2924115802a005c01d83bf0e0e033c06a8fc5113a187c01281ff111a265c27b861f0e761dd439e87bf0d723f5c7e8877b1faa021c3058bb3176219c422884570a9e3f347e78bbd097e1102069c77f1fa1021e4e996611f91011e0598707030e0efc27b803d0076009400b8013077a19ec304860f01a6011c007800d01aa033c7e28fbf1b0236147e6861f010e221c446889d11de220c4cb8fd1022a1cf439d87bf0eea1dec3bf8fd51f8e19dc12c8fc10c563f2c1fb845f2c8a10bc7eb844b2b7e3f3a08ac2ed05923f241a4835728123f0a043c61f0c1e07fc17382c71f8e0c0cb1d8fc0808f061c05980d30c1e19ec38383bf09ee00f401d8025002e004c1de80471f7e3f340f2861f00ce021c44381ff1b820bb417382c9058e3f247e3834906ae0c0c7e18fc1281207ec9fe88a3041220f2043c6090cf60ef449588831062136429383db0abd011e0c380b30c121c1c27b8025008e0b7404396250145021e4de80b2808f26f401e8047010e034c304867b0e0e0efc27b803b004a005c00983bd1fe23f9c7ef868d00ce3f740518935125a24bc4998871114a00444a189072d0a3f8c0528fed1fd6264c08a886502b23f8417480f882b3183c33d82c9058e0d241818271041e3f6a08acfeb0fd613dc30b8fef022a156c07c80f50e5a055c2aa85df0b8d04566c38d8b0c1219ec2198a911fd256fc09840a580ce113cb0540a3877e13dc01e801309b2264c7f5408783ca07a47f8868d1fb9011e069860f0c120efc01e8025002e004c267861b2cb2011c04381e51fce3f747ef8fe308a20d5c1658feb267a264c50740878c3619ec38383bd0146021c44140a3808e009430d96590c1e00f400b8887133a3f747ef96651fc5021e02380250c36596406986090e0e0efc27b803d00260ef449584db09b2149c1fc80a3010e20c41ed8fe505e25902043c0671fce404c817900520720bc47e9835707a6021c65c40a38ba223bc1cd93a10f52050446e88e1014620c40338fe70ace0bc40af8fd2814704541ed8fe520720bc47e9964502b202940d54047804a186cb2c867b0e0e13dc1de81e90146011c44140a380ca07a4012861b0c1e19ec38383bf09ee00f400b8013110e26740518fde808f01940f4889d2812011c13640d38c1e19ec38383bf09ee00f401d8025002e004c34586971ffe034c7df8ff11fba033c30d81e900ca028e4b9883a808f0ef4495883109b6136408a80a3041e0f6c9d088d9008d034e7ff82b70026005c012803b007a13dc1df83d10d2e1a2c33d8707077a079430f875d03fe033c0698887111a360c6bf8fd71f862274441899713a64f74a04873d0e761b143d3881f0eae25f4801c8d906a53ffe01d8fff0eba03540678fc48ebb13dc30f8013002e009401d803d077e0f44383868b0d2e07fc44689970e761cf440f81e50cf60ef444388831256182426d84d90ba2149c3d283f920121d748018529200d1d763ae81e500ca4f74418839f0d8a0454051820f07b621044035009a012410c03283db10613ffe0098017004a00ec01e84f7077e0f4434b868b0c1219ec38383bd1f7e3fc47ee8fdf019e186c0f4806512e609b41428feb1326136449a89311176004430382bb041e0be41158fda9327149c294899292e7182433d83bd11462284499883d12e6136429383db13250f461e88dc19b820b6c16e8fbe9b833f141788fde87a31a5c345860f0c121c1c1de82c9058e0d241d183d11f7e3fc47ee80cf05d207a403296571fc2228c1818933107a3f6c26c80450a4e264e1fc8fe487a31a5c349868f0d16182433d81e505e2187c1738d851fae3f0c7e39657060622744508fc1110e25cc0fd8627045a3ffc7ea40b3830e0efc27b803d0076009400b801500263f647f98dc51b82033c059904907a241ac30e965d206e402c443935f03f659ec16c82e5045a41a480f902d2866264c304868f0d263ffa4c9c22d1b82371422084430d9a4d0c9ea94451325402e012803b1fb2033c01e8ff3030e13dc1e8906b0c3a597481b80b32092005c00a889d1256418c16c901f2016110c2ad84db0e024ce2805c60f0d2e0b2480583492cad418e012803b1fb2033c01e8ff3030e13dc1e8964120d50f460599049007a3fcc01d8fd9019e061c27b8025002e0054267868b0886156c1e8889d1256136c14186030bf21c0480f965d206e418c805883ba8120d2416443d1830e005405990490d16110c2ad803d1fe6079401d8fd9019e37046e283bf09ee009400c801700260ef4267888707a20b6417582e5203e40dc816934320c659eca10900b20d217dc2fc806509b624d445280112812555c1a486130586) (q (ReplayFast.packedGroup 6 0x104a0f4e6f8bb6177474a94591e2135362ae8d530a8a3532734c5db0bba3a94a2c8f26885f176c2ec842e9a87029479c8e69011e3e6430b881313263da43cb8f7d0ef6350c2088db49a87383c2ed85dd1a8614a478a94591d3236d40208241283d350e2ed85d90bba35746a184251a4d39a60138db49c5b00ec1e44e0f8bb6177431386251be73a64a2c8f14814b029498683d3010206d40de85d91c52385c0c98e1f0aba37cc58584f91c4937ce70b8e2907a6387c2ae844f101a3ea42eb85d90b3234aa052c5231c52385c0528e310a2e38a404081b5037a064c70f855d0bae176456a8c3902c6559c70787e71879029605285171c3d029633f844f011e0294477898b1b7b19fc73f4d878e2a360606e82c89aff0c0c97b4d578bb217749e24d1b936625e265cc8331256136426b85fd084a0f72612c0450c560f823abc7070eae4d0241cc93110712c3e05e8a8e961350fc3c54aa99276211a047c859011d1b1640685d70bb2170c2e286ad831e1fba047c6c513ae3db44b98fa3011e1a6c3568f3f101a17647c887ed09fe15743e28d568d8b275c7b689731f46023c34d86ad1e7e1b1440685d7102617647c187970eba147c7c887ed0aba1f146b685451ad52a4633f844d0aba10aa4ebc1c3036a264c096499d8a2e0f4a4b9c1c3036a4c34096486daa1621fa047c1c3036a25cc4eb886d038606d4096808f1be64ccc7c186ad1e7e1b144c98f6d0aba14a44ce8f1d088e10647ac4a0f802e0f224b9c08f25c637ca047cf9d011e070c0da897313af148c096497392e61ab479f8f91089e02042ed81b5037a17641e4930d002e38b40c984ef02be39bc7b649738eba1f942eb85d90a42170a047c08f10db3e4442cd47d0eb9023e7d186ad1e7e019c2278a0f13ae38b40af850b011e216442d886d111e03d40078972941f00b471689d78d5a3cfc22786c513263db42ae899d8bae204c2ec8f830f2e34ac2ec85451a59264e28c83d892e7267473488d9807a4c1a356c6ad1eda20f62ed85d90bba10fc21e80210c1e13d2356c5d90bba1ab49e28df28f971efc3a546ad921638b4a6f84451d7201944858e2d057a3e7434085d70bb239a430e802f107a25cc3e589930b8a1efc7ce815711b21ab24c9c7cb12e6175c2ec85c28f973bf47ce8081101a06d40de8f910fe6065c3e549739dfa3e74406810712e614847c887f30f971f2c0b18adc92e73bf47ce880d1f461fbc17687c7178520f64858e2d057a3e742eb85d9107a11647c8818d0a3e171241ec02f057a3e7430e84451d720194340883d10a6217442d889d132a223c13686a9053a07ea222c5d90bba01f434b8444907b00bc36285d70bba57746de80bd1eb2131420c883c92671c54164490b81da1d7246ec03d261523662eb85d90b8617147ce880d11763cfc2288df3031e56bc3f748bb8bb2177421f88b9802a0f22451c7fb0bcd20f641e8f1c90cb176c2ec93cc907b14a47c1483b86ae0e323abd4610e791b160e185d70bb606d42ec85dd0d8a1d5c69f8d5b1a46109479f93c5087e37cc00a80890792517c58847578bb617643ab8d210eba20ec68a810715f6162428f8f9090773e0c2ed88130a96349c98687968ebb070c0da812c8eaf070c0da812d28fa3e442c287568d8b175c0e185db036a17645558a930d8a2aa23abc5db0bb2175c6ad85950b3a35340838b0e8d8b16147c8947d0259181e15482ab166e0cfc5f345c783ae20bc3d2858706fe5684a6487d08ae3009c05d856fabaa01822afcf1907e913b61438210885f037c27a43d98bb617641e843d38e2613b21e8c0df09dd0f3e17881fc85973764a2c8dce857b17642ee82718d1610f212fc8230fad07b60ef8343076d061e0f781ed04bd0456028949e81f7173c2cb872913ae02cea1f878681470ce418b408784a2572a023c087007a00ec7df80b3030e011c07d82e91fc20bbc7f18dc1019e361c6c5870709ee005c00a84cf0a4a028c7f384410886156c2b885b70ade16d426d8935114a0454b2f86b91fe104561618391060e0c141d781c908ee2072051c03d00763efc07d82e91fc20bbc7f18dc1019e1c1c1df8025002e004c1de8067014624d449789311176241cb098ff10c3619fcb22811503ce07a47ed8fdd06060af4161411588be004408a8606814700f401d8fbf01f60bbc7f180cf0e0e005c1de80a30c16188458496131fe103ee01e803b1f7e033c38383bf09ee005400980fb1fe209c4499890b09b613642ad852708863f9c7f596450a52117c6124271807a00ec7df80cf0e0e13dc01289ab1fd608247f7962509b2028c29486311fc9045631083d9117103ee01e803b1f7e033c38384f7004a005407d8fe70886156cb1284da81f704544d5803d00763efc067870709ee009407d8fed1fd6584c7f1968510ce24ac26c80a30a523f943188fef0413185cada4115807a00ec7df80cf0e0e0efc27b802500264fdc49996852682136c26c8fe302ae057c2ad85271fda1fac7f586b30b8e028c29486cb1fca0fd431884bf0df9021e05989bd010d034e0228210810f0454059861f0e0e061c1df84f7007a00ec0128013010e37040ff8887111a24ac4cb84d90e76149c7e885290ef63f2c5b18fd4810f02cc30f8707030e13dc01d8025010e3f1c17381ff111a265c069873a810f00ec02381150166187c3838187077e) (ReplayFast.packedGroup 6 0x3bbc1a5826f00062274443896e9a3b175c2ec8189072a1fac707886d97762ef42c48ac28597176c2ee82ca838f022c04785db0bba21b431386250596023c436862712e618947348621038e1d7440980331b3a36c40c487971a3a3a1c9bf93d69b63186440681bd06d654c41818e871d024f5c176803f048e363c0fc802b2bad36760198d5580e2025a436c08f038e1d744b9808b10da37ec6ce8ea5046a17649d58f4710ca3ddc1de861903ca3714015804100ba212444982112a820a1417c8cab2aa61c046aa8ebc9b3b17649d58f4710ca3ddc1de808f0c32079410283031b3a39a46558ebd0e021a144418dc51092092c01595e290db071c4b9881310da1e5c68ec75d060654c42ee85db28b220340de8d1d06d64de4045808f1afa36c46ec4d1d8eba0c0ca9885dd0bb65164045808f06ae36746ec8d1d1b63092c01593511bd536761818cab0c1e381caa9486d838e1d744b9808b011e204c3cb8dc9048e21b4346955300e20a1414083571c363474015804100ba084444988489a3b36c46ff8d9c90db17649d5808f0c320794432886d1d223a2473a8e95077a1c1c3428d1c90db17649d5808f0c3207944328dcf0ef63acc79a8f651b620eec3428707005601044364dcf811e195c4c289971b9e0ce459f4dcf81ba20340de8cab2a621c04307836b03124b8427b87350f7e1ae26e4c6191b9e37ac6be82350ef6372270dce811d2a37fe1768e829b9b183c35c41c78eba25cc269808b011e205c0e38dcd1ce635346ff868d2aa60a54703c07105020d5c01980dd03e606d44098303076a008c10b8797068d35362ed85dd1a9937fe2ec93ab1ca2390434281e90c2e219472c8707077a0374441887f12fe26944528dff03124b8427b8e5f0ef6194439a86db0f7e1aea6ffce410bb24eac728880d037a0daca9883031c7a07a414389b49b9300ac73f4d6d90a223e2699c247011d349e18182c499931864123960495f70b1c1b644d38116537c1018dc8814b16146b6408b814a0af42698e250116134c6ff8d27014a023c406881315f638dc3cb877b199238a43f684590f8a34e2664c4451c0e1a040f48615117614446648e1f077a34cc709c22d27e52bee0528afb0a3a22ea57dc4d315f6267470f4b75845a4c6257dcd2709a638a422c8081036a06f40c9808b1bfe023c40b85d7007a2bec37b8e1b0dc617846984afb8bae176c2ec83c50832384c2948d211a46162457d44d39a4e022c0528445011e2dd472084d31cc6264c72c8e5f284e39ec7188e729cf718543bd870713a258ac6b94b759a4e2dd4052469d8d3a1942736c6270c4a39ba6b9c7c50e692dd62228081011e205c0e388131c6222ec28f87971ae63af47cc845916ea3b7c76782930df23a9437282871b8a02ec5344b759f32175c0de8b7529322c026b9c8131c6222ec3cb880d0a3e1fb4222808f1ae63ad475984590f8a1dec69c4d739c6222ec28f8993011e35cc3bd8e6d1ec935ce4098e310f2e203428f87ed011e205c37c85d70bba13242eb85dd15463d543e286e51ae539b638383bd0d0207a430a877b1dbe3df476784590f8a3a5431393649c63148c45d4d279c62022ca6f8e6c9407176c2ee86270c4a380a42cc041265d134e28f88ba8117029415e808f12a622244c0888b131e091c30c80a5088a205c2eb85dd0df2022c6938e071c621a0437296710caa386c1fe84c28117205c37c808f011622ec4a9888b131e221c017861903ca176c2ec85dd107a10fc21e8063003619ec30493d710b21b9473d8c331876307450184591ed2134c78a4859912218640f28f711e420ef4312887f0a461c1c7d3408b902e1be4047851f12a6222c4c7888f10b600bc30c85d70bb2177421f85c50b8610f403181570f7e19ec04580bf09924e047ae40a590b2029278ec89112a700bc4a94f1188c2309277ec627008209041084eeb8bae17742644e9f8c324db2726c61903f5380e79094591d3d3616346828087b314541ec4d558d0a220a6a6c6270c4a350e71e94591c99157e2ed85dd0abd34ce693851d1c6e38943838d1d8ef63e7a0adc7e90e9d029604081b5037a02940ad8e291c2e064c68e4d278bb6177431386251c0651647094d1d889e38dc04785d7102638943cb877b16ea2c0658085891a6533262088d848ef32bd42c48d0282b702946a18d2702b6113c4c988130bb21e5c3bc8cc91a3a157427c8d549a3b3ddc2828d1c9993175c5ba8d33020e16245804b758bb234b23bcc44f0bb23d942ae8d2c82b7350c0528d27089e264c04785d91dbe3534775877b0ef23d942ae8efd02b633245ba85e8999317642ee8d0b08c2123c7888f1d19d12dd64b888eb0bb2056c18d810715fa36c40b183ad19920cfca6f8b750496397a0adc15b020e2bf278ec5d9083236c47a880bd15293bf62eb85d91a553bae2eb85d91f1a3ddc2ae8d2b0bb617642a28d209a9b175c2ed85d91dd63e347bb84f91a993bae047880d0ef63d9427f8fa89dbf3bac3be877b1dbd3bae7c687811dd5349e0478f471dfa349c3bd8f349dfb204c3cb4d279e8e264c79784ff011e3cd44c98f2f1dfa349c78e84111b493c762eb85d919fe340c67a8589020e2bd2693c5d70bb6176420c8f030a5235746b185851a4d3bf679a85d71e5611542f08d329d73176c2ee86270c4a3a24a2c8f0289a7134c1eb88309cff))) (q (ReplayFast.packedGroup 6 0x28f2aedc33f068619e2a5dcebd07e6006c0568eb929760d741475309a6120842aebc607149d57561438b24ab970c2411455c383ae52daadbc46f00a20fdaadac1e1264956a639794ceab4f3a445235591965e0aa4523558d81762922ac0c3cd290353bc5f3452d879a5204296893911f5554e5999553165d531ea6385e8aafb20cc1f155718f1623fc4db556786ba01e4a5d555786ba0a02aa9c3cd166d550687080bb20d154de190832b178954d60eb9408aa5f0744a04552d879a14b2a85d52d14ad53ce1548a3ea9cb2cf45f682a514a95366a558beca6874d0c4db54d7947e0aac5d754cf949a0aac5f253a5a8a64e9447654b7905e5364476549f97be0a845cb549997de52461558a56a90b0a8c5d35461976e30b43958c2aa8bf517c15182a11489517e5ca82ab147950ce0c78098a84f038c27a54218552192c52b541f90221e5a832d065164950262a78b09961217a29fec21501454f7642d966ca7430aa450f537fa6fe29229c0c75b0f152f4e3ad8bd2a6ff0aac5f05373892e3072153d373148a0a9c514537385520aac596536da87e17a29b2cbf126c30aac52c535396820aa452c49998dda1e2c4d98998a687266c376533986fe311a997c29f17494ca6395832b24692f76994837f06e22f72994cbd506f22fc2824cbbf20922f6a97ec7330e5e3122824c37706e2412456c5067817628a2832c2a31451381e0668e06a0c74fa459d5049a8ca2fb2821c07904fd3a060158e809fa700bc7e95039805e5902817c1f329e535ce30d8d728ae309142b8500b8c2a593a804c2ef26a5401616d96369fff00bcb2e40fb903e03ea048c0270121021e30a80869fe3125ca9b4fe79f52276a767c62d1d9d372630c8dc89fc700bc0fd4fdd87464dca7ebc02d2d093f4605394e49f9f0504a5b4fcd89225212749c5131d25086e091821a9d3f00ac74f40a3823a028a7e5c37b2b013f0e0e894ce9f8307849dc49b583d226d2476c82f11d9146e28d95a69adf12f46b74fbf8bb24bf27d4c29b13d93e9e0f981f1071e0e5c0a3836c9f470064a214f9f806e52227cec6e516791d5e2818756849f55c4121824f1fdd3e46032868104d93e362b484429f0700e40c6810c9ee303640864f6d8ee254ba7b2c62d0c5e207207dc54b01f53c862db8f209eb31d6c17f4f3f80e201b41494f278bce54d42334f2189be3c2e0a4857a9ddf07742f84ee383b2517a76fc81110161c84a214ed9836e06bc0c94ec59d8a3b6424984ab1a8d3b667628a9f09222ada767c6870c253b1625484a7091e2a8275ec63507ed3ae640c88110bb6049429c8a8f80960722243c487151e2a5c2498d0c951f12a42478a8e9d673acc25484a709362a62759ceb3156e127454b4eb38956127c698421b84360c5a754c24d2ae13a9675280c3017e3eda752d04d0176432a74ace9522260b4c8794e9585d60b548b94e9185562f7a744ce8905b20bc490c4e89a2820b6c8874e879d0e0b6c16c91349d0f442c17892029d073a0c91682f1222d3a0e16d82d922a508c639b823504623b8a740c2332baa015a73fd42525d208a273ed4e10591383e2a28e0e9cf7256c4974e798b9e174c6b14e7585720bd2737c6d10c2539b6405889a9cd3028424c86bf08cd39060f185ee9c7b01c41404e3790161fb2718c13906ee20a40e885890bca25a44b289671366235c43a878d27420b740b44e2583a205a270fc1d5092e55f270dc2ab14a5383e41480e68eaf00c417887569c0f1c2415d4e038fce0e5a6ffc5230eb92e060c4932896ff2dfc2a28b809b4326cc3c34d8f8e2a590a6a6c7150e95350ea48808a9a3b563426c48f789162dea300d65b11ee223a1e9c0292bc5026e04d86010c820f4a300c5db0bba350a04dcd1d01361044737409b92e639a468e802b0c32000c3208dff1b1e35346e4809b05e20b9c6d081c70c0135364b98e691a3a092c30c8003111226046a686569bff00ac30c80871312224474f4d8f8bb617747014d4d8ef639ba501c0dd02191b1699b83d88bff06249c140038c4e189468e86410006092c1e98d4c8007189c31280031b4217fc32083d31a9a0b6c3ae930d1cd10f4e0e181b5059752442694003838606d409981c3036a524473684110c4a189c2fa864109a61d740018d4d00560b2c73492f706063a1c1e9888f03f50f4e310884f1b1d0b2e32084d31a9a00ac50186270c4a022c165875d1cda0f4c2fa85fd0e461dec0fd888d132e35cc707851f0d8936862ed85dd1b41373e12a93f29b93092c0fe4db1968a07f22ffc6270c4a25cc2ff8e689b3b1d1c1cb43d9806203e21e9c6250c4e0f641e98e6887b3189431384fb0a0a367470783d90eb90f4e27b86250c4e19041e98d9d09fa13e40458e0f2b5e0b2a6d0cec528b239e26cec5db0bba3a44a2c8f0a9b1f176c2ee83f327ae0ff4aed4d1d8bb617746d094591b1d17fe39186250c4e204c32085fe8c03176c2ee8ed928b239f22ffc7971d0639ba04dc24b29ad000e0e389730eba134c045808f0bb2188430085ff0c4e18946a68e6905964eac75c80031d0e39e49eb803f0036091c6c7802b29ae221c04d8e7500d620c406a89931d21026e019880d037a1a3404d40038066023c40685db037a1774a2c80030d1a01c404dc28101360da2001c6251d8a0b6c2ec93ab1d7217f42fd880d037a0db4754806b1a3a) (q (ReplayFast.packedGroup 6 0x5afc9f3859726a55cee2a5882914522c9c594966583aa59924aac95501895a5615493532742292c524949d14a11fe659e8b3316622d04b4a8abe8f1b1e343fc8788ae731fa43a857379016204427096d30a6e1c8497d81af037e048414783b506ae0b0aac8d59117fd5cce36786d30dae5cccb9a82a91402502ab9ac9db0c255cce4f6940aae630aa4a108a4f0eb21e2ab69c4e10a65584e270933ca9cb4dcca7282a92da5542eb098c3e9d53542c622424f9d52093ab05d60b18515cbe0f085f29d7320441f983f7280651bc00e8eb90a2a05d40864ba794ae0a7c5d3572d867208aab95cb97053e291ab79d6f314a55ca605d90daa1671efc5f081e1148a2f8c5d78751273617bc1cb8099159216bc1c18089087a2fa421290b2a52b0f3494a572190223802ac0c3cb2b015ba62cd8be0ad27047cb49559f8e5620a4b904a2183a22882059c8290e5e1654059548d8bbe5ba29e8c11f1dc52f1e0eb837d29192ea64e0819d27a1143e5cc8b9d17222e5c560850f1725230e0ef94ab16762c9c5948b2f157e2cac4e78b351662143e397854d01e2168c73a850f126e230a5cdcb2517462e6c5c88b8f17522e5c2ea839d0eb6207c395864f1c821e142d797288b431af45a08b3316622cd4597881f0baa16842a6959f178e4be44dc8abf126e03c428754618e5e5182b94cd1b17415b96b728b3aae4f2ccc5988fd11671567e5948b2b0eb61e9cacf89c1281d5c9614d8a48978f1e343c3875b178e193c59457238b2a1664566552f905254ba5e9c96913661cbc3c3971917a55c86b8c85e2ae3f5b84b7197172dbe03c4a26813914865c7614d8b2aadbf5b7c55f571b9496123c523571992d2259c4d989a30f0e1ffca075717949a0a6c59a56ddadba2d02b78c5cf0d7a2e745d38b91171e152c3978829073a1d6c3c389b9135e25b44bb903315824be49f38b930f4e2ea2b74d6e92de15c56267857ea93f14e4a4f8532ae2701d413f571185324e9459d570f9f9e245648a8fd0814f029ca61c117298536863ad8da0ae1b1f4443ec87d02d15c2e3998bc0a9870f343af94c2ae130dfc9d257079fd6091c82d4ffd848e08bc7fe57058efa4ada059c0b30bc55c0e3958729176d5c065c78299164d5bfe12291b0adfb091c8d956fb84a208e41229160a94316e4a5056f997c20a7c5cc56f797c60a7c5cd56f597520a7c5f856f397d60a7c5d156f1949629242448a52addf0c6c13356ed905217a2b75c08915955ba624b84a3180957c6af896e9148a0a6451e56e9945257c6af882a505362e52093c12706315b9e14d849717355b96529829b17455b8e51f8b2705362e3ab70cb3f14ae0a6c5d356df943e0a6c56056dd94b20a6c5d456db9d063a1c2048902adb3045c29555738b3e3f0c1c19572aaff1facabf54f3a9e62c9ab6bc4c92da94dce9b98a54ada7125452550ef84a209148774e839d0643be87796d323715b5674491a921e20b748b74ff38086316c6b6805a9207240c7f954bb994652ea12fc9a304bd5b4e16e82f122ed346e3d28d1aada33fbc16d901cad9f208c2cb85e4ad9b06b42bd54c3a986119ab65c5bf0d7526664138998a93f04842794bf58a9e4ada253c4a717462ff436c84911835129e2538495293e1b645fa56c98c924adab63c01307ed5b162be8577029a13c2a46c59d29195b0e417948da91a23b2b60c82d0bd15afe41685e2a1df3a0c87a4e879d0e43bab5ec5b10af95aeea2f932f94aa4cbc5f65587ab0e015a9c8d39111c915be015856ead730df49d256b780563a7c204804327110c5e0938316ad6b22440fd561fac3e221ab59c2ab14915ac65f182ab14955abe1558be317ce0f3473456ad8d024c4c35448b7916e222a989c98b132a2274448931303f54c0e98180c481a718ac06956ab831e38da70dce1b17d512ae255849114955aa60ec8098ad4f2f141558a40ad4b2314180565981ca5962b51c8a9111207eab50c1cf2d3f0e044df5691929e2392aeec02f2bba2d5e5ab81fa9b830cd4114490383ea37047ec82d9203d10c60f68ada82df240c218416d82da06740b748778e56208443b887b13662724a0787d70ffe5a42b4ec5a716615a6e4dc89af10f6231417e830105b2067c0d181690b023902a93d5272b315a66078944c8a1b133c286569781122cc2b4ad49d16715a4e1e58538a77b167c7e193bd02dd5a463728784a9cb28a424c8b32a7434e8455f5065a0ca2cf452a829b17490a9e15394e4a8db1454a3653cba8b24f2c1474ca3acfe014436c8ebc992b3254539849719455a3e53a832114dd2df6462957696f32df45bc8b88ad1701341144fdb849a08dc7ed519985ba439a877d19921de0b748b556898b5e3902b42c073012d33460a2814f072933366668cdf09123342b41c15306d92de62448b78acff0144113567b9fb608ec7f755cb809a572a8aecfeb04724572b3bd433290602627f9cdc11fe559c65508ab709122a62b35c3ad2c5a1e2ab30c72b2cc159963ad872f2cc302cc2f4565f8eb603eaab3c1b92ace0a3ab2ec15302920e52b2cc3590591595e4608876ac9f131c09a564da56e1b9495c54bb8db252eab25c8110f39590640f872b0f0d58f68d8823b22b958ee35781c8ac6f46a4168916eac5754dc5e8831d17dd584e52982a91675558eab18c10ac172cd4b02c2a914994196832829d0552) (ReplayFast.packedGroup 6 0x207c394878687ab0e743ac85d510161af43508917108e25e423281370ac2108cb5e8c3a869f1b3c1a08c290db2307452a80a11402502c30386bd102230fc9b9834f27fa0d149a98bcf0f362ffc38985492986500c619434f8d9e295461f81d50db24dcc6148c1d01422804a0586bd10223114414854b0bd225a44b2891308ce0f2ca5593fd29de2fb45e78c33064a1a821a0c3d5069e12ac30383410da61b5c40884a729c912ae2558607069e0f541a094cf29e614fc1a28fc11fe112ae303834f07aa0d0436b86d90d7a2044b5894f307fa12ac9fe83452d4e3f0432283f31fe2535c52283cd063a48e2295c38315910d060f1834087af139478543d5a9620d3c1ea81e1264a1b6436794990bde131c9bf96b129ae0f5c522852b299e273c9cd85af26ca287c528837f293914ae1a781e1264a20442a089eb149d0f5e15594b129ae0d3c1ea81e10bde526436986d92d621b3c35b937f07ae533c4e785af26ca10f45f4872b21661a8c21292aa87af0d3c0f09325055620442a089eb17cd0f5630386cf0da61b5c36c881107aa0ff433883d729ca52649fe852b29ad191615580a129862f9a295d6a70eb6209c32496b12a6e4e044dc893d123614ac3418a4f09c256a43224683822e54b2322d4030e264b4a295d6af2d2639a21ebc6cf07aa0ff436c964f069d0f5630383d52956569a1eac34f0c0e1b3c36994ab29320784a1786b726fe535c1ea89cf26ca1cac351851d25a90f56303834f2956533c36b86d329ca0784992937f0ff21214a4c881127fa5a9c3ad839d285e209c38086d92d621754116828510161af4a6b95370e5e19143c389b9135e24f448d88c512ee0f5452781170a56548426784d1056e294439085b10ea10f5615580a11cd227d44fc8be708ca0f541eb95770d06594c10847f983c24c9440889ea8d4326cc3fc872301cd0d3ea58834f1c35132e10b8052869f1a84a5886070da61b5c40894e5069e15242a794cf2932129e1a287430f350d3e36b86d32962539436c86cf0d420ff42658285094e181c408950b0556075cb60896912ca24ec46b8913108a0d3ca10834528061c4c3cd434fad620ff410a833b13320c4ca8383f3149e0adc38a82c104d20f347e692891486535c91b81a505c60d3aa85d4b10db25ac441686a110222914abc8965122656047344999842a0cec18b4845a9621b6435086d70d9e0ff42658285094e19c4b6494988d432114a588e1a8c8b19143508998908b52c4303884529e7569c9a9c34526a52116a5894f30c0e1b4c36b86d910225264b5894e527fa5a9c42285451fe32f9c1558a4e908b1d6c24a882d108a0aac0eb8325149e5b044b489b30ff21c8c3c34845873a125441685cf10161af45228be703aa02847f881172d82108c4b48965127625dc422852b026e1584267857f17d153cea5894f30da61b5c408949929ca152c27094cea9e752c441686070da61b5c36c86bd10225264b5894e5092a4ff427094ef28065a9ca6783cb09d21c4c3ad94f3064a075c36c96b1092a1b3c369880b2b8603ec1b78a5f26c953ce5228be903aa02842c18f26a9cb5cd415589f70c2552ee0f9871f0c2552c6a558606a843292c52094b1149d26a61999517042a26a29a9c8110cde1e724fec9fd0c25181e3678607054d43be8778902a52b0c949c047f98ebe045c4058811127623243fc51d186562c9a61bc2ef23652df616e917294bf1adc3f746078d9e1b4c36b86d91022181c1fe867503da077c1da94bb06de4fcc52f8b7d29de273c720939b0d6a16bc9a98c37183a311461983cd23a130de3268843186e151c60f9563252930de60b8c0915a630dca4e8c2ea6a70ff459f8b372aa647464cd8547251d2df636c86cf0c0e1b5c1fe867503da2df2762cbf51882150c61a4bf58a9e151c6184b7d87fa3aa4762950b0996266c5fa4a5f8c0e27be1fe83c0933719243278b3c90875bfcb834643ac7a091c32147f98a56548426782b70e41190e11791d08c0f1b3c36c86bd10225cccac881ed03be3aa41db83b5066a0dbc321950b285e181c4e7939b09c216bc3fc969514aa30745e78c4715b230cc61d85d501420e743ad881f0f4a073409d811712f5181e0ef83b50d9e190ca85942f026a12141db93f3066a0c6c0f68ea90dae19cc35e88112c16181c4218bbf0e5e5ce44cd854113d630ca4cdd6fd25a5210e1b781ed1d520aa4a10882729e62904524872f0eb61e144db899b0dda1a8c9a993e70fd24e848dc822f2d35181ea17848506361b3c36c8811167a2ccc5148b2716522cc439788430a82181c4f5c41929dd210e3ad80a1104e202c35e88110f0e26e449e891b1cd211941e58423084a53bc59c8b370b62597408b97150a55190e0ef83b727e60cd418d86cf03da3aa436b86732e661b6440894e51052297cb0584e10c86210c52a8bcf1866075443fc5450bd225a446489b32aee08ec9c0484390520c6c15494212bae29042a29731236226bc1178b7c8c871b6436794e52e662ccc5148b370a8a190a270c4e12805190e594875b073a07544f789eb0d9e2cf441485cf0e020a1435e8ff10bd225a44b288c91366244c4bb93810f0e39a434186450c861c8c43f973710862cdc069957694bf3aa4414854b14be29545df9665179d297e754973b0a9620a4154942129e629049c0872f0eb626e452f896d2742))))) (q (q (q (ReplayFast.packedGroup 6 0x20445d28c3f123a2cf45e782071086153c2a28bff1866047ca27940328de3b8caa182250a2a2b6461d96fb0b123fea421c7f929562cf448e93f30f13210c128970685eb0d0417a8ba705ea0bde1a094ab2dc10bd617b81e106820c4c2f982f50f122e742a6850c8f1307842f98341295639bc2a685410d062fe22d0d6f914910bd61a082f703c20c4c2f982f50a1a2e7436686bd2bee1cbc34187892a6e16823c4c6bd06820c4c36682f511820bdc0f085f30a1a2e74afb872f0d061e2497848bf97c62f9c52283cd092648da3c4c31b06721682341c1e10be61b2c366881129de17bcb638eb88b431684322cbe3148a124c05345a1905628143ad8787137224f42d096f7053e1a0c5cf45a194961a0c527450f839e0df41d640a7972a2f8c5f380a717891436b958bde85eb0d0417b831329564e540f085f30d9619dc19a822527e639bc9f4836f06361b34b71872f05ea4f9c32185a085eb0d0418994ab05ee4e5419a839f0eb607842f98e6f2dc61cbc7d493e906de0c6c2ef96df05ea1e2425596dd070e230c287829b0c9e291a17ac34105ee4e54b7180f1066a0e7c9f4836f0636202c40889b9136224dc45f8e7505ea2e4c15b83870ea25b7439085a50a190e7e5c88b2905362902189c7f906824cbc1a0864485ef0d041cf8ba7073e0d045d182f70a965bca17bc39f06825bcc1cf83412bee0bdc824839f17461b2c36686c906822044189831b065654dc4fa94ad172a2f8c15b94bb0c260b045ea8ba91f7e2fa45f085831f9e122448a4ba997aa1cbc5f88bdd0b2e1e9ca078ba92a550c4e5e69049073e2e8c39782f717a6527418981d710521b341a08a050eb61e1c4dc896d291a17a2502cb91053e2902189c39f20921b2c3648811023a0ce418a831303ae1b3440593890e2a5234a5b924f06de1bc43f743138ea22814160831297a71cbc3668be317a62f143ad8be1091202ca5ecc1d5092e17a25e9c9f70d961b2430986cd1022047419c831529761c5416083131f7e10f49b99244979b0e7c460c3412be10bde824839f17460d0417b95f70d961b24405881111820c6c1959537295a27d410d8ac90146184c96a92ed2d3204e45ea48c18e5e20a44608bcd158a2b243ad8787137225b4b919452979b1cbc41485991b4240ca460c72f0d961b244058811023a0ce4051831513ea086c15b88c11592184c821871525da0e3491a48c18e5e20a42cc80f1206651844b488c10c264b5417a42f786820bdcb808bae85ef20a41a0872f179a2f4c5ec859920660bdc6d0d46112d236845e24bd995820a6456442f78e5e20a4364834110161664078903328c225a44fb88c11366510c3c692d5048e0bda5e9cabf165a2c942cc837d2e212f36196832b16592e8e1a08b9c873f0d04a55839f2dc127e61228ff8873f077c1db8335209252ac36683410d7a517c5e993e725f227e42a58ba318362cec5e68bbd18862f641cf85d50eb6081c40f949893f32f4c82481df076e0d0436492f904fa4f9c3a889f929561b2c19a822527e6474a5e9d45f03be0ed41b783b7066a0c6ca5583412dca5b7cb7188292de2152c2cc971f20660e1c5e954998f4e549aa2fc341295639ba824c7f906822e946228c3f1852517c5f6949915b23114614854b10162efc195949d188e303c4039048a93b165cb845499974a517c5f6854b0b322efca30c32b2d71517e2a5882903be0edca55831b066a2cf45e78bbf040e1d6c3978787137226bc4b688c52066566456c92f917b5508626086fe929f5c945cc47a98baa3f3c3d4894ea7131b2c36483412e6a510c14f89f0a6ff42cc50f537397c62f842128be8973b2f945ce829f14994daeb7a8a589727290cb8e8b92a6cb293c59b829b173d3ea636586c906825cd47d49442a6a706bc29b5049985216549d2836f20921fbc0a3954aa087410c9a1d34315860dcc5d6504386de1b24405904314bf206440588171022510c9b581f103e6297a9a1c37d06e22b1a96ac36f06ee410c5ea51e18b36303a189c38f17ba48d2091c3150626048c113504385820d9c821836894bf297c18c51d3a3c246cc8e9822f2ba94aae2ce8c0e940b28143094ba7974e2fba859cac9053e2b027f8c387178506b60d683b49f533ea44f84fcd8b4a5c32737d717173925f640f897c9c37209c39586a326861e124bec1d112f9297e0db836c93f35c0ca308bc293eb07bc0f98312933350fc3c6497d8706167c39597190bc9253e4a7897c923b18b433948478c5a19c2422c02b27123a7a403c6870d6d1fe636d834128be1916a5590648c0f0f9cb6944a78daa39ba1a7c1d70c890d0636c86cf068230742ea8a012816181c4088a5501420d3ca5593fd17da2f3c1cc81d309c230cc08b84a7188a0c943fc8c3f03c217bc4e7939b0b5e311c56c8c3b070226fc09d96348ff329540e993730c89129e40884a68c8b20bc19285450bd20f563508968869f1b643678341183a295405086070d7a2044614834f07aa4ff41a29353179e2ffc7e08493186614fca6143d58db21b3c1a08c1d01422804a0586070da6202c35e8811188a52ac9fe81e117da2f3c992832503a620ac3ad84850c8a30cc2a081170d420f544738c472b422efa322c1e1264a12141cc85d5280653bc2748713079630ec233891d123223ac40383ad0f4a0dbc52f8c468ac32b641c08c468957) (ReplayFast.packedGroup 6 0x1da427043178ee20c5a651c63d2cfd2db61c4955083d707acb14486f819e21ba3fcccf116da340c29e8cfa8c6f18dc65146838d061fe2237c46f1d7918b6377862c99e718d430945e590521792580cb011a592db6678854b16d933c66798cf50a8a33c2347c68f08792de640588110a7606dc2bd4b778b2216746a948f796f22ddc25088f6a12f429c84b824b04664752922c6370449474e288942ca2f318642b75119965a2cfc1928b2896ef2ddc24a8b70a18f115c22490c6a1ef516c9ed50a79ff63fb411a9060a12f46d4120915e9ffb5bec7fe967aa11f4e1c0fb5049865e0c9c5e25043805601649c381fe844f18dc1134e818e121cf25b7c7070e7918b6316867496db150467c4b6b80823a023fccb6f16da15145b546838d06151c2a78b84851b0a343fc4c538e3e314a803c61d03f9345e2c48d1681c7038c2774e2582761624712487d8f4e04e443e87d2a007037c3904cd986fe33642874ff9890a1bfa4ddc9bb11d6143a7e7c4e10c253ea641496609c1f20a42a2936d1c1d3e8e85780bb2059231e4638f589e4f078419c92f091bf0e6c3ad83210572268446788df1d733d64737c1a306a536862da87ec9ae303b40984a5d8eb6297266ec1d519b9351e394854b0b2e54aa69cc5b329053376044859d290d33662d3939099a758b43c64ccdac5a5902665d407214e02ec8124213808a084a463d003118d29be2dd87f094bb29bc52e4cc7857232f263ac871131131c626085ec98df12346a34c678e56207c0e9832b2b4258b40734c6385d6450262fc5bb0fe529f662f8cd3053e31ba531ca6314f93186926877b249d2a9e92497052575298e55382a114c52a160eb85e894df2a141558a6e98bb15fc2e24bc7905e2f1a62cd3030bcd217e42f80c4961320a43ac85451611315e1f38f6c98a703a42794bd98b621fb2542cc53195129b6536968f150929b65ec832b064a29b25ecd54f17812e4e5448487150d281608e8a0494ef1d6c1928bd894eb0e043ad83251725297653a8a5d14ed314e1518c56989b208c7934ab783aa2ada5ecc82b2a692ade41484a9281129be14f8c5894bb0a8452e4a5b94de296a539cc5305560a8c6264a6f94e60a845374a8d897656d2540cc5d17b129fe0e78a8094f70e045c94a6194f629845464a65956e29fc5324a6798c2299a55bcab705460a7c66c4c6198ce0aac6314ab798c20aac6384a6794ce2ada53fca7f05422ab2633ccdf053e31ca530c2a114c12af655e8c6719c60a7c63a4c67a5ce319a55eccc71579318e1518c6295030df45c94a6794ce0a845404cc7a5ce2a12303c8110c0e129a62ec2ab05463172661c681283531ae63580bb200e0a1c7fc4c6ba11e0a1c84b4bf5a17e102486b4bd998d60a7c6614bcda29e46d416c9228882f531c20b40a5814a2f325e9c82b07592f36a9d8d70814b54ec69c953b01492ea631a83fa974b43dc16e917897471c541634b9f905220ac66f4b9b85b644625c9c82b2cd52e463128086962b00ac9c54a05809a0f524fed64d0dd61ba496849fb8b1a33724fac63507e526c62a18b14926f333449b8ccf0916332a49bc4950942331a48ec1d12779245e2d385931a5524561bf932882cb073c1be850f29f205921eac8191016205c1ea48c380de01b40e448c1807622fe28c83c8891f28dc2478a329087012c1fb47f98d2209fa350c2b92a411a0e5c58543170d191603c81c887af236413043d5a84a08aa059c54b01650e7e36486b8869f04e439780f11cea595c0b243418b3a4cfa189c5b707ad0bde9d08ad8803f007c18982f70cd65c8217bc01f068207b4af842f5840e55da053cff7048a456a051c6352b6d007e1a0801f174e0bdc00fc2f50ff20d0435e839f014607844e7939b264a121499786cd0be6007c286891726d64dfc2a3881f069e029c5029389039e0e0419286a111ce26fa1a7c341014607843fc839f05ea273c2f7932f0be6143400f89170a8e4e6c9bf936b2be2047419c812f2bee0e5c290872b070649d2051c39f05ea204434186c90d96210c1ea8915003e1b2c36683f306822044b79850d122e23041a78339014652b44fa95f711861d6441486410de6095c45f81d7065650221a7c341122e1b3435e834f0c892306254971a917f1b345f188bf2886123c1e6871523260b9c944401f8d961b3440884e1023e14e4a21801f07ed0f5642182f50d0619b446188c10d9a0e7c1a096f32bee54dc48b948d0a8a0f541a7d389069e28121eac8290d9a27dc5f18a45178a510c1ea8bd8922f2f9c527829f173d230e19c864325c92306336881109c23e8ca21930703de0982421c39f11811a0e1cf87f906824cba321d4df04cd0e7e17a83410d7a077c1db94ab06360cd49f986430bbe273c2f793250b5e121442186cd0be61a0c3798b9b26ca3ea41cf96dd103e230c2a38a4705362cba461c7890d42245cb93484386824192321d4ab1086230c3214915922a153c5fa84e113f924565fe89fb0a8a184c2708bf891870bd41a088112dca3ea42a284e126c9190e1a094ab03be0edc19a884327e60c6c17a88112dca3ea41cf882909c24d9408b86a112d21b34414891506820e7c3ad86cb044a230c3218641270226bc4628301040e08bc51e96e7234524565998bd91451230e24286f30bd21e240ea8a28908752ac0ef83b727e60cd417a87f90682)) (q (ReplayFast.packedGroup 6 0x24844ad84af041e16a2ac8c5d10ba6135c26a8283018e1c041648ed4831735bc01141038316040c7a2418b888e569a081d5a91bf200ec2e985cf090a01cc0c595b71f2e114c7d28e2d26664f6c1f383eb012a040caad9590ab6f56a46c68df8ab531154ad3d47d1f2d062e01d85d30b9e12140399383031605c47cb84531f4a38b49d5868b26664f6c08185191f7e15ecaad86b3101235bc29995919436008aac6c923130552260c494889b1b00cc6c65581896e248c4455579881a3e2a034c89d00d209bc09e883085771c2c15d553d804e016aa9ac0652bba0a1c2fb826ca953221c74f53f591f24f3e4488e9ea75b4fcc974d4df04b604c28cfc4ad0932324a672c1d72d852e4eaf693f495132e4c5448ceb092e33928cdc741094d427e1d2876710394216367908ea0ff01f4b3948ad80a222b282bc65d0c253fc636685f1036212026e0d2e9045505eea55817a9a4f28fc0448ac2939f4fa40f189ce9087421416d909e82f705eca3593e903c6210c4e7c7eb0bdd22b631e83f690874e5419a817b28d61b3cafa939527d2078c2eb83a12aa2210cb238290914f300c5d8872b1801210e11495cb015a0724149835d1b091cc63b685388e4f240c2038e86855f0d7ca9e417b8742175c367939527d239040f185f3055e05ec2dd93e70fc620747b293d50e4e1cb412c86af06164eb2396c6cf265a467c1484727a9560cde304867682f70abc72093e90d9e4e540f185f30bae0e841ca817b2ac602a419b82910e4e0a0219bc28b066d1c9e1d086090d2a4f54a558676855f0e842eb86cf272a4fa44538e41026a50cc0f185f32a52568c42185810dea273c82b836f050a1b6c1d48385070e22b4148883f06be4f5415787271fe22ecc51f8ac3176a5c0c2d78bbb0f4a109409d94a913591c9e396872f0e564f3c6098add14b2308461e8089084a51f4a9a907e855f2f046008c490e4e5504398947d120654d415748ada7d20e842eb939503c61abc456835d05160722456c63304b21b3c6e08292914f229c1ab835b05220a4c7b28259015a5952453d4e11cfa349c162802105220c1c140869510390acea7082c4855f0abc45388ad116223bc4cb89950e763a1c5d28407210659bc8cd42af8566015415754a9a95205aa5a8c61f16a1558eb1d932caaa3006c054822926595506394970aaa6b54d448155378e361c5c40e550b8ed2207438d853a939f4e5436781e30bae0e84a8b950b0f2a1d344e7874aaa170e842eb86cf2a2e4fa49ca946b0fce4fd43c8881d25331a2435c5057a7d24e5436782850db60ea482b946b0dfa130494c8e41286654dca8590e1048e1864a3e92df2a59542e142905728d61b3c37e84c1097e4e549f492992a9e54dc72094330db60ea4a8592a9078216bcaa08a4914a210945255537a7d23904a1991b9211254dc1e2554fa7b620fcaa5c0a9052554de72095372a7714441e05537a36646b4023825101761044a558a2eaa17254c123888b11560aba94cc6cf1b9e4cb4148868d2c8e0e1c8cfc0a90501415e0f185f3233e1b6ca859385097e210c82b92989b8302b46e05057850a0ea4a3d905721c60f140218027017600f48dd8245055e22bc4278056a33f1b3c14286db07521a6c9c284c1097e467c30e9536a33f4e54a94833728f620fc82b9089233e1144ac65537aa6a415ea3d83c1078a3ef402390570a223902a9ac02b2a69210e9ad8631108601449965535848a54b6b5182aeaa53096c9f955278c6608a219bc2910526012412c86332a0e0cdc11455178e221c3c40e550b8dea04d2a83c259288953e63ca97388e671ec41b6410b8206042ca2b45e39046165c39987a72a52178a3b1c7630ec2184aa79d45d0ec21d043cc54e5867a4d8aa6bc5bb0bd9533e3b28796a98f1d941f393f9037e1202a5bc6690f3952d63b393fca96312fc9f554a187ce1082a4cc663276d52363d787ab10121e5c3a3949f07da4edaa43c7470f2d41e64169078a8bf0f9caac507983aa12b42f4506da0da0b7483c5199a332458a9dec80f1d16062c0c487f2a3d31d043cb4b658e6e396c11a8f7e969347a492b82db23012d1e28b83c880c31d9429c405f80c2000402f4a7d897617b2150c2a1169228e414f8b6494c729f45314a818c722072539cf650ce129869de867894b74ffc0c94a2d95022982515ca7314b50a8651682ab054228aa516cb47054628b24fac115052a1b644fa545b820a03fc1d3945703920514a6240f3806207f499b80f2a80f535c5df53bd84ba18cc33853a1949a2f941558c289d23291c7488bfea7232ec45ef837f18054e2e3ac85472a594e262a38c66a70f182c421537f947e2efc1548b2680970fe4025889aa6e700ec1e148c78d121ad20cec19f033a231a737c8e711c6232446b8e6f05fd4dae2e087f4a6cb202c37c533f90121e5a997c80b0df54ca632e93b68633047418c53038cc24eda847c66b0df903f605d908f00ad03de07e800501ed4bb61a1874c933f573c0fb4821848a33d2376c0430dca18541288625081250722b3c4250d7e2084351858f0f4a1bb44cf88e11236159c0d28464a5234b4c204929095d716642c18aea8eaf187c3ab50098c364022973c6f1100d2e7e4138b9ea5ab1ebcb5e50a78ed25b4a75ec1e1139d372636394b49a5b00ac6e44cf58c3a3f8a189c7b3062533c63d794a089c3) (q (ReplayFast.packedGroup 6 0x375c721942919d6374c6e5844703e61c7c01e8ddb078a1a2c30983ed07d229f2509c037266610845098a1509ce139426f8a7d07d6129c5b8802294fb17542e985cf0bda34fa50ac5ed2c9d284e2ea85d1123e0f9c26f8a14923f17542e985cf142629f450d44b78c82040c2e985cf090a3dec6f48daf006e4ccc21084b70a3233ac2238f33275601cc9ed84e709be0fac0118a1b2ab6025225bc4f70a4a3d8c45c89351122080c72e8d2d05da4de477b420f9252190408185d50b9e1214107803d285a0f1427b8421153a12dcb1e8f7b1b5e1154a5080bd0a3212c47b19579123d2a76a1684f70206144454e963d096f251449184b6953b3d8c45c892d124212da2f8c833125656ec45c8f08841f24a44b181030baa173c2428a9d28fa38b427b85192cd611542f89673041e22e46d58f63017a58f4258967b92462512b39c6890d1615dab35cf7b1ece58f4673cb6911712a76494896319ce190408194a1153a13dc68896652c7a3dec72e8e230a2250a4ae88f62accb13dc4a0894b1256224445c96650a22389ca148e60accb3874a148e569a2313dc6d78db32c7a14444a095791b552a76320892912c6339ca50810307920f046889665153a02f46d78d831b1258f4b3c8aa59122252a54ec5d3153a0f9c5524a9d8baa2a72b32c44b002a121468980bd2cca4f6c79985091c2959962e985cf07ce56d45554d139b5e14246c14d118206174c68880bf152534462ea85d10b9e0f9c6868d071a1658ec2d88d130e52533c688563b9c4e14247bd54a1820617542e984850b02115467583c12b023454a508d06ab0314142858e2299d7174c2e7852519d656042f68d22ab971a2c30955818baa17441f384df1a1533ae2e885d32c75339e32081030ba2174c2428421078a0f049cb8015004a13dcae58ceb19ce160422a963b0a4933ae02388b92baa24d472e8ce9912250a2673c0810ba2174c2e7958119ce33ac67484df0b5e3d9aae5c5d31b0637f4708824b017a3fcaac0d5811b96395c730844b2b96393aae8d5d11171598605e84b092c7258c7c355cf88aa37d24b1cdbf020624a42e985cf2b9e3e4c282877b0aa2250449588b91ede252c44889630a3238bc42894291cd6384cb2bc0c300bd258e1e4942d004a00ec7358dbf12c638baae7c9290206174c2e7947d1c5e3e1c3bd85090aa225044a5892b1122573c1e4942d004a39ac6df896384960bc44b144b78baa173c37580bf096d594e2ea85d100d61a14219564f8baa17442e985cf1ab60f9c6a2498d8c121ada4c3cf81081a36ea26ed62d09ba062a494c40b081e36ba352c24b0dc617542e784af125224844938891131a261c696865b0caa1cac2fd86a4920b17542e784492c5a12bc4908904ab1b17542e780c304a212dcac6865aac9b1dec2e985cf0ab158f62e985cf2d1958ee67384df19d158366bd802b0496401c44489810cb61dec6f455cf89ee144445c8f6e9ddf16cc77755818baa173c3758953017e5602a44c033291155e649588b8a8530bc46964e7b8baa1744ae74301919e0c0271ac5152851062e2e885cf031522e62e885d30e0e13522d4c5d10ba61c1c27f85a91cf613522d4c5d10b9e1f1427f85a883171f142d44103aaf2040c71a818b2c7637e445c960cac77370c2ea85d30b9e00dc99983c91f16106c27b8f252c6b154c021894110660f7a0c5c1031c6a062c7c595d51eea4ccc45c8df88317040c71a818b2c1b3dd47c595d58ba6173c27e855312ae2da6495894083173e845b486eb117237e401b83c90a223e5c22984471f4a3d1434593ab276601cc27384df031522e65b48457089611547d28f451f2e1a2c28888b91f19572e3458f8c8317174c2e78485012a3bbc6b08a1b031556de6c9895696d32da46e14ee9ab7615645b9c94711e92da6abc85d50b9e57545b48ee92af224a442880c3049a017a5b8c06d00e6226a5b4d5791b8656dc7d095cb123e583441995bb1e4a09442ea85d316d22dc41f38b72ac5b17542e8867f0855572eadb95cb1f41583611695b71f42370c49488912c1a3a8c12a8e9f1ce15836abc892910a2040c71a8dc300525832adbc1031c6a370c01495790baa173cadb822d04b23a8c06180410962016cb14c851125156de6e195790baa173cadb88f31246575606184b0ab6f370cabc85d50ba656dcabc85d50ba6173caea86db095e24944a396292a0e19dc7518631271e3c92b14c5d30b9e1dd42ac8f8aabab575433a86311e4956ee2ea85d32b75575e4a38552abab17542e983df0086370aae7c067085934860af85aa92af17442e980cf09ad13764778956820755e40818d211e8a137448f85d50b9e12c40618dc2ab6f106cadb5579aaf2370aae5c5d50b9e3e2c20586eb095d13762ea85d10ba623bc495842b085a180c006806709ba37e47ba95918a324b8a690d47d007656441e445f18baa17442e985cf1a56342c69093970be20f9c0d78534ab231464ac89585020617442e784850bda34aaad3c76528055646ad3803b078a14647d295cb125a5642ae5c3fd020617542e985cf11e2248425786e31f42106c6e195b79e4a56a602183deab4f3e5c081803b0ba2174c345939707920ff427b85191eea083c26a82830e023b540f986132b4e5614ac855a78ba2174c21e8d2107e21db4299559189ee56447ba420f8baa17442e7892d125e) (ReplayFast.packedGroup 6 0x6467944e5890a12041f3849d89ee0f0221dcd2b093a4cc46b343eb89ee12141f5848107ce0f0221bd5170e261c3c0e0853688570784ad143eb81b6121421587130da21b541f58612885720449a9853708e639b21f5c4f700320f2206dcd1101b50fa6305860d07e2531a081ca131ac1036e21589210c0e174c2e784850876036c08183e707d6286c6a784e709ca0efc01184a7086e02ac44d41038ba6173c0818a1b1a9e139c27283bf0a22129c4b18481086e12da081c4e909be2864a6340db887610ac49083fd0c0e036c08185d50ba612141f4841b13ba36bc7b189291e1d27762e985cf090a10ac49080db0c0e10ec08183e908360ff42ea89dd125a22e46d596351e112846aeb88f493bb174c2e7892108760ff44a1855287d30ff42e985cf1f0210847b595d507ce0fac1f48e2b1436353c3d9851f007625642bd8437029910ee21d81030c0e10ac689892101b612147869315083611ec23e881113ba06fc9fc842b0d9a174c2e78a111ac14c567c085091c553c3627b8e2c93bb174c2e789dd15560f9c27494c68877040c303842b1a26121421d947d12b1344e27b83c900765604b1d8569087710ec28485031ec510ee71184fb1c3910ae4909519124255e420d85d50b9e036c30385d31a7e285c21d8f0d1a760ff408185d10f66543427486130cf6344c7878daf1e66010c1ef88f3120e10acb2984491d621a347c34d138baa173c50b85d31a7e181c08180db124210ec7868d3b0a0a4c54689947d1b654c562ea85cf01b6181c49085d31a7e285c21d8f0d1a76040c2848505262a38b4b1d53158baa173c50b85d31a7e181c06d892108763c34abc841b07fa4b8ca3e8dc71c2238542258e7b00864c541ef55798baa173c06d86071242174c69f8a1708763c3469d81031f0214142848f8f28fa38aaa86c57f036e14d420d8f8109f63daa786c3fd09be0efc4c383ed08361ecc7c08f6b0aee575428f8e2a887717542e78a170ba634fc49083fd0c0e036c21d8d3b09be0efc4c383ef07da106c3d98f811ed65754715947d0af601ec0a6c14d004510ee2ea85cf142e174c69f89210c0e036c08184851e1a3e0421084fb07de0fb421d8f6a9e1b13dc2ea85cf142e174c69f89210c0e040ca8695191e1a10eaa8cc5d30b9e1754a278d3eaa1b248420d85d50b9e174cb1f8d3e887713ac27485690c2610ec011803b2b0258ea4c3c4df214e558429a88090eda06dc9808613087615fa490c5d50b9e248467789871e333c641ff840d1b3d3c6678784031b5d261e2e785d5124233bc78c80db0c62261a78cc9211e320fdaa63c4a708f6120421a81bf29431cc430949219242528430384df07815286a5089209cdb06dc0df8e6d0afd5286303848526a65284408880b08e6563c29b54a1823e12149a983f10c0e14dc40487692756226c9d9c4350c2600641e253ab837211d42bf46078baa17442e985cf090a181c6888d5b1a8a4d4cb278a9ca6a714d429981bf10221202721c5d10b9e174c6ad88112805374e992876526a5344624295b48c0f1214ada860699d71214a7a4a9d953a33f2303c5cf0ba2181c67e8ca18b9e174454e46078b9e174450e85d51a8a174c6ad84852c9e32846a984e30c0e11ec2408077015e0efc0114ca18b9e174424281031a5632846b384a5156132862ea85d10b9e35142e98d5b0d9a531c6b4872f19412a765588a7d893e34aa50ac47b08fa20440df853a94272aac508c4a51a45258e23d847d101654324acc5770af2202ca8c47b7941a277424f8a108f671ecc3db86129253010c45c89259b260f7a490c5d30b9e348c67c849f15551cee42386710c6212022f8c81108e614ea257c62f0ed2184a107c45308ae0f2401b8dec81b7040c06d86e30baa174c2e7820f0e7617c422985a91ec6102c3bd8505095e59ec2a8490599ce154239dc20f1252036c37181030baa173c482873b1ec63ccca3e8e230a0622e4496892b12422694257900908ae3bdc6f4818f1f3d1cee081873b0a1213eca3e8e1c8e77040c3bd80db0dc6185cb1e8941128e250c4958985134e22e4328865b0bfa08b4a3e873b1c3a0bc49f98e568be33dec7b3840b09f659aa107c10301b61b8c107840b0baa173c2f884af124a251cb2645f181b6115c22986e3041e102c48281030c2e17c46f68ddb0a2215a4a168c531b96374c16d960c8be3036c2298103041e1dec20586e30c2e00dc1e4958d1a21083e06d820f08a6115c7bd891f1bd1083e460820f1bd217c47bd891f8a224b8a2f8c10301b600dc37185d50b9e17c44ac8921095e1a961fe83c4841f23046d7810301b6185c20786a5041e3974492803d12ba17c47bd88378a220f222f8d5810315083e2ea85cf041d16ae73d815f121225742d5420f881e598206dc1030c2e24a44b1820f01b60f24a1692e31c5a00946e58de91b8e35ec178824b0ef6142441b805d00162d3206dc10309ee036c2c0947d0a2217c4b1e8941125622e46f18d11040659922f8c4f71bd2388c7b188b9126a344444894290406397225bc0af0045036e27b8103090a12dcb1e8941125622e450985251bc617c401d9397142a59cc53e83eb07ce0fa448f86130f664ea42bb80db00f6008a53eca7d276615dc2bc8809036e14da509c10309ee12dcb1e8941106656ec4a189a71296224432084850a32284c6f68dc71af6)))) (q (q (ReplayFast.packedGroup 6 0x67223bc8c511ae3ae223acca3016222b221dc59f03a254aa1f9c7650a650fbe3a1861287d30e9c36b881c838b3eb47de82db1f550596a2186fc82a318c41f940db9a22036a081c5b12655036e08185d50ba2173c6a285d31a7e036c3b294bf0baa173c08185d31a7e036c3b285d11a8a0714a0184eb02a200ec08641518b9e17540818d3b0ba6173c2ea81031a7e047c0e28b05025a04c464981df01e2333c0b28a9e81b7174c2e785d5020634fc06d815107d206dc3a687130e1e14da1f4c1030baa17442e78d45142e174c69f83e908760fb43d984750afe0fbc00a815101b653f4220447581b60544ad243ef8792054608185d50ba2173c6a28a170ba634fc1f4843b07da1ecc1f780db09be14741df814d8af605440a6443b8b9e040c2ea848719dd0fa62ea85cf02060fa478c8cee87d3173c08185d50ba634fc06d83e90e261c3c29943e98b9e040c2ea8a170ba634fc2e88d4501b60fa408f80610e990fa61df8986838b071430583e8838b07142ea85cf0206285c2e98d3f01b6184c389870f280507162e781030baa17446a281c50b7216dc06d84378c1e1d3a1f4c5d50b9e040c06d85d11a8a07142dc85b70e9d0c4e08f9466838b17542e78103142e174c69f85d11a8a0714999803707923c844c383ed0f65071606d930d0baa173c08185d11a8a05240ec8192834354543e8416b8fa253245e9410381b61214688810302d61c4c38781a1038a39b429b41c581b61c4c2e68e43086d068606d816b0e26040c2e68485086e11cc9a9416b890a040c189816b1a22068406d85cd0b9e071428e8a18838b129c1f494c70f66184c21a889b038a14ec40e431382d6040c68881a101b617442e784851aa6144c189935282d7040c68880db0ba217342e7848502d6287423a847707ce0fc42398cfd086e572c21d4477890a174468885cf02d6040c0d08d5301b6145c9a944759a22173c2e8816b143a040c06d848508ea285423d8713094d11d62e7816b1a221744081831387ce2a720b5c1031a22036c242816b12b2258c38984df0a5e0f9c1f8831309d2226a189c6d109cd05ae0818d110342036c2e685cf02d606e40e2847708ea545c27488090af6137c50c857282d710d40818d1101b6173c24284e502d6202c388848107ce1edc309416b890a040c2728d110342036c2e685cf02d60c4c1f3848116f2137c2ba8a190b4d0c4e2e680db020605ac24284e5276505ae389857b036e06ec2f89516820734440d080db0ba217342e985cf090a356c50d8d4f02d6040c6b287450f5e129ca8d84350c260c4c24086392b9a2072189c5cf0ba634440d08d4f01b6040c6b285d11ab605ac3d781b90a2e15ea081cd110ba6173c081816b034234442e785d31a9e17446ad80db090a11e45888a1b0d9a0c4c0a485a70f7e1d2c32e86fc8b4f1ecc30984350af911e63df816b1a22173c2e98157124211e41ca85d30b9e3be42d38d2288f3173c2e980db1a2217446ad87bf0d9a055c23c816b1436525c9cc84350ec61d2a0b5c1a11a22173c2e98d4f0ba2356c2da85b71aca2c440b589218706327a0b5c0db1a2206842e785d31a9e17446ad85b50b6e2c446918d650b021c8c40181a70ffa1f444e4887b02d62aaa23cc5d30b9e2c446b285d11ab617343879517193e4e641d08383072235e21f5c5b10bd9068624295b50341083e38887131e15068610781a10eea13dc3a880da841f173c2e983eb090a036c0d0877509ee083c23c8d230fca284c9868920942717442e785d307d6356c24280db03421dd427b820f08f216e458880f1193d248606d8e2f08ae56bc6e344798ba2173c2e98d5b0f5e286c27b85cd08f210d469189211622168c77c8a132b0a32f41bb8c9e942713dcad249218f5e05247df87132bca184c2538195036206cc5408480841f173c2e980db0fd21f9c69192e3041e573c7c94479ad8a1c4c4ac41a187d613dc06d8723100617442e681a703421ff42e985cf1a22356c50d8e7908f22c4464f80f112420dbc7e68d650f5e466c3a087e914fa5b14af284351aea284a53ec7af23361d043f4932b2d8a06ec21a8a13833620720b2c1a70ffa0c6c0b280bd1b05248668885d307d6173c23c8b11193e03c473c84f701b624847068a1328aa03749708aab1b3602f46ea4a138ba2173c2e98d5b195e4bdc76082b9197a27760a987bb06d124a61a183b292430e0c1be8d6519ae1d0497683b288f313dc1f58d110b9e174c2e680db0ba2356c50d8e7903b211e43a787110b9e174c68883eb1cf2036c27b85cd0ba2356c50d81d908f224843a7871528aa32bc64f96671a4610d40cd89291ac21b34a8b9399198e35da494c5d30b9e1294555492181b6181e389874e88f305243d7919b19e23efc2dc84352bca066c0ca8193103a1f9c9de43eb890a0fac0d881bf08f2181c99285d10b9e2ac46b486d514fa33f236ac76527f1181e23c83eb037e13dc06d85d10b9e1dd430386d519fa53449fc46d588f23284303cceb07d511e61f581b1090a4c941f5847909d21d940e285cd01b6545c27b874d01b515ce24294c68a77202429793aa89d307140df85cd090a207427483f107ce173c3db87b289d314ec2b9847a88f30fac0df881108f214e2273c3c70032184a272c6d507e212021f5c0db07d6139440884e70e26500a273c8110da213dca4f83e7078e) (q (ReplayFast.packedGroup 6 0x379c1058ef5031e0d2a0fcc1e71f0a236472d802f0f8e1cdc1d183a7045e33d4443888f113a216c4c38eaf2ba6598c79841e783ce236472d41e784163bd41d183a116860e9c7c4837303ce313c750963883cf082c77a83a30742079c7bc87eb071d079e7c483730c3e3a84757873703ce0e8c0d983a50b0217bc4b18bbd175a27cc5d5858504d608341038bbb03f254e444394db1d91258e1d38b8e8f8f082c77a83a30742589a3abc3a3074e1a0433f8eaf2ba63cc21b9c3a3074a258a1a5c3a10746082c1c68ef4841706cc0dd836f06e6082c1a581952b5e06421a5d63304160dcc71082d51c923b22105c3731c420e8c1d283a71f120bbc46c8e5b0062187c3ab961b110e2234448899713be3e143e390091906281c63f8c551ec256b476480cd0e120d2c10549df86e638847c482ef11b2396c018861f0eae2784b0d888f27ee0e8c1d092e313be1f247bc85111ec24d041c0837b1901277eaef8eaf0e6e0e9cb10475791b2396c1b98e211f120bbc1b7880f0f7e1fc43ab92e313be14447b04757901e0dbc3f787f10f7e236472d83731c423e2417783a3036606ec6f3819102ba2b843ab8f612b5a144476495b306963aba4f0c3731c420dbc1d181b303760e845718de686e751f41d183a52a623b249868f8905ae0dbc40781b303760e847bc87f10f92320c646834b06e63abc5738cb7032d082e1058eae93bf1c1c281861f00621cf45a2961a930f0a1c7c8496385e20b6c71095311d91256615c91e2924325cca8b48df8bb6539a46dc59b28a10d46134835091971c1c0678e96918b14741e448bd819e3ffc17585f9197521aeabf93e890d3128c66e46458c161d3a087c379021d09ee13d80750c890aee06a82ba90cb035480248538d16110a420c6650c251ace3db86b2906b20d4863929b08a2432a41ad2b921b2112c95245678916159a3dbc6090ce51c3630886b28ddb182433845678c96159a36ecf6d19460c5a36bc3a70d9e207235ec66b06761e72311c631083619da2f8d4430df1173641a82108b6f18749b78cf48a774f7444744e58056015a214cbc917c20c9460842cb8c4e19520d4c4690881067e2a788290c9e0c9c1039381281226bc0cf96a4827f36d409f8e630b9a134c01484e50352023c00185b70596121440b85d90bba1bf4375825101862a844ef89e100b62acc42488511062262421480870a763ce22e6c2cb090a205c2e68d57057a37bc7ca84570df602fc3748a988b9b3ce409f8e630406157c78a82cb08c217746f7844b161e36d22dbc13f1cc615ce1fe84eb807a0f12165c2cb1ea9111637a86ba859704fc731803d038606d41e2841f05950d4e05d86ec827f111404786191a6604fc1fe84eb06a61bac7aa435386a63baa09fd333027d157e2ed85dd08360542222c13f28f63d541a98d571e72070c0da933325c6106c78a8f7d08c211142948e551ed111162eb85db0bba34fc68484a11a810d4e09f85db06a6187430f86191f2a3e6404793330dea267420d866d1b6a3d547b48f7d1e2a0914061852914690d4e36d813f06a61114275808f28f63d546da802b09ca07ec447884f0186016a275c0030caa26244488e9f1b69111609f826d87fa4cca09fcdb51bde04fc7cc861f04da13ac79c8245005e07ec447885b110e111475a81e50bb2177415e843d107a10fc7ca867b1ed200549f083bd078a3d54441841f0006023a29dc2bd1f2913ae09f8f990c3e37bc12280670776139401781e503f6221c4478831109e06a471480bb00b611de1fe9396827f37bc01781e50bae177412280bb027e3c541dc96b7011e11dc79c806709d602342258f55083e1312275c4e510a62154418884b0352016c71483fd09cf00eca80447789ca17642ee844508ee3ad4aee861d04e23e5209fc24509ca00bc2ed85dd28b23a642738f39088a3ad4143813e89cf019c1dd85dd0bb6516474c80bb048a139401781e5133a3da4275808d10a6215442d889d1062212c44795350352035402d88211d6a38a40458ecd07fa3e5434685230c621c5427344eb8896157c20c8f5489cb176c2ee8041008637ca23bc02f0bb2177415e843d107a10fc7ca86091ed20054031801b0c3a115c9eb83bd08ee3d5478a88f9078a107c7be808f08f314a462d447783ca224400881fb0352035411982491c523b3474c8d7f1dc10d4e1228db485e7187c6d88b6e8353033c06681a884db1c2438381a99d9a21947b441a7819e140c0d2c70709b504fe032813f0bee17d40ced30904d904fe0fd8111110e17ec44e826c827b18641258e9f29ba5942088d61f03f5043e19082b90eb61e9c40f872b1cde11dc0ce88bd135e27044df8e7505e659043c287d10f9e00c40f285070c2a160408788db1f960d4c1a881a50346069c09e813f0d023d6446f88cb119e1b7431181110c9e092c11a80f510ce21ac434898f12861aa42cd85530352220c418870d0a5221020d4c9ff1c82279c50495031415044601881fb111e4fdc07a410f8e561e9c40f82b9064211dc4e087cf0d361f442c0875b135e1e1430a8641117a39d4b2082f3006203b4737819d137e0be43ba88c905fa3d6411a8627021e06a408888df0d7a1b74272847909d213ac19f935689d7337c34d86f889d30784096447988f239041a3943689cb141c2cf854f01ea31d432a44798df22e220cec3210572) (ReplayFast.packedGroup 6 0x45cc28e8a13244d28663e391fd034a116422887570f8e28744de8a18943b182450d8419078a004c1fb846924111f1e1ee81a50c121d5c27b845108b21f1c50583c50026181450d83f708d2482c28e920e8c0b033c1de802d0086101c3024a0b819e0ef427b802d07fa106450d80430c0b14a450586050bfa0f8c47c887110a2004407a808300b1286e8ff851d24051f1e1ee80cf034a1d5c27b802d08a21c1c5038a1911b21f1a505c0cf005a010c29484d9141624d23e3d16d22d61a5c8b181e900ca1f1a50cc609083213ac1e2916d13ff004c9a449f387ba0694308860f0eae13dc016845708a2116434d9215240a484428e8697019e486490991d92792186c3838065140e45bc27587c723f2106c90b877b11960ba49f991e704aa4d5437f91bf13cf02ec372828714d11f1e1de80430a52004449a84d887bb115c80a875708b2069480d85110a3a19ec27b8451202e404c80f9019077a033c02386970c361c1c1e2930b2002107c80881e9203a14a43128d1c834b1d5c22c81a507ba406c288901687bb11642288457034a27cc3ab802d0f8e1474288921b240e4884220846923f6279c275803d083e0f7490f49e7834a1d5c3e3851124361164228845713e6481c220846923f6101c28e92210c3615c44f347c788b2114422b81a513e61d5c27b920b243a110428b89ff08d2186c91191ff080e010c3e39175124b0bc4b3c9043111e02249fb80f68f8f00b42adc4eb007a107c26dd22907bb2dd49a841a58eae13dc22b845108b2033c0d2920b242a110c220855b08be11a480d91ff244606a602184070a5224920d2c0cf0eae13dc22b84510a3a06a41fe81a5202a107c20c901f2032404c80e90110e0e1104312852908be0f7426c41a583520ff43ab851d019e13dc016845708a21f1c50c81a5240a287490c41a583520ff43ab851d019e13dc22b845108b229f40218a1b0e0e136c90489e108861104312855b08be0f846c981a489b7033c29484db09b2364c62d4a7d835210643ab84f70a3a1f1c50c83fd019e00b422891f724062876221855b034a24d49f9887110a208b4b244a1988ae114450c8a1d22dd1f1e0d483fd0eae147406784f701da115c3e39039137a48b420f8e8883531d5c28e80cf09ee03b422b84eb035245bcb6a903883531d5c27b851d09d60f140238a1908a228744de920f0352480a50ed16d035245aa50cc0cf08a2010c50d8a1322da28648b94a1b8086483c9138a198886110429484070ab6117c492c92509ad279e4f391709427033c1de802d03ca0bc4b3c8fd32bf2221a1eec3dd12591d5e5078756940f0bc481c49ffa41e3e3491549e7a2ea3e348b649df88ae45bc9099211242e13f43e34757940e279c3ab942d08ae27fc1e083fd13be45bc908861d019e26f43e38fff2072486490b91ed05ca53e48f349df93ce27fc1e083fd140e277c3ab942d01da107c20c8a13243e45dc067861d1ffe40e48f9815b1d05284e0168a1722e6486c50991fc942f00b43e3916b22e2010c2948c5b019e23e4505c87110a203d4044805893ff281c4ef8757285a115c22884f1269a149c4ff4a0793be1d5c22b84592446282c90e84f10a4e281a50ac41f0781282e90a8a070a520f04504c41923fd279e4ef845108b2279c5048757285a00b422b91732426486c0f283bd019e0f044f084191d3e282c8fe4a1383ca3a7c1de80cf1417010c0fc8887010a20c2504d209269a488a4f3c9df0eae50b4016845708a2116427e89e709e2149c503934d13ff48148b683c1083e106490689ff23ed281ea16921522ea0f0420f8419245247fc4ffd3f518b5279ea16845722e248441e083fd083e106490f91fb1d3e092caec49df8eae50b422b845108b2183c1e483c1002a279c4ef850909fa27cc20c8a07083e110c4ff92290ad2487a503d2070e26483a4ffc60f0882110c22f89ff0e2615a491549ffa2e247ec9fa965a93e748549028f8d2421279e22b845113c2484c20c91fd22e6482422093f508be596a4f0d213083e48924efc3c9002a0f0430787010eae50b4076845708a211644ef89e10c3a136c90a9217240a3e3490880cf137a3ffc90c813129f247b226dc3fd083e1064914920d24023e3422084430086487c22f855b019e14a449284da93c345dc20f916e93bf1d5c1e083fd079200543078701285a115c22884590f8e45d48b6916f088610642ad916b13be3e348b849df819e136c6c984788f8f18540168e9f0496223c2b793f7109e022402e800b01e91d5ea1680ed08ae114422c83c107fa1d5c7ef901b202a404c20f8419203a404480c862513be231400a80170f8e405c067852913c21c0430784d9088224b422f83dd91e20f724f0c4592036187422890130f8e405c0678fff02b6403a4efcfdf0c3a240c80f935f0ef6223444489971302258e9bd873e8eaf406c8098757118a005c80c84fd202e1f1e389934c8eaf407c28490188d530b6c17682f122110dce1b982d905d647d21b9d13105a6446a1a5c215052909ae3b394e4841b0cfc1d9420b87061cac3eb41f984965ada0f3c3a70366206439b81e71f0a1d5c46c8e5b0c3a07e46f38cb71d5e082c7bc820d0bde3dfc5b286f9050e1b949898c730d52166c353420d84163de40f38f8511b2396c0fc8de7196e3abc39b947b1e9a114c30e822f050e1ba4b56420b83f2))) (q (ReplayFast.packedGroup 6 0x3376378951696ff511c5bf4ccf895a12845244cc78f6a1ee482b4b5185b62d421ffc3ff080e103494343ffa09e0ffc81f4c59a16a49940af9124854307442ce84a30112316214cc299054115e62bf85790f5e172a45ec15d117913463af84d0998719ac3cc437586ea5104a2947a98736209c3d44cbd8e5e32823d4c6bf0f51134626896d8864f193c1938ab699770c6c1db4caf87fa1332650c1d70656383a649d0e722020b6c8824b6986fe0cac47642f5863e0bd2385c5570a5203543858b6909b132361a28130990714a48934c81884a4fb263fc1cf027605a2469c7a5104a1f4245ac1bd1039225645a88d30661084e17d82bb116a22541094c77828e0d9242fc16d039a217a63ac1e50c3a19fcaba81fe98e70bb4175914c98cb00ac30e936f03f5315637a86b68d7b1d9c35e49f9a2ba08bc4fc496b90121e6a109c62b04251aa640487ee86e71aa41b9490f861608a21c5c1db07160ec2421c84321bd06b61c381ad2845228e4878911122625ac4518464989f1b3423d4b8981624c725c3c2ed22e52de6891912b0aba449a5b7c60b0cba17c25b2c669299d2d0e19e948a961f2cb48e88b3e96170764a7d4ae7948e0a945ef4ae395920a9450f42d585aa0bb41b942d585aa43e416b90e885ab0b54177917a95c31f7c40e4361acba0d849f84ab38a9e0cacae14aa18fc257d20cfc75b033d0dd61ba9596882f153c3278416953b16142ce859516152a0e2cf81d128a129f62b587bc84bf167cb4f838104be2392534c6870d1220724efc9df076928765d78a3f054a2c9a50dd14d21e60b6c8894a1985ce0b7c93a4a17a816184c346829294271d9cac14127824e282e074933c89e71c4c27948a9815622a2504c7410c2527fe5f79491188927cea91883e93cf152c29e8b8693c30a1c84a48bf8d1a22fa4e2c067011926f687a82d522ed0a664e282991379277e0d8829485330a6c14c8a82937b29a41528c6492c7149c26c4925803e1bf2465cb3117c20a9452443d990221bf2064c0c907b121be27e886e917f361413e8075052922a621c889a913f1b345d4488583a216242f348818c661a723e3c68d1c791d5e1938c768d3f0754b76469d823a5a2a302c01f0df1049e3b881268b9b0ff42b845c98176017a1eec04107b9156e2e48c5a89b713f4302446986723b9a1eec23d00b90ef6b758a4686a7227c45482b08227009c1a940d7a0fe21e421f40b99ada578a05ac60b0ce101a6114941900920a4a016c069272e00b403480b509d60ef48749113080e091423440b5a72e3f12034c02d08ae11641ee802d08a21164034920b28fa4432034c41f07fa0ef4016845909b6445c88a8fc5222618540349111001e11e488d88c5007a4fd48744069877a010c013802d08b244547058e090772133c2888569285a41fc874910103ca019434081f929524fd441880b9016a01a462d811301ae220226dc41f07fa0ef422c930d007651f491592292446186c00788bf243911a601795d919e9003e294862507721dec27d87070f8e003c00583e311ea20cc478899712fe221434e8734877b00b422b845108b20ef42348419221651f48ff446988ae116401683dda42a51f488743bd877a0f7403b9215034a443a1eed10b034a47fa1ded20b221a069628f937280ef11a41e28013002a3b0c1fb402d88ae069400a83dd005a0f1403b9217083647e203bc41f08324802016c45908a2115c3ab81a5002a0f7426d80cf077a133c03184f7005a18542ad83fd00ee10648088a1b23ee47f450b877b00fa232c8eb82e903d24fcc8f2822d04aa46f43138041050e173203bc55b07fa1854320845908a2115c3ab81a5002a0f7426d84cf09ee00b434d9215240a147403e80772432484c8ec90150ef6277c46582e927e6479c12a86ff237e0a3c4f3455ba68e069226dc3c509b61444504921489b747ec20c921087bb069400a875709ee00b422b845107ba14442ad84db124a13ac34f896306a6405a4b1c62507fa186c1dc8063019e1c1c3e3920900fa40648ed804303d2330a3e3c7070c4a186c294877b09b224b44958981134a4df234fc7c713c2181480e841f2029136e2ad875707ba14440d2801509ee115c0f282f12cf2136c443888d132e1a7c4de87c68d3f0ee431284050d3e486a492c75707ba144427b917122e618147ef44db8ab61d5c1ee85110772069400a84f708ae07941789679110e2234444892b132e260426d87c7019e1c1c509869f07b613623e3d211261e487a26dc61b0772189434f84db24351a7e30d87070d3e2dba2adc75707ba144428e84f7244e4884302901e87bb069400a875708ae116490a83dd2456145c1e2901b2446282c90e43dd88b20f7480d44db8ef6258a1eec4590eae13dc02183dd22ea488c203892487bb116422b9215034a005401684eb083e136c91141a58eae13dc016845708a211640d2860907ba1f1c288851724164854915922313fe47fc0218407124a156c8ba49258c3624923e3c1a50c1211444f987c7240e28648fd89ff883227fc9854a1987ba27cc3e3875708b2487490d851d2442186c2038a1909d615c48b84a1993e61f1c1ee802d083e0d4c90f47c787ba069433d8757005a115c2288459077a033c3e38a190086287427589e12446482430a86250a3a1a5c91391db0e0e07a4032941a943b1d5c27b84592446) (q (ReplayFast.packedGroup 6 0x101c22340038eba000ca3e813e8b07279c5c5455f84ea0daa2aec2bd16e6155a179c02b04920bca27ac7bf0e69134e12b820089870bec15d44478a520af46c98b5e885f091463244138c6619d215ec529271d09be30f82db1d01071e2a38d4e8387075c2a287590d1d06f654d8587152906d6ab884128007000c2ec81b5013a06f20dac1b50eba041c00181bd180e000c2ec8583181506f62eb8c0c836b000c56640a581362c0c2c38afc813716242cf8d2e8117022c2cc8d1681172bf42c18af8801f183c35b40038136022c00780030bae176c2ee855f1e06029420f8f2b1e6a17844858e1711823cbc2948d3f09163582052c09b001e000c2eb85dd0369026e223844f038e022c20f80a4811f00dc6aa408b801e022c2278447011e000c0de809b1dd6378401b808f1b52355475682871dfa225c45089b4837b0f2c00185d70bba1d749cb84c90841003e2ec85dd057a003c21e408b8006175c2ee808b036b130c795933308aa3772045c08b00063694795808f0bae176c2ee84210796516404d824111ee242c269826081173bac001c26f102e1bf413781bd0bba1764045843d0db6070c2eb81b5098a36941fe80031a863772001c08f04a2000c2ee85d9087a080c728861900563dca137c1bd0bba1764045843d04de175c2ed8da5266651ec33686691e563cd49e380c31ca2091466f426f907a377437a84551e5506f60de844f088e071e2eb85dd266613146f041bd8bba1764045843d037a205c6fb841f0df106f622786db014a1bd40de808f038e080c137824704a2362a137c08f07fa205c409826f0136081420c863e84df182c04780030776206c40b880d10260f2c31f8e8d1bfe19544bf889d085e362c6e2803703ca35546c8868500d6220c137870906921d746c08d96885f023c0018dff0caa2624448897f1066023c2178e9f1cbd10be04784790eba10bc7bb8e590ef604f20e3c08f00060ff440d8817101a204c6be841904a237ac31f8dd91d1a37ec30b865512fe20cc23c89d71bc906f605286f513b6022c4b983fd038606d4096813301da071c406881311821c8430940a5889e111c0e18de1014a4b8a045c8170bb61764304860f0c2222eca2e808b037a111c2278de10dfa157c7838f512c3a157427a8f4a837b22ec345808b1e5611546af8ddc814b3b8c04c408b91761a2c304860f0c2251742eb86f5014a022c0de8c3d0eba06244b98ef11e8e1f246214c3d8bb2166c2c28c3c933b004cb0b4993808636e20dec6090c22183c45d945d0d161bd40528099011716042eb81b5037a17646ee808b01da057c0c98b1d15ad029645d86f5011e1824308860f28ba16042eb81b5037a204c2ec85dd089e357c26284191bb237ac2ae8de5133a264c6fd95c903261dec052455d8bae176c2ec855c9abf02640e18ee325c515762ae85291abe166c6ad4dff8c2e186473948bb801e20f445d8df79bee114c2268f2a9bef3d0c2238f5c91771844307947b0be120f641e8df7089e3d0a41ec459089a3772007c6090bb2177441e93c5087e005400d83c511764f5c1fe8dff1d86114c22c8dd91bf637846f2861b083e023c0078dea9d8716046fb84551eba107c04580ed0a4908fe2a59032846308c411f4ec1a81654925d2c75f2db12e6e5d282f117353ae62cd8ce49b7314a40678553128220cc4958db89d6b02ac057954491b7075446d4eaf897e04d2755c6cd097a52ca750c2f1220d39e62568e0e9a3b164c73c49f789be14d24edc9f11a3a27dc4ed4d1da9563472547c2e71781013e0278a8e8cc7198c3094e998286064a74bc07d0d2e09fa37bc80b198e1bda746c97328493a268c882dd22d1351e0ea8d469cf304eca3a96912d4139d6345863108360f14009801507ee0fe42218473095e1ecc40e4e6f806e39b620d83c48a7702ec015853b104139960398e63806e025a000c001001603e21a9c3531f21396eafd83e09cab20443cc499f83ca267a729c5af0bde06bcaa14e498e26145c2784ccd8c6607bc99a9517264d196e37580c300be21444c486598cb617d432c4a818052017231ac635150122663158045050e0f9444c80d28d1f0cac66695a081af20fc06b868f2a95391683690889b434cd434a83ee96a300c43848b5087234cac1c8423f8e6e399411f8e44916b202c37e41bb837622d21bac82506e91f5e1c087d69903163c64043278eb60c9a16ac36f05a92a263d78da0890f121c54444cb815a132a721cfa712b12a164178a8492df00bc4b746d78bae1b5a714c4bf1fe122a63b091e8855f01c415746d18da222a203bc41900ed388601e83c69c33036c70c4da781b6369a706c0db1ead382606d8f529c03036c7464df381b63b1a6f7c0db1db5379e06d8eaa9bbf036c7294dd581b6377a6dac0db1eb536c606d8f289aff036c7a44d7981b63d7a6bbc0db1e0935d606d8f4e9acf0a144f89456869f0c841a7487d86f621f266cc82519b129fe1958a7e908b092c4224d57904655ca6a9c4091fe52dde2d18b769a8b19ac7004d4190564a5269dc879279527de14f89f692b3276c4f8829f1fce08344fb437186e20c744ac4d3381b63bca68ecfe713e1344e08f80609a23152cb6747338e660e324f8c9f1003e5672679d279231a0b6c8f848d38f5e1fc23ebc59311a51f563eb87f70fa933ae414938099bf28ec51a8545146d) (ReplayFast.packedGroup 6 0x2f421fdc01307f53f4eac294351fa52ee6102822512e71cdc4b94611977a18445dc510b8a96308e2a28c22a2132f7cae18bfc98eb0eec63a510787de0f02880c1071c5943a684f8224a05f0da4139902e82970dac0a58b7b06cd2a760458d2b1a32163457f408b953a022a271c01b07f50e4e68b94a082430484271407f80fe050c0a7839296b70e8c0e4475796b61d5a873c02b2b0d437e22490c89d0309047404123874a184c77a8a950245436627d813e8eaf44645e0832f0ead431e3178772a16b554413e421d843a427e35893b71f3142263f09298a0db2824a0f5057840a1cdc1158aa11ce5410e0df86af052940fea3d86faa07319743c988f7127e0e3a03cc0792aad40ce054951c9fe709740ef83a127464fec7f9501b8fda0e5a80bd4a72659404e9cd83c0a01f19b4802d397026137ee7f9825c8d670a9c1d086b289c7138c29a46b39bf61aca3dac2450472457a331c7b90f6a198a6fdcdfb0ce5400657e93ae9fff0cdc33b8dfb0d711ef661e87bc9a6f1f74539436d9a6e0db27f9c63317051a4e1ab93930d261a627f8ca690d6d3f9e408879a9e871ed43dc88409417282c9a74ce1912e338213dcf4304f53f7e3b187968ed31da440d4fdd81c22dea7e9c7bb2d053f3666e874e8d6b579c35a4fcb92421d2a7e2c18902611da631a83f90ed251727dfd30704c113c661e84f09f6f23641334b7f80060fe22c1cb7f0b053ece6c582229f5b25cc5c14fab8fc6206a7d4d5c703625c4c3048b829f4f1ac43f08f999dea206a18ac80906b60c527cac3a705220a4c0248f729f2301241144f89a30e459c16e90ea9f0b55140964f7f850a27c41d3881b052a3bd431d82289efb2c0c7fe4f798d9e0a144f883a70ec6206a7bbc0a105413dce4b982289ee30c2c40d4ce18f6a184a46fc8df2cf9329e6538ce096fb1d6c50dc3211f511c2650d870916fa46ca554c13b1551351e0ea8d470ffe03ea7b4c35f071d2fd65fa8fb69e933d244814f658d9e0a144f883a71d8d3d8626086fc9ebf06fc0d881329ebb077c58e4f5b806a35527acd0a90ef642b27abd025249a102491b4ef58ede1dac309435d850a27c41d3827306ba3bd27aad3c1094659c27a9c79110353d469c9963e9e9f10442028fb29e9b22fc1484f4b8d1a184a0e2c0bf01860712538d3c114e13d2605d8e449e8f0d7403c8d849e870d740e44f39987a184a79ac7e1103508361068c849e6355941484f2fa6061fca78cca690d711df678c877d24fa1dfc939477d8efa1e0493a4f2b90321be2794d3b50d711e663b187989e3348d4919877b24613c565348ae10d713c2e1dc83bb24b93c1e72a959a921f18ec4874f05a9be3232781d4df02613be61028737152a0c3c53486128b8b15e42e24ef5a5fe07220c2c1b9036206520bcc18502f20722779c25928793bc643c84c89dd74edc46f4ee19cb21ae276dc1d926213b3691a82f122393b2606e8b7a9cb333743ec8e589b8b37149344ec78ec623da762c48309913b0e3678ead9e7e398a746d5f10cda5aea744c60b02c93a060208627283939fe17491909cfb592c37e4e75931a19c2739c9730455397e3369332812f230c04b4e5992e6184a728c7630f39068609d87a50341181e28b86069c2f4edc3f64ca78642329a703d62b17562ebc6ffc325178137ee3f08afc9bef204437d4deb8cfe57fa516cabd14ca151c5164de1803e0a5437d96ba879f187c01883ce96af2d5c2fb8de09bcb187430f915496af02fc0178b571389378605f80672c0227126eed3010a69271601789c49bb32dcc2a8416f8cfe05ba6e2c2f122493706178927496f72a5416349af8f5e055249fc3a3198e206a49cd3bf292e4f32467c3a115f91c2650d82f105b2489a361cec518022fe42a28bfc8d83053c323c14b0045123e3cd8761058d0d36247849309522dea17fc517078107ae3ba95410a96165c96740d18eb220aca618aa9295e0c9408b86c30d8224fc49c88cf11d626bc17f8bd301ce1e2c38480d1069a191c0f54db9874a04740e44da98cd651aa1b9c3731d1243b26d2c273029e53341494da1851607226cbc245048e41a26c9c357277d36462d785ee955317541ce8547022e2aa4a57412f823e04ba261c2d10985362e026804903910f4628a83d09afb185c9824d5f85ba381a6a8cb1d02e207226a7c07903911a4e220843f0d2615ea463c9c3118d013e28e8a148007000c0274ccd8006333231ac0030c69350e0018e7499bb000c66e4d2f80063682159c003056529a60018a689617000c5854ae180062b8213dc00304f50fa600183e881c7000c0714d178006542a64fc0031cf929ce0018a729933000ca2d4c978006558a461c003118530f600195369707000c6e04b5f8006427a58ec0031ee12c0e0018e7e95fb000c7b24af980063f7254dc0032b7d2a5600194e093cf000ca7149d780064e32049c0030125273600189cc92e7000ca12490b80064f5247bc00327b122ee00193349143000c9a2489780064e7a41ec00326452076001932081b3000c06c481b800620720e4c0030391160e2c18b82902f000ca9b942690271ba421740a5963a0292406c38119c91f262a18d508ebb22244c096028e43152c2a08c9e8c7f32642a28c968c2315145e045dd8c161d322edc24500b917666b682bc8baf00ac020823300b9056612c8158827f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bbc3098c3d191d14e608f82439bee14e497d91fe846f107476241eb864a2c22092cb4103d62cd2091c1310e7e090c0928237026208047ed81ef0c661a7409981b114be18b433a8b7f28fe01a48e0812296ff1a345bf4a5f8486297c5c6c1ed054d297e09882011fb618cc34e8133036207bc1218b8d28fe0894a2a87670f36361c38a8a5f127d2e3600f8125048604c41008fdb0c661a7409981b1046e07bc37d8b8d199a01443cd87612862120c2624b8daa4e47cca2a896b198e361a5bfc65d0ec61e3c3cd4b598c622dfa121c131222604940988201288a3f6a092c125222604c2092c13104020494121476ba21e3fec5d741259fea2e347fa82a7003e1dac6b78d2f0c661a7409981d9046e55740d881311fea40bc092915928fa1bd43198201046e50640348a17107e24845e8861122ba3f1c5ac82452042115483d502f9a5e1dac7fa902f22b3087caf8502f9a5e506477cc41f27091dae7fa876b171b19a4153476b8ed63fd4153476b9a5e5294a9386330d3a04cc0ec81b127f607bc09882011fea1b3c149876b0836107c01d8f6d221a4cbc8ac902f0c222f747fd8b8c8ed71b3c31981ef142e3be43b594aca2b344341cb4d2f826208047ed478f9a5e1e3a14bc277052d3fd60988ff5222708041274ff583be04cc08d93a302620804a938fda8c7f18fc5e04f3992425532092c1251e7245f2121d113048609348894fdba2b23fd47ed521795fa184a8cacfeb081246525accb59249501a631980689e731b3c4ed8f390d9e1a243468a690ee23e5290ac01b02aa362a39fd4df049d1ce639f85f90e7142be2518b309eb33d64857520da49e0b6c8bf4fc79fc240b416d82f1201a3b247e3520b84ea0b22904c7e90c0d1e3e3c788f712421d3a903c51d0781462608a917da67a4bec29985350c765a2a121c2431fd5049636e8223194608940928730a2cb18c433a4ecd81ca0daa50cca1923160b8c8d94dc59d9a45f2176d18124620bb492b4cc581c20b2257bcb7b272603742924647894e11ea1b3c36706d209cc3234ae995ee33141c18ae89927324c8b282d905e2477257bc37f06fa2bda631c2ed18c531be6e2918896ef12946374b0d96ee2c32902d06f0896448a1b9c2d506e53a2688b918e971741fc23f4a01836e3a224f8c7b30af50a764f889ed053a2802070c0e1171547fe153932d2be13c864048f20a3331d9c3cb5165a33245928fdc2d905e2470a8cfc745142d3e365978c010c962ffa21ec60f087934c67c6860f26992d6e07280e116b60b12687c7e70765325669893c11532125c6874a71992a467c53851f78c3259d28f9cb5f1ee547b63db86b6a3830e943b38a68a117422c01691c0a3d306c42414f99874a3e628f2d265219a057489e5147a1aa05748a351e390f2504c5c44d31952e343424c8d30a3b7303c6678c0ca3b341fc4ee95d2a3af292459882a9181d2c7e3058672960f263433a4a27960e289c24b8b1ea3a3502c14a51bd994618f469d5117a37a0bac1699116a37b47cc16c912ca35f32e4433519b8c32091ca9651918f2229a41f74e89835e06425abc44b16ad18363068e8885e70b9c1795031880e578a32dc2510cb5285e4ed8a169933076464c40fd848a03f27eec68b20613d963588f649f5307047ee428b85163ea204dc59d013545deace9524a2eb5264a464b6193b64d5211bc23716c13fb638e8fec9b4b02a46d244cb8236132a8b9c6b113b6184a4b9c20512e5105e4148416a2e3209cab74c97874e325a07ec02b01f90d3e1bb834e84bf074412f48bd806222f2105c81f0415178e1bc85e294b7076452d4be597ca2cd41528a4ca2df4924854844b247d45b69a782212975447e17582ed223d45766088c0d0a8a3022235c2ed05ae45d215dc28308d60aea810d025048a45fa091c6ef0c66048a0b5c81f02d53666813923924aa42a408992529ab31d6c3474b8da2fa09148104b8b81ca072211bc2370e6d2d8639b82391b312beeb3694e926b9071e0e38d58829f00840a78afa8727047ca77881507252d66855844b24812d565ac8b8d16aa2e2c0878b6086a70a1c1a94e959d2a44a48c582d923dd41b640f872b0f093cae3078695218e206a783cee704c1323e8ae9402990b4b348d7928d03f241625b7cb6f0df21b2483647c98a92153c3e44ae595ca32141c08c8e9dd72f7c600832b176139561bf8b408f333baca2e41878cd639540c38f070f320992783c1871e563c1a72ac6fd1caa1bfa783d58b16de3c1c4e68a088f33081439b86b11cb21e6272ac6cb1caa53cc3f38958a2d737340b2421d840a1cdc0f7821c91bf237c40d5169a652242a8b3ccf11871334e395854f19a62da2886c3a5213e1bea5e1cbc3221a2eba295cc410a562fc28b1c763290d45667fa8fe1047245628afc6cf24893fd6117824504863fd28aec80911bd44663b18fdf0fb2206a7fdc32d221e2fba7f6c35b05891ed63da8ffb045e3fb288ad6e917e1441e883941ea227409c122918085fb1d6c46489b305fa0b5c3c3423f90521cbc4cc823ea22324843a6510f86520cbc5e0510d87022b0a885c80b0fe531264158825189140c635c83c50f5e00544294c4186fe0df456e4c35a06249cc20792629847308c61a8c410a8230c261ad10b0a7a30d2611cc2b1846309a824cdb92cb20c42399c733072d2f468248bef0646) (ReplayFast.packedGroup 6 0xc1c1ad881a9a030e8c1614cf38c7253c2147c28f1dcd33b612c841299b709841a349f593ea02b405883f499ab010c58a953d096317d4abe884880bf017cb1484b0895f12bca774ca59a6a16446b54b93847208bc7f441638f2a2e4a0b0c16102c641c2539c7d914e5014e029802294c7299c55e854b14c52a2e044834e8943329468084a509422a2a199c3331e0d331686680bb209d33063f2942e996f07847c24541957a29942a08a62996721e483f8b88996302bc1154cad8606578254ed1bd1a765cb22c5c115267a3b9a045c08b0b162a72234c46904c1325677a8318844f11f423d80af044d0a3e43c88ad16c24e1c14744b7992a3d5425b4191837206c40c84ca7840a1cda5bbc01d2c850d8e1488b61051e20444058d6701ba400a182cd67052506ee182830706c606ec0e442239946088c922804909052a7e0558482896f2ddc54f848b2ce102ae05584b6968b2d1439c4ca59d664bac6764a238582512224ac49514450c6618c834684e343dc1384ca18a9a14fc6b14c8f825a29f60c0817503911c6e3ef871b14f932263138110990f4edc3f8471daa6232ac38e8d4886c707241b18cc4961b0b141b94a9d81162c3454e4b8783b22e1a2c5ca9d0b16168c58c4c799012204446f4c6f99560b1c08c812c970f0664a0a8d80944b32ac7d4812c838f071c3fc446b99e60b4e23591b705a648aa16bca2518de0b5c5c34c6fa44e0b4c8d94a25a4ea47bc16d918a8933289c5128499160931a64048811102a237a5adcb5b058d071e3e481c698c74634876815f20f92c3e6378c6323520bbc878476b8ed62c3a62ec17d012d26be11289730f62081439b822504463ecc4b9801b003a26ba2bfc7b30afd2dfe1d083a72be12d565bf8b5506560c746564bd184c6048a5bfcb55194a0c8466a46d180363612176c2ed0da12d9e529808915ad2b965728bc119120c9463d478390524db4414878296ab2f04643832518f12d2e08f8d16963b4edc3f74ae999620c7466d4ae5994e0c741958cb285db4eb41764053a5fe014a543cef526c50bb612e82ec94ff01d46a7449b8936127c529427bae2609ea53bc8c32705297e06e8c9e877b0ef45f94a1b802e13c2368c2650245138e36884e29433276c7974a0b803e1bea4f5d3030fd9279e5438cc1053e31a248ed4430df522de5938e55165921f644d8647015e0fe23f9c9dd0b851e3e12e81228efb2ba45724745959202245224497981a301424b8a48806b00d4b4247218e8a184a0a8cb67053e2d2a025c04b02a118fe5e087210c7d1cfe45b81fa8c9b1f9435d4123824604c40f0947d0bdd15f600e921486d7193462242ed82464e549fd8f5f03c204cc6dc811b2a4e47fa0f5d43113ce504a092c4c10d75048e9fd813101da048cad581eb024a50342be873f12b20bb43be836a85db25643cf94052c9644645af868d25ee505c176436b957e2cec59681d7105e2564a02869b1682167c43e8e5116561a341b5473fa80a1e7c70187e7020e390c39f477d820e1cfe3cf84371ca115f60918b3f281a2cb459d8a290f1e2afc3be812314521e3c39f836f157e2cfca068b2d1676049409880ed27f62c9c1cb838d06561ec43f588ed11d221ec7128b390afa5614a4484df166e151481395c3017a42a23c7c123167e50345968b3b2b563d7c09893fb25e63b6c08387570b062cdc59a8b27204e1cbc0618ca08e7f048c59f940d165a2cec0f58131157e1cfc3becb350a961664a308b268e7f2c9c1be85230ef919d690691e6871700ec58e41258cea049415342ed965a2ca459383711655049639f838b0262041c979812305da06341c281ed0ea22d540928b3e85db1cfc1c581310402041c7af95ab27f63b6c09189290ea2160c5938a1905d91cfe3c781ed0e7d1e3e39f878f0cea048c9d193bb16762cfc59e8abf16522cdc514854520f212b44b488c90fe62d041c38b2716560c8435047f38eb6074450d8b268f1f0ecc39fc675054d1b7601d94fe8ceb19d436681eb0df119d67af940d062e19d436e873e8ceb07acac5879d281a19d4ad58f5f024604c49fd92f303b23b6c08381330b061d5c8ff869d0c7a366239fc1eb2b161e74a0686751ebe048c8ff88ad29de1a0c5149553217e02ec81e46dd83d6562ca0693652b5604c441f873f072e2734a35827f002a008408685230db91cfe0f5936502624fec39f878f0fde1fccaf2852118b91e3e0f586ff090a5034091813101da2cec5148abf165a2cc45a080890702247239fc6ff2b1627aa398c1df29fd1c7e13c83948dbb147c80d467582623d7c049947f281a57c2316c11f1eda1cc41144243a50e14a495741eb84862e340f5453983e21e3a121c13103d619a49cb41eb848607aca068f5f062f51fcaf841eb83d6090ea0682a683d704c47af812301260c5c0f586770dea18bc31894ef0a7107ae18b940d0c82048c0f592f304861a0c59f8b2d166e2afc3ac8a7f164d090e3118f6c83d70c5c0988f5f01265034320812303d6047c121848516762cfc5968b2f14ee2ca218bc31702623d7c049841f0c5907aea068641024618b459d8b3f165a2ca459b8a29090a074c0f5409383e200cc0388cb725fe024a316c1230a732cec59f8b37145215147524317a81a3d7c9dc81b30c5a14e418b86dd269e282c99e871f241645b229cc41f0a7118b632f81f10d1a)) (q (ReplayFast.packedGroup 6 0x6d62a38759079a06d23fcc72913325b3a3e4c81b060e0aca0e3c1c70ff21f246504f2380563c8a23fc47f171212f44fa50218eea1cac7e59036a0371bc43cc5019aaa23612550c22515422ee2571cae3157d277604c96cb0999120e24189dd23b1059e0e6808902cd243e6c5890e97af2f5c5984f71a032101420890448db3548c36c8f70a0334a5c20390689f733ee486e8409218139ce34a827e9ad7206c1858e7296432c848399146964344a485b815f24e12bae6b592b493f72bac4fd45618ac22fb253cca7916412f562ce8cce86ef0ddc1be8bd49a774d0c69d9630993b2f846728c0c833b0a1c022819c8a5f14bc31c87170ee5326e0b9881c9923326c64e86a319212ba658f874c8c7f2b945aa863f0a962ba2808c255278d1fce5b687f29727202c3f740a79726029a801c61d293633d2637c41f26e518d631a83f8915322a46374ffb816a1d327fad4ef18453f9654a8c6e9f9f37ec1334e439c8616642cb8adc9f1b2e6c91791bb05b2455279fd62526750ca65e1837306513a260f780510045390e62185a515ad2bb65938e43157d0ca6a249630863f0ca418f8bc493f727ec576471993ea32ca1d8c33506224d8c38c9049076137fe1758b4c99ff007c79f4bc38a562f0a65acfcf164d31f618e832b1969266e6ff8c7c86d733fc7c6899b06d526f688b89bd1d11067e5608abf15962b5c56d819f158934ee5ea837715910e46ac28390963734ec58d4f6d8c3e2c5239ac6170e69357630c86170c2a46ea69dcf6d1fea101c7f24b1b9a762c6c6ae91b096372c6c16d9019081247f2667cc39199e30327fad6d120d13f968cb929705b648027b6c40508222c6c80882db2089357616d922499ff2cfc4cd8b2e9637465420884051fc91cd63bd87348b1f2fcc5fd858f180526c61c394628ef31de42a7854516351de667f87790b1226c267fccff0a86357258dcaef0b1233da53cc5df16362c02535ca791eda29aa7f5c8230bd1161e59c8b3b0b0e2d027b6c20714752e865f4829f1741337e0618cde9ea33db47a84fe98fca1dba7c8c33f2d750d2e00f834b2d752e3e5c78a569a03007cb5d83a710352eb64c6800f100e1dcc79a4b8fa90a3112323c3e70c8d2c361c78b0c96f734045bd486d90da2ed45d98b8f17765c3c5d64c5d96ce1d1475c8a58985b02640198c5c985757d48c84bd7965a2d0475c8b3a979751fc7c88290976f2f2c6158c2d176e043c5eb489f913e1bf23b7c7eb01c90fa63b783e89fb758146144fcf96562d04594810f167d3f1e1ae83049f0b50bc2644cb19962120a6e0d05f20320b6c7f54d3fa1b6427416d9082990b271c6424b238b9e174c2ea8d3e95771e54a394a0994121d8c1f44ab592e608aa052c41f04cd026e04d80a515fe2c8c2c78b18952f091412880bb210d06f60de8ab115762a5a0decab503792aee2c78aba938f416405d90d4922324444e34cc59b82331255ac59b0b0a2ad27aecfc9225a092c8764f55a4ea49ac281912898c73d54631815f05b2426a7aad18d05b247c27a5c51d2bd13cbe427800b00b93cae337879e9e0f0e9484f4e598d6239624c9c4fd13253b866348fce922f555416f409b8136245a3b6c9db23a1196e207865a87db1db41f6471b8d121c6a14bc0a9052d1a4e2909738851706e414541f183e23d2a1acc3590d2501fe00d807e81a3151c0684ecd83de43a2762c1ef1dc1396e1dc8e5a9d6b1a4479542fd86420bf272cc1ef1cb106862c981a09aa300cc6a84cd38656334a11fc54b047d3ace1d08f5c944f2fc49b08c4689330b7c65582cc892b289c24c84ad144e125424c4e7f852a3d340dc94229cab57bcaf68a169c870ddc59541438286065a712c2c71d9a0b120b0c16123c9371656b837d17d5370606180bf1f7135be5f096b3181d35a65648ad90556287a667c59115ad277665989dd23c5321e00f82912d75315e66791da9273294c61f82ab17d50396072898d0d76160e4ed947d190d039649c937f28c624e49f982df01ca0d1c08e84e905be0dcc1818c3723da35a462b8ffd0b0524e64c6800f294e04c419f8a172d750396072937f01ca04c419f940681cb1aec75e800f1ade4fcc1b982df1ad21adc40395650d1603941d2830718ae2b8449c4d6f801e1aec97288d92aca0dcc072c2c7058a0394a0b4d69899235ba469c5b111a527ce4f98e96999f35a466784a314a935a652984a5187d329614996ba85c72804a3342e19ace502c14942df994a0b7c1708e7f21d90b8617182e121f132966e2911f230e0bbc8754ae98a7a2ba2590cb210b2235a2630c41d09052a9e5538ca518c1093e127943d1fb532963bf8781258528860ea8a20963716742c28b1a85bf0b9416f82e7226131ce89c844b20ed038607082c2986f37046398c3721e530d620f8260922f245c65243ed87da14ca205c40b186924e649c85248817102c20690349c071a241d1931f02960e941838a689b8344a46e0918a9b3312ecac94d6f896e2c3a697cd2f099935ae960877b2579088e97d8b89044511a6142846888fb095412c833908fe11a423e422788fe328c113447d88f611f402483d498b313f4284926e89433acc250416182c231626b1c6190ae1353e20c8f6c953f276c20c8a9f0991352675a84809a774a4482f4d35915a11fc2c54d2f88323b1264acc95068d345e01796b486b7) (q (ReplayFast.packedGroup 6 0xe6456c42b781a2048c0d58ad3056e067c1ba8adb0a463caa15bcacb0952150c15b441d95964fec7af812301a22b0c00f89e303c23af4a8e8db9083a2b6ca17852112d61e6c3cf87610cd6537c42084992af61aec21c871f0d3110767af93fb03c236e456280d11d7a2b7456181ab15a6287c2a3872b0642319c92b8ac90a4239021ccc12301a22b0c0d58ad3143e4c3428f8acd1e56129456d837515ae3af47208add072e245456443758a8a0ada0d5c0d106ea58fc28c81ab15960dd4068811f13ee2b54b1f839915b25cbc56b8207025a04c40ef831b15922b0c7a88acd0b0a2364288851705a633921bacac3023e0dd40968e8b02620e6456c81ab15960c6c08f9439003e278c5668ca115ba1e64505841d0c090dd60d58acb07322b641ba8adb023e50e400f89e31586127c09193bb277256ac3368ac9159a0cac6508add09a31e64302449f893e2b2418d80d1158606ac565839915b25cbc56b8207023e50e42708acd09a245cc56e8c411d71134620c841b0a3211b4a01449f83562b2c1cc8ad92e5e2b5c1ba871a8733287c36d839927720aac564833f05ed0e6650f81df101d0dd60d58acb01a2047c50f806106ea1d94ad386d507962b74aa18acf15aa0e6456c8e691226259470f8ad7285e1454274439981a206ac56595a70a2e2d920d5c0d1023e287c02a8abf03562b6c1a28c8d0eca569c9dd95430a362b24661832585562b620d5c0d1143e015455f8ac329562b240e9832b0206078475e8d9115ba14ac56a85ef0e561e942c0816a82072b5c10380e78a9e0ada068c0d115a2039c29e8ad7272a35a2073c2f7067e35a2068cad10a7a2b5c50f972f1596015455f94ab1592152456e86f715a614fc08180d1030e2b6a068cad1143e14f456b972f1596015455f854915ba1bdc0688ac515a214f456b972f143e2b2c02a8abf29562b242a48add0dee0784569853f02064bc2068cad3143e14f456b972f1596015455f94ab159214fc0738ad3143e14f456b972f1596015455f94ab1592074c24f89e5053e02dc56080d113ea2b3c25f955881cf045c192882b0ba6287c0e983990a7a039c56b41038ba6287c0e983990a7a2b5c18d834506722b6c5628ac31056045c073c72f016e039c4dc893d03562e942688137099e040c56a46f795a214f456b81e10d3f4dcca374549943e52ac56481d315a214f456b972f159615247e0834506722b6c5628ac30a9a35622a4cad10a7a2b5cb97854915b64dcc646454995a214f456b972f15962b4c29f94ab1592287c6338ac2893f14f456b8a1f0d3e2b64b97849f159514f62ef8207143e07542ef82b70a9614f42a48adb15a62b2c3b28d13023e1b541e58acf01420dd456e8e43104631342f388010d7e259c56c89a316ca52dc391834317861f421bad5a70eca007c4f1917516be206c5619393158a0e841d18ac9158e4d0c1c682b91d7d0ade50f82b715825b7ca5586f6856f20bc56282b715ba287c0ea8375159207b448c8ada86eb20bc50f81d5056e2b747f5897111d6254456c83a715ba0dd43c58ada86eb0ea45718add003e278cacd866b068a1a6c6a28809159a166c1ba8ac71ca21a341cb814a905f287c00f93a3159220bc56d833d0ece2b8c14f9509158120be9d18ac9143e075415b8add1fd625c4475878b96d22b0a15bc2b7157e287c1528ac903da1c6e56d80b381662b322cac31b030e2b6ca55859515910ade4a88ad929562b24542897111d625a44d988c9105e287c0ea801f13c60a7c560871b15b61e2c32086f90d6216545e9836f1a8231a477a8ad3158a5484abb82b7040a39fa6a0c3a710362be49db82190e591e2ea558ac91a822b149fe87530b2a1e2a4a8c6db205e35a248ccb7d1585203e1558ac88e3719ac1d3959b0d6244621b8cac3158a007c712814b06e22b1a36bca1f003e206c36b83a121651bde14f8ac88ac7203c3d08581143e1bdc25f8acf01422b342428765003e133c61e856b15aa10942b1895112323f442318ac1079605eca4f8ae30a2619aca6746f793c6007c3b293250bda374c0d98c3d10361bdc38d86fa8def24fc37b87970a263a3a6d0c66d1ec1127e24f8acc919b124c50f46a19a262b4a34fca1f094a2b322cac32b158512a656584a9143d0bd67958122840f2b5c0cfcda1159902ce8178ad901662b747299462816740bc56c8a1f03be52ac6d086a10b0216542c28ad115aa1ebc103819f0d9e518c7ca80b3070e504c34f85770a8a137c56942078d42161456a859515a2287c0ea88291b42541419a8ad30766151405985e8833f2b045618a1f03aa2afc41487751b42177c56289af033e081c81b8ad30a8a233417a5037958a2b0c04c84e109be513cac29173158e0b1415c908aa05f287ca5582a9157d1a864148da1143e07542f394630167259446b896911922b0c1c38ac706de3684a55940d27462afc18d8ac50d4254cc3ad959915a62b540598205040e1ebc5688ac10b6a137cab3857a9ca720a41b78a1f03aa36842cd85e712d2259c4d989a31ca61a6c561872b281e1ffc3d294ab15aa2afc19680fb20da383c568864115a6047cac595429ca70dbc3ea872b158536862518a1e9943287c3df81df03c214ac5648ad709463ae25a2cb45079d0676315819c8dbb04c40f086dc84f701e4094812b1b4209ea4ccc5af09be394c2f788092d99) (ReplayFast.packedGroup 6 0xa3c0388d710bfe446a106c63311b245ec8fa856322360dcc10683fd203e0914aca888b11561594901805107f2159c12c91eb269e0eac7738285055a030c1e94567a03e23642b1837322f60914593456588060f4ea3d9218841b23642b183732236407c1e991f511b245ec1228b5304b247ac1d5820c87a723648bd901f048a5654447884f08360f4c9014563a03e23648bd8245005651ec99988c124320ff420d92272442030c90184b18a52010c58a84b100b5152630c824b1d3e10243ae453f8c32092c204853d80863c8a29cc4031629018e42d936880bf14e491780bb11b245ec122802b0a7a35c488d803b28fa489c987922b243210342f085c900be213422f8857138a0234907806327b514f612c8a308a7302ec46c917b048a00ac410888f109e216c628808c8a57104491343b584b64c621cec41f09d50dee206922686db4cdc07b4307831204ac0948a7686074d2cb2d429b948e0a9414d8bdf02f62e5a13fd3a30742007c0ef8fe503da09fc35d93f30dea007c9d1964700d20a4431180a701b65b8c1d08fcb28c6190418d830303723344b2e84811cc607145208a5914ae28f45258a51073a1d6c40f906d0d8e346a181c6bb04fe4e8cb2381ed28c60e847ff89db0cbe0db41ca86b90c1e29a43b99101062509feb2393a327e63ff4a3186bb003e57d45e58aa0841718243468bca817f007c1d080bf124227b47e5874f1856048a05fc0bf03da2cfa05fc6bb25f202cc5a0869b164e1cac05f817b03c62c947578b332d3a082c4e4891b04fe04d42f984850dea2cbc6e483cb1ee109fe5a092f90d362c9c05f93e90e5628a482f96772e5102fe0598b410e5628a459d8d57018602fc04c8fbc835b355c059414b8742007c9f380b302960ed40d687b1152a0c0c5bb8f7282970e8400f814b0d1a22fc1c381ad0f62277c40d827f060e00845bd414b803e0a441d090650a560dec1c381ad0f622be4183814a8a5728a49f380b3003e0a44598808901322c944358b3b09462784846437ba7ce02cc1bd89cf16750ed651495f3003e0ed429c852b05263b34319863b0c1a3cd41bd90628a571ac400f94cb050214ac00d8b3b1efe0dec4e188b4876b06e40d883b5121e3cd229ccb3d003e0a9c8328a292be63d342958b3b105a2cac9f380b302722bb44348b308a574fa49ca81e30fc23cd4487830b0a373d1c7ca437b803e121434d8b2b06f62d040ab86f50d6228a459895f315da1a6c1bd8b41027227b4434882922322cfa1bdc7a706f62a0a28ac01f0a2a3ab4af845158dfa1be459880990d36121451493e725f251945a08b2b06de1e9c9998f6111b62cea270cb930df11346a53889a8957318444d42638fb6098a254c52328563b8a252c04104663c8a24fd32926c9126630e873e88cf276c00b801d2c3a3a62231cb99181e0a8c524443997e65b6c5d9442b9c7a10aa218c7ad0f562102215c0790325107601795c11fc510562d1859d184d0e66653826086eb29e458041bb83762d6a1b8d3a325f50c96133812285ef066459080b2856f1f6435886ef04c7248490b420793b640e20d5d4df04c6199429c4187838e5514a5340e7897e4cc2068c13b0ac902ce06880b315a214f456b895115b25cbc565818715b650bc07381ab040e105429f8ad30eca569c2b186d6840f06ac50f895115b202cc568853d15ae061c56d842b159e0284566942f0b02039c0f080d111f623f448089131346218c23184671b9210943fd880115822b540bd94b915922b740e982a5018a2afc22883450cd61f34391879e8357254456c80b315a214f456b818715b610ac567972f15960f2c1e686a0830f2b340c38acf01662b4429e8ad712a22b64b978acb119a15340f080d10356081c20a41ab81662b4429e8ad712a22b64b978acb030e2b3c0f081ab040f0f3434f8ad28357240443188fd134623ec4898a1f030e2b3c05080b315a214f456b895115b25cbc56588cd01a2118c2338dc9084a1fec402880115822b540bd8ac903a60a940628abf08a2113c0d583ab0b2a1f4c56e41ab943e074c47f89b7120223ac0598ad10a7a2b5c4a88ad92e5e2b2c2a683ad0f0e12ac1b7872311a62b720cfd5f50be1061e0598ad10a7a2b5c4a8842b15b102ce50f80b315920c94081ca1f01662b24068801f053e2b041d3810315ba061c56d8ac317860e5c8104187943e02cc564829f15820e9c571801f13c60d1433586bd2b36423c3cf94051ca233746ce868d06e1040e50f80b315920a7c56083a715c63af40c38ad701ce007c4f1810306ea2b2c569866d023e50e4268418795b60d140c340e7890a56d410340b3886252ac0598acb01ce2b5c17b817b2dbd039e0cf80e681670bdcb9780b315ad034650f80d1056e04c420e8ad703c23af456e81ab06860cfcb448adb157e2b545668055159617cc5468ad90ace2b3a0d5c1ab15a6034415b94a727fe107456b81e11b722b143af8ebd15ba04c418d8a1f1592074c21c8adb15862f0c34795a10e56151c4728acb134617cc5668ad907321a8c2c087d488730adc098834515c5107615b8131035610e456942b783562b4c15b841d15ae10e60cf837515b60d141a18ae2883b0adc0688ac303562b4c50f8ebd15ba10745658055157e0d1419f8adb27122b2220ec0d1056e04ac2f9851f073339046b442b7856e2b5c0f0841d0be6)))) (q (q (ReplayFast.packedGroup 6 0x1c5c1c8404b814e19b499981bd014e012c330866b0cda10ec37789db030e0d344508773187a24840e283c0830f06f4053818704b6012c330866b0cda10ec37a86ef1e2a1dcc54a89211b9a1fac0e38ea505ae28fa0e3c1c71d7a1b0a0dec0a70cda06f4a9d963f13b6029c330830b0c261a2c377866d0dea4e5c1e2801309a24d6a185c6ef13b6029c330843b0f3237320dec6f50bda1bbc4ed80a70cc210ec3cc804b0cd619b41858c3d0c261a2c534852f0a62313c24383c109be4ccc2258475037a0ffc95a4475998a3b8c04d444b948e163c662430b8dde276c053866108761e64335866d06163f2c0e2430b814e082e33683c0838b4e5c2924187a01e029a025c18713b61bbc05386611e0e19b421d86f5069a1ae46e688a10d161a343b8887d009656d4974866d090e0714187825c838b1dc4335866d0d8608b4942921323464a6c92491df07720b3c035904d008600ac4cf80cd272e44ea0c3c339014f07140c38123014e197c21d89db069a1ae4450868d06164f949d195f0838b061c20d8669014e197c21d86ef13b60d3435c8dcd1142082c86395f12c7e047c0ef88c10259029e0c381232e5e061ca9486ef0876197c8b98a9513b61bd488682b708964f9ca31814b070e026405987eb08be3d343da80a7129e5b8c2ce81c514a5112e0c386ef0cbe276c37a910d0cd20d1a1d5c8370a22286a1c0cc790a650d363448f28838f56d40e341878dea13acada8186836b276c4508afd0ec619da0c3c3ab0dea4ccc0c38ea508761904091831b08960e0433b944515fa27e47ee8a2f146a28dc51d8c4f069a20a40da8a328703048c21d838088bf549c36880688897048c1d5843b0702276c23a418788761bd437789db09d60f141e083ab00260054091845f0702511434181870896029a22fc9db08be11d619b84ae88bf10ec37789db0f26242c1f98cc722d229a4ab087bc88770e9c1d0843b2be1112e240848688771bd40d9932503ce0e9c1d0866d0cd60f4e2868ba70a9e5bca1d5cb7f0c6219dc09183818f261bbc4ed91691e3103ce00580f286f7187425243338f02196a17cc2f910c90abe1228b14855b106c27542898c3e00ac173824903f908d63f386b484230ea419982852335017e46c917b00be470c051921900fa48b411a8627203e00ac2078111a3ee332203ec07d0222480a03ec05f2386407c02088d922f608cc015807d0146486420192270422016c4248833057a23049104211a03e028c061921880fb01f4088c111241e106c02f91c311b245ec11780a324324ccc1e290a300262d5c22f935a8223017c8e1901f0082028c90c80c311b245ec1178ed313b6350c917861d06f62c5203ec8d922f6446c01880a32432017c8e192030c56011411781110c3a48bc80f80c30806016c424883311263c44276920f00fa4772088c8d922f6028c90c920300be470c1178045203e034e06185388147017c8e188d922f608bc051922f0c3a044490780d3110e25fc67a90a328f601dc9169203244e1b94202960281a70444907821111b245ec02f91c3045e224c069807724050446108805f23860a24851947b245a044444388931dfa407a088c289214651ec088922c8513028c91788d922f614ec80f421191b245ec051922f0c3a017c8e1822f0422428c0168cf5111e222c42d898f0512483c6f589c4851323648bd80a3245e017c8e1822f0422428c67a888710660a1c8ee95bd107e480c22f8c25055a407a108c05f23860a1c8ee828504223a5c9074211814648bca3d922d0dca017c8e18627051223648bd861d045e079476a8ed1077619fc088888711162224441898f130236f435386550ca611343d1881f07fa1d54915897912ee52f40d28975138213dc88d80cf1bfe1f42088c8d922f63a7c80f40a38146017c8e188d922f608bca3d9333245a407c1fe84190c32189c01580412406216408882a30a91028e851901f0176028a0fbc68b18a901f641f807d2a4653b2051c05f2386407c02088d922f608bc5b584e50bea1864424922d11264c3c2768211002a477414294ec80bf028c02f90a30176407a02fc05f245a07dc37592190dca48bc05182ab05461b6c15780990d764f9c2df8ef117290abe3e3809916da1aea0fbc0a300be48b446c917b03ee407c05d85492146480c106c419266507de05192190186407a051d01f00be48b429588d922f6017c916824722f1017e46c917b041a428c80f82450176028c4478cf5245e017c0fb841f2432112c907905d145107de80f820d214623648bd802f048a028c44781f7115e02ec1e293970026446c17291eb04b233b4a5286db050a0ac2051c20d2146407c05d88d922f6091442780a32406010ca9e82ad880e489a051c92710b60834851901f017623648bd824503de3b4c20d88ad08be028c90c8b57241e350c917802d1042024437488130966222c25a867d081a22ac4c782b50d560e0421d40a380a218cc20d83f9041a428c80f88d922f63b4c03b80a3241e14ec91786f52bfa231c3b2881a841b407c157820d2406010c46c917b048a00aca3d921901862c5402d85f5109220cc73283e108c2483a106c41b00a20abc46c917b048a083431983f9165e096415642af841a3b4c1fe8565240622b41d5825919464bec23a863705260abc36c43ab8aca480c028863307fa0fe410682ada69e) (q (ReplayFast.packedGroup 6 0x10c01e803520ee02ec013821122aa1b6c24284571bee01cc8a88b7500b621344918857131e12e4048859f0d5501ce89a8fd9006a41dc05d8837228a14cc8a68529152500d67ec80352272091ca3d9141018601cc89a8c4f08c2292a039c24700e60ab487c4247842245548a986151fb2094437f8035227201cc87c86db26663d6c1fe8419229a441489a960312fe260c419898f08f258648a2844d23a6454201ac073006a43e2039c2111fb2276c1228037059e44e40398f9f2666091ca3d8e6f0cd219b41e491411bee4534ab5955b19bd091e1088fd90db6091a167c0371fb209141088de5005607ec445898f22aa1b6c9ae8449228251ec8a98549261644d2123d1530dfe152403b9134842308447ec825105a508467ec82cf20ee084451480c322821bd428a42118096454c7ec86db06d243e4133802b0c32152489a8211048e450420780c30add091e7ec82cf20ee091c1c8cec30b410da6167820320ed0b4e0259152859f0b3c46c90f8859f3f64025915303ea1b6c05d89530a9228a4445913504ce22ac23482b0848f454c12386db0a923a7c0889135111622ac20c8077266644e483b844f01764544158953b050a162a165c07722710a8e125853c851f242c091428d8c321b8c22b931b0b6d06561958bbe830f1bd45834111822206540c3820d20ed061e87f819500560904726888b131e221c47781110c32061c8aa841900ee59bc89c4187a1fe044430c8187229904460159141081e43fc120862702210876167805e83e31bd435b8b07191a1bb20c3c02b046607ec4448981008208140fa818710b207c48a982cb054632220f8d47b0dea107c83b83c1099a4e6c1de41879c660ff42088407078a454c89a801300321bd43188b6308de19c48b2876511ee2a6c12e40bd817a103458a416588a24a7a0a8d5f51b9a1ae40f8868b051e21e46584103a83e1bf2052c0a509d6012c1308165051a1bc410e86b1040a1cdc7628267078a005c009939702a22dec08181871d7a1312081c2050e6e35ac82b8ee70f5e06641b9810308722ec45dd8a3f0b2202247dc428d89d6098413383c500261bf4a3c827186720f520b2c0a509d6012c1308267078a0054009953b0fca1fac3ef85bb12e645cc13886fd28f205941468a2307a909c610287370de213140c38d6a82cb276c37e9479195a3b7a052c8d902ca012c052892482cb0594a3e8c710096230429183bf02a2537c185848508321bc425e8c3504e25a1c169836919090b4e35889db040a1cdc1c0821d15ee5a1ca6f831b0096458c16982050e6e1844083827b013a11aa169c1510c2252ac0838101013a0c1416988432de61684672874486d3041c04e430b809624920b2c39106d2012c4ed830b02ca51e421096131dcd0c2e755830b0d62276c1c88369077e4c1c0a884850de23b1480d8d4f09820e8a1c8c36906160efc98381510d62012c34d83911d56108424286f11d8a130410e83a322e630f454a85250b021fac2e085b506e62b0c5dd8bb5147e2ecc5de81cd084a0284451808908b90e8e4b982190fbe1f843d787b103322bdc1b9886c8723014420c889e86d3012c1df8fbe86170efc98388190e6e08141b24151861605447454365809630d437e430b803e4ccc04c85c11cc6399401b806d19e25aa404b830b102e041c03f87e70a490c2e2e086b113b61e6463c83ed1e6a1464a15409d8166333c5ea809c856f117c7a6429f94ce29942a28abc84f3037ca36423182a20e9c1d096ba82a31cdc102827902a2080c130415184f24c349e38b5d04621cdc1d28815074e0e843cb8edd02a229aa13cc819087640fa129c4110bfa17e41299606845316fc8b341eb856e29ca0e3cf512869065629f913480ff07649ff819480eb01fc03a81310f26071c4ed801f127d071e03a81ab82620d0c64682a680ff01d403f8130833f125c0cf8a530912292a0cfc48d0946306a03fc1d900ea2d0c03f88a916d901fe0e381d900ea2d0ca3381ab00fe046c1a2819f0c8a08a47fe419f838e1e440a7889713b61d0c0cf83ee838f4cfc0d5807f00ea0d140ec8b43028e0e8c7be41ab868a4fca03fc34527e601d4a5381d9074606aca0f81bb00fe06ae03a946702320d0c1a2831b03b22d0c1d1872317462db445b814f165a28a45a081d3104a26fc47289a303563d4c367829f164906ae5a087a10f761f442c0942f0b0d053e1a28343054d01fe5b68343068a01d40a3933f06d20dbc5968b2712063a0c3848411165e512c1a28a2906860c6cb978b3b215e2f5a03ac0ff020a01d41a2834302522c2c6b395f080eb01d46a581d90746051c082830b038e041c4ed8f5f25e64ee40f58fd3070a0624091807f03563d0c1b28879087a053a0d5c79f280a50040a7407583b20e8c0a381050616071c083807100ea09cc13c955f1b72048c1c483652c961e7c0d5864517050d9609193ad1bf50c2e4ed94fe838f4bcc0e341eb828e1c741b241c7831a041c08280ff028e0e8c0ec89db03d602ac76d81c70fe60da463b8a8d101650145ac848283d7276c0a3818d0616071c0f5430b8616071c1b4430b998e50120f5c14713b61fcc1b494a3280a198c26341c7a5ee123a0e2d02d05b640320ddca95037506f60df8c2d294d061e1d386b113b61bc46a08c7913ea21e4a91871908fe478c10c815303d60e248b987eb070e) (ReplayFast.packedGroup 6 0x80c7f7427d81fa11440ff803726ea03f417488d921e901be8538533267a377429a8121101201bc03881af04fa3eb2174c02908a207fc01b95af26660f2441b83fd083213dc10191b1235646e48cb852905e6033c38380431972136474182ef05d22124496918f2306578c478818f045a0af41f1955d22c21884b2a42f3819e00a429491af01f107fe84384eb285a474ca3e83fd083213dc7dd90d320ea435c8618029019e14a465c88491c26578a07ec2f321921164953947d05e643240ff929f08b24a9c823913706c2467430e92a306d2481c954850905e2281c00580fc86d344dc1b085cd23390d8627591d308324a8495184db25010bce79d92e309ee0d8489b85230a3e146495492a725421f1446c919d020e4e0c823806f00da0bcc41e924286c30d84101919c86c307fc94f92e301320d84953815709ee00c41b692a92666145c95184192542411c1b4928086db13dc178836d2cf10d86ad78511031e4aa495192a106c249821b4c0cf059e14a407a858518da135a1b3c2451e4507fe242816508a64a9c9bb9137090a05940ff92a286b3069c49a88912cf107fe2248453254e56bc95481ff233a474c950835906c3033c177900913564fdc4ec904686b350cc93041ff8062112422992a72b5e4aa4178861b03fe0cec48f92a08677223c01882f110dd05960b2845721bd05960b290ce864f012c728423184623542183d6111d91024630e809085c308c418340d18b1a034216ec1df07610b4e0258a18859f101c4c942cb9ce6272a053c66d014d0ad63678da0852f1b4c14b42b183ae2882156c7b906b1093e116824e85371a1c701428d8c7a2a7213ec9db05c109ee4ac8b1c82f725641b341678e8e1d94a6784311035052e19d8a1282871ebc5ec413b8dfa012c37d40bf8b5e50ba051c0a1027610940b38873122625342328801135901f64ac81d9028501a605f8605017e01f477c806929565b8a03ec1ed00d22f049d18bab147e52ac5938bb1064e2ef40bd96e280d3052c20f814b0de6518c14d8387274601f4a0683a127ce52ac0f6833700d21cb411980a280d309ec03440a383da52ac0a586f328c60a6c1c393a300fa54c4a0683a1060e04a4a9493e703be26bc051862f0ced028e0f683a110363eac29b87dd1c821b0c6e08d3f13f2419a03ec1ed00fa0e8414d94630fba02fc0ef93a314161bcc490828d103501f6a06946305360e1c05f81ed2746077c1d08a0b0de601f41588a7f2086047c75a827c80fb0a6c9f3940d28c654a41c393a3074202fc50586f3056601f43df94ab07521b6c0348c9301320ab401a80a305b23d22158c28128de3ad2156cb9b0c361a04353898b132a227445882b1055a0b7416d90e48563261cb07822f1c890ab68ab91fb21f501f6a31829b070e4f9c05f836f03da4e8c1d084850de60acc0598a4314ae290415c807d0e5e293475e8a8914a62944414953327a6221214dd4ab27e607b41d0814b0de63f2ca3193a32956107c33b88cf1fda0ab431181df28de0a6c25f86c30e110a6ea3193a31fda3a1ca5581ed03be51bc38487270d860a6caa942adab8a052a146d46f218d08ce01d851928ed052e50580bf809608cc0f6830b0dea052ca5593a3017e32d20a5d4ab281a08cc0a5427f81665a5c5144233a9564fcca5594632746077c1d08ffd22be08cc3f093e7135e146c581424786c22ee2119d4ab04fe5032108cfbb048a421a0f8c1f12476100c81441f18802103c811416f80961bf2069c5370a6a18e41fb40739ebe226a01ac1f1026205bc0398fd90222106c89a8043083e45041fe8035018654a487c802b01a6016c2fa884910660f8423093a7227107c6098816f00e6044420d9135083e45047ec81f12a5243e20f8c0431bca034a0b7cfd91c26091487c4111806a04448a095b50941044627590f9022201cc1e28019002a004c1e08fd9006a133465b914d0dba1abc08f81f121fe2d8c6f28041226a101c7914115a752169a088c0731fb200d41168233082643fa039c0731fb10246228806719ea05bc33f8451083a164c801408d881e0a32039d15304a201cc83b8037011a455430a86e50122030c8a0811107fa106489a914d2c0615244bf898321f220cc4c78f5b08f244148a2961923a64544226968522710446039933320ed02468a9807320ee02348aa86e5006a2952046c03526660244046913508320442048d333006e00d406196852c3a02648a0801f0d7616fc54f408d83f2080c87c4073a2a6094401380bb00e6024489c8067011a215442d884b111e3a7c87c803d022a0f141fe841900b6010c89a4115806a04468a086eb14a901ce8a9807322aa02ec0408091227231cc227914122a245342088211226a106427583c12a7643e427b914512a621140888887001618f445681150b1624ac2388527142e1c0426c42118176009c12881f91aa643e429491d3228902468a9807322aa00d49d34073822644d4039845708a20b2c8a040738dca02ec54c80358db63f641089155006a41dc01380bb00e6454c37f8615022644d403b913908a22bea039c211006a41dc7ec807321f2379405d914d012244d40218407055d02461089155006a41dc7ec807321f214ec89c914d0db6091405d8821111622ac1588285056a0ea420d80772282115c20689e680e70ab42b98073073a4502039cfd9226a))) (q (ReplayFast.packedGroup 6 0x152489040fd80d644bc371803d1f9243b433f8449085d00f601e80fd027a44b207ec06b225e1b9407e91251f9209440b3906f02262374890416780d644bc30a803d266609b420c912907923d6c89091030772580c0f4868112fe260c0f38833131e44ac23c86a7224e1f1428b803481fb03f487e806b225e1b9430a8fc9081e030c7408027040641ba07ec06b0c8244bc3728fc904a2030c0e3825501f904f61da813081fb4474199912880d701ac5248fc9017641bc04c80fd28ca0e4207ecc0f0d760aac9f38be0800b00140ff406b9f9244a40d9806b266641bc05d8a47003e0f1400983c112b210442068407225a4494890818700961adc5b1844502ce1bb2037c02b096101ae07e81c10366256401b947b083239949718fc91aaa44b48908f0b2252448c128910303d201ac342819d21fa079c09e8517224e2de40378529185e59ccb4386b8827b44a47e480350ef604f487690110261079e31280372b5e20dc01a91270c2e1c1cafd8478838303f400f912525c60264731955b16e2067a07ec1b3003e41bc0e0912501fa115489593a72c5e029c1ec8ae0838341bc7e4802701760704891844f0832107c8959121225244b40fc825121da354c8e98c82838306cc8378fc9004e02ec00f89590d163154896825108321adcb1791212252130488c8d5314a6151452b41b3874e0e84b5d8b7f038206cc10541c1874e0e84af888d9073106ce46c8737040a06cc1308b7e83670e9c1d095f12b560d140e081b3102a0e9c1d081e71dc604b4119851f0a6e17bc14f866d0d8507fe6d68c4a83eb145cad241c78c0a28e20b2c2411af9056e0618a548223033c79f40fda40a449207cc25b009647b207ac2d304c609ea066cae7165d032631284050cad00c638a815a805b00c422c802d019a4a4c4629207208200f41fe80c9232d0336000803108ae00b422c8077257a231428e803d078241448d383fd019318742b8402d8062115c22c800101fa00b406480cd00ee51f495e40cd8002116422b80fd005a0324a3e9292805b115c00080f901ea11640008509019a01dc949928b23a615a4288802d232d033622b845900024af495891d30ad214448d3802d98a6281c066802c81fb4b0c03b929681f34adc03b928e81eb140c0678a0708ae000407a807711b2465a07ac503019e281c46c91a6819344fc03b9132806300c446c90868063000407a90cf08a6437401890d3007f14441e48015002e34c2018c0f920ea03d4867845321ba1874067803f21c214741e088c507fa005c7dd90d709fa032485684a5212200c416c8d8f214100c601880fd03ea084480340fd819e1b1201fc0f920ea00fcb3c40f981ea433c229947d21b903d686b800100ee430c7dd8407008618741b340cb8086101c1f0403f8676435a000c0fd08a200fc0b280f503fe18740009075034a0ff420c8fbb2186010c7dd861d03ea032a000c1f521ae0004870920707fa10647dd90c30086032e1088f2280030bc4b3c85090676223c86993f7109e14447dd800113de0914540403f81fa112401f92b701fa112407a95af007e4b0c0ff92e30a3e144489f82e9256103060389370816f00c41e78b4d1e5e223a01fc0f52b5e07fc30e803f016e41a406083fd08324a5c0218d971e450306ad781a5297a044428892cb09fa0302064c2e504922d32060c0cf2b5e03046ff943324f90306ad78d96816f00fc13e81ff0c3a03d407e867f041a0bbcb3c888b131e030405b86a68183142430e80cb01822d440e340c18f821f0c28482f12cf2223c9fb80c9110e22cc018877f0eee1c940608c748197032c1fe8407297a144494540cb85e21424b3c888f27ee00041b340c1a08236ec6db81c70c5218ac4d083011abd02de0ff80f5007e09f410682ef0a120bc4b3c888f27ee22344cb884f0c3a1a8c37386df0e7a09bc3828703019200c400080f90196071c1228a8121ce101c05b80c11e363c5c4bd41c7a0aa407428881c685df07fc174c33b2cf109f610680f526ee3f540ff80f5007e4ddc89980fd0056010c20392e309ee14448a187070a5209f44439359286644b20fec24503f500fe07a8037007e4dd48a4403f83fe03d4ad792d32cf2223c427803f258e1444a5e83fd0832416c947803103ea1e24af1403f83fe03f41ac8503084e1c1c06782f1006207941dd967918ea221c310892b1062136401f852707b64a3c20c83f881eb03f422692cd01fa113483080fd089a03d498692d703fe112495e845121ba187417982e92526564496484fb03f90ba625291d5261a4b5c0fa84190c7a52f427b851925920ba438382ee85e700ac98692d70c3a07d41fe8407297a4a4c27b851905d24b240fd8707111a265c4e9937924ed0bbe01581fb1e46221c005803f1256258c1fc42e9845a462484b41fd81fa113407a930d25ae1c1c0ff802b0086101c294827d1092176a07ac0fd089a114486e8037079207fc07e844d229e00c422890dd08924af40fa84f703fa4b5c999851707fa106496490612526033c29482f3008632e45e682e51092219c38a9259150203d484b81572c2a590a0fec4f701fa11348a780fd089a07fc22890dd20c2091430e82f1006207f444793f701ee055c04c41ff81fa114422681ff21ba080c8da427d906624ac1ef842509a907fe07e844903fe059410191a683ff03f422881ff04fa) (q (ReplayFast.packedGroup 6 0x6fc0128259083e3782012d01328ce047c08d8f270262236413084790456009420c9459051a3bbc5c54025a026519c08f88d902323234a558f27045a5cbc2df847f004a0efc01b8a5b0b6613bc23a801f1f5111d63a893a108ea501a23fd39b079111e680988d904c252acb9782192d7511d648187091d063a1c9a883f5806a017c27e82d923590f46a3494668007000c1fa40e387a2529c07144718b7a16fc3a8446f839a06821f1c3e31fbd11ae35883d888d3007c09d4467871e0e9a0d9c7e712b206ca232c35708a5118e00f8ca488c33e24230803505b2017a230c2db1d41117e05981cf039a29120f5cd2d005657620d9c1b303d50eae0d983aa88bb06cc53f41bd836606f2131c1b304c506d60d981b4870306cc1c042078366081a22ac1b32035114e0d987c8889706cc31a41bb836606ea224c1b31ad510f60d98c9a871706cc1c5443b8366323a21cc1b31f9d03860d980e086b706cc1ad443183662eb2217c1b31f4d10a60d98a7c884f06cc52f442583662d2a20ec1b3222105e60d98178882706cc79c440f836613c2201c1b30af910060d991f287ff06cc7f843f983661e621fbc1b31e690fb60d9919087c706cc7e643db8366237a1ecc1b322310f560d98faa879f06cc69b43bb83663f2a1d8c1b30ed10e9e0d98f72874b06cc7a943a383663eca1d0c1b31cb10e660d98ec4872306cc763438f8366362a001c1b300050db60d98ccc856706cc1594369836629a21b3c1b315c1038e0d980e286cb06cc64f43618366230a1a7c1b312410cf60d98b82866706cc988431583662bf2181c1b315290c060d989cc85e706cc48542ef836623da172c1b311750b060d9881c81b306cc06c42b58366206a0e4c1b3039107c60f88f5684f707341a7426d965a339459d4265829e1e72108d455067a084413282499b0e04c2108c26d067a1e7c136824912520cf43b389db1fce24fc108426da8aa0b04124826b067a276c15a863304f6184c348826c856b0cf4147cf03064909ee0d98633157222ea136d3fb29a9092619e87670f3a07b4a2a82650e2a09b41c7838d059236043f4824884db1d9c132826b0c66515438a89db0c26047419e8315112e3402132c33d0ece1e6a124c1d908cd084615394b52d750236046912c83d30a9452c41e783660a3a0cfc80919c1059e0d990010fba2aea07dc21104da06cc52481e917c2074c12481e7033e059c10c82e504ca2f2400f8c110eb603eca5882b50c0a51e45f988ad176609ec6098fcb0e563dc4347427b836645cc72c8a9504f503ee0d98c1105de07a45f081e702ce067c10c82e5003e276c6068bb301f6304ca3580a50f32301c65e8c0881f709245d9826517921d6c1778a4903d22f840e9831b033a03ec0e180b3180e4f4460442ef82ce0b942429478833f07a4172801f03ce059c177819f28d60294a168364833f059ca9181e705de0ad40cf8c0d14922f840e9801f0522304c18082f318210c06124831b17c20674059801f02ce0a540df82651792276cb2f8c070216519a179d6471b510bbe5248be103a60bbc0b3801f05220b94b23860485df06cc5f981672a46007c148883f052a06e404f8c0505ca09945e489db28f20b4ca3584c510121a342df92d511be3de40598c0b18122aa460842e5949209945e482490636007c0f3816713b61904336866b04b2410c5f98c11052a1d6c05680a9156e303465b83c085a70a4457c88bf28d509f6052946a84f7095458d426d84920d140f3426583ce0ce4124c1e702ce092412e8215040a0844133866d0cd6012c32094ab14922fcc5e48c1108521d6c55b8c0d1f82039c6048c050a8e3a6ca5742498366079c10892e92956059c36789db04ca081410a82190492121427582b51e0a2f842148bc9182230341368c130c0a02943cc8c09184655dcab68a8484db29240f3821129562f840e98167056a3034b2f819d180e5304059424983ce059c9748265042a080c108816703ce4214a558a490852332a108c1e91add07fe0f0951c83d352ac0f3d1d700d2232a0e3c41f28890706a3c804b270906762cf880c82cf16840348462827b1a6c7fc40f58366198402589db139a03d207ec1b303de3e6407e881a812f06cc04b40fd8ec601a41a340bd9c263ff2048c255263101ae5c38a02807b0234896809128f64494035912f017a448c224867f007a43b44098fc8817b3994048d06f1f9200f4876806b225e2084447885b00d644bc0489125007a43b49b480090c3a03f405e912881fb00f412290ec812300f48768245011a44b420f888b131e221c477806b225e00f4876861d0122448403b966f22450246447884f007a43b401790312251023601e90ed00d644bc3208fc91eba023489580fd224a059c8378cf50122221c0ce9123106601dc09e83032241059e07e9125007a43b47e4802b0c823d74726819d266503f601e90ed1f923a7c01e86411eba01ac8978fc921da023489584530dc622244c0900b0bf63192046c03d0c823d747e490ed00d644bc0b3912501fa41bc04694dd19e903f60b3912501fa3994891416780d644bc3728166833b223c427803d21da3f2401586411eba1064b04912082cf00f43208f5d21da01ac897813d224619fc0b3906f08a216da0b3c03d0c823d747e490ed2b5e44a401a84110ef619649e78988827b3f2401e90ed00ee) (ReplayFast.packedGroup 6 0x23d44798931128e241cb228f3d01963c3420f88b91ed600fc02384591f1d032e7c085d30b9e4c542a9406f88320034037877b07fa17542e985cf0196033c2a8894111de24acb2288b91e023c2401f804708b23c4a067c1a70019032e037877b07fa174c2e78ee8814f393c730803f1cad01be20c8f0f022636ba023c5d30b9e011c25d822f1a46137c68c40478baa17442e98d091a16137c6834035819635d401a8dd5008e00340678db100ce03dc0da87750ef61dfc7068def014e106c8f680f92aca35dc12c8ddf1bce01bc70041b587fa17542e885d30b9e15444a0894311de269cb2984331bce17dc30184f52c8d03de27b85091c5a3862067c0cb008e4e9c05389248197011c1fe8035001a106420f80cb019e03da065c41f08320ff42ea85d10ba6173c0658f0f1bae3c6c033877b034e15444a0894311de269cb2984331d4e180cb2387bf0e69069e27b85091c5a3842065c5d50ba6032cadd818787be010c6dd40cb91ea23cc4198947120e25fcb2981a7030e032c75b41878c4a061a0d3ceb101971a3406541878c2e174c2e7877b0aa2194427b85090db638b4ab28e0481ef174c2e78f3d1e023ccc3bd95bb11ea251c2a884f70a1238b470a40b78ba2173c2278d20808f06d401a800d0ba2011c05b80f7030e36c470681f71c1254ec1e084eb1afe13dc0258ddf117a4d9c6994187801a00d402381b5016e03dc07692e709d6061c73386f518aa1bb434482f30261061e17896790baa174444388ef030e1bd479e80cb00ce19ec2194187911a265c44388ef078213dc35b86bb2aca1efc39c87750dda3cf4b298eb681ef37546f884eb0dea31541e08445030e372c37684f70f7e08b41788775168902de05b93971b8d02de2ea85d109d64e5c70c8e2b1c2a37f462a818700ce187c33d822d0866345c4864047836a00d400685d30b9e4e5c1e084f7008e38546c18dc701f6113c713953b1c4638743bd84111209011e0068035036a08a41e084f7078a006400a801309d64b9c2e885cf008e02dc0fc80f71c9e069c73041f98ba2173c6d18db3034f113c2d540f785e213dca14888f27ee069c79b815f01ed069e2e88887111a265c47785d500ce39ec219844f0c0608247bd40b78baa376c6e58d7b2852221c41988ef2cb6594c6eb8dd10d1a559414086b90f620ec2023c00d006a06d41e084f709d60f14a9d80471b9637a46f181f91af5011e00685d1008e02dc0d38287126a33a472740b78c2e395c7b1824b05e2104405b42878ba2069c49a892f10e222444838fd72852594c72389d51c7d08a66ea8db11b4e07dc704947d2a7613ac70c8d7f1bbe35d40fcc33b285107de2e885cf089e39ec484893112ba07dc70c850b1a4107de9b9851909ee22e46bf41b58ba6173c34580cf274e58bc7ee83c109d60f146d380a51bbe004c00a8019036a214c9ed8e0d0b6a1b3412583b107b638a45c240cf8d16032e00f85d50ba6173c35b86b913b6032c3d783db182e12fc61840cb8baa17442e78c19097e30e2023c0471b5501964488960806b00d404786bb00ca57ac43c8099010b4f9cb5d4065813217442e78228806b0c2c04785cf08ea00d4262887900d25bca01ac30b097e57ac37a800d0baa17442e980991832305c678939b299e308460a8729183d0036143800d266637e2006c0fb050e115c0068fa508f23d146e18d7903ca019475d95bd1e4a00d404281f903ee3e82032c06503ca00d623c8f451b86009c143800d1f4a35e42ea85d30b9e0f149cb83c100ee005400c803509ee3c9442993db0772010c23f80cf1eea15d408a8f8b0c42032c2038a10819f255c067883888ff35e403b8f25050e4e5c01a8dc30b9e00fc7ba82cf1f1511e6143800d1f4a17449cb83c109d600d427b8e7101f6113c7cb953b1eea255c45e892f1dfe241c4ea96531d750a1e1438e7107fa35e420c841f1b863c947d093f52b750a1e6bc828708eb17542e784c1097a306a143c00d1f4a559475d86b70d163d14b29890d114a26d41438ea3050a1aec07d85cf20ca5aec12a93e7272a02645b38df8845f17442e78c38801b08bc0068e7111ba35e2238c93112ad08be792822f07fa003422bc4eb1ce108be6e1822f1bf217542e9804307be20cc4bf8d7928f62e447d0422f801a39c46bc839d02263e82006cdc3005618746bc822f1bf251ec7d0824b2d0235e4a3d8fa10baa17442e9883311de24acb2d8f2500ee10647a294bd0cfe58b421984f7089a00347cb84d70a223dd2117cdc30baa174c1178f250086115c443883307be101c7c544579042370a117cdc31af201dc29d8f4480df17542e9822f1131018e3e2850504dd002620f8ccb07fa106c07d8063001240ac81284571f5d018e8bf907b08ae4612004c00924aa48f4021806f1eda49440fa925a801300ac30e82af03f60024021888f246e018c8524429807a31647aa43f5a94e1202184ca0f05850a36115803b14b508ae27b83c8835710a4070cd672d750096880802520265cbc2df89db01c206ac23887512bce353472094c1192a0d1c18484e881c30094809972f01c23904153411ba91e13a2070c02520265cbc5c680e081c7007c15a40e18b6616f401288d920265cbc2df81d913b60f2400a86dd062613a4a5380e3023a0d1c97c80e126fe2edc97e83f50e110096809972f0b7e1aec09894672956))))) (q (q (q (ReplayFast.packedGroup 6 0x375c20c83c0805f37540069207009e50b41fe84191af64b746f88dcb1bae00a612595bb1ada5822013c68905c900360068027005e00a40238dc7006a50b450a8dcb1be235eca14888f129237a42848186806b009c01480351bea00bc00684f700c6378c2888de91bda033c6ed806780ee375c05b8d7a80c7009c01480471b8e00342e8806306b2372a031c02f073a018c2754047804e00d40148df5005e00340238de30e0e019c27b851f117237a46f6892b0f8a269439a95c51be1019e0148027008e378c0178c6f26e6018e01380291be200bc00684191bd2063c6bd40478a32009c014942d1b9635ec0138029005e14646378df10496009c014802f0a3231bc6f8800d006a37d430d80f71bd20ff420c877b1bae032498b8142805300dc1158047005e51ec01b800d00520f0ca16841900c602440438dbb00ce367a048ce2b00ce3842043c0b71e36392c0608aa52851018e2ea8e231f0236bc72e80631e1d00a601a800d0052144404a80911f0e3dec0678f331b5e00bc03b8f0f0c4a00d47c385d52cb61024419897f010d02460148511012a011c0178035001a019c06580911c4e38bc70880cf00ee3852048c037005e083400681871286269c4a5889128521dec2088947130a059403380351e263c7c7428e4b1ae602441298ed6819700340148511012a019c6cf80290a2200bc01a800d00ee36cc6d180cf1b7d0256017947b006a00347cd8f811f1e033c79e80771e3602dc6dd4029808e00bca3d800d0ba202540658e2b1ed600a408882f10406399a065c02f001a17442e980cb1ec61c1c2ad820d1e1d032e017947b001a104410680ca812b36ac00688b91256269404a40c18ba6173c3bd8554812b00343838047005e51ec6dd8daf1b06082417882031b11011e017947b006e00d400680f90226011c7cd8f81018213ec45c893511220a249f18ee51df6062404a812902560d82023c02f28f603e4089800d0e0e236401a85d50ba2174c30b818b031e3e1c72e8f0f03ca010c31284090ab6396c27f867f008e3dea0c7c4cf09f61044065418b805e00d4006841900ee06949b984f7117224b44a181871e663dec0678f86830f174c2e781f882270034383802f006a36ec6d78dbf09f61dec03388b91b3e24ac20c89a5034a35cc6d940f981f220ccac88112828717542e995a8822700bca3d8035001a174c6d58f6f1ed6316c784841900ee06949b98f2d1ece13dc06740f9805e51ec00685d30b9e2504ac88f631b563dac3bd84110ab1033e22684dc8183236473340658ba2173c61c85b91885011e6c68f32805f00340238065005e3862032c5091ae9018e3009428805f009c6ea8047005e003403182791afd018e27d8d74808f00bc0138dd5006a36d40068037008e35fc45c892f1256241c4d292e30a3e38648048d330182063c6f3965300c5011e0178027123e3752017ce09005e00d46da800d004e375499980471c1a4ccc1fe87c50ba2174c2e78d750ef615444a2895b031616b4226815700c73e7c6d8404787fa17542e985cf083635d46d396351aed00be00685051ae9009e013800d006a36d40178e09008e23646ef40479aea011c6bf8505019e25844ae895f112226444d5896f13a2018c6998de71b2637ca017c027001a00d46da8d75008e35fc2ea85d30b9e00fc2888db10cfe1144b22890911de251c4c5802f1bbe38841fe93df1a66019470c85090aa5019606f8f82805f1754b22890d1122217422880471afe00bcb3c95b902263862023c0471c1235d4032851f1c320ba46ef84eb07fa5752032cd7509f622e449689430ba6173c1e083fd0aa5011e22c85a8804f07dc07c8027008e0034275953b01ee01946fe8e270f8a033c4b0895d12be22444c889ab12de2744137803d1c0a364c7054065801a009c07c81a7008e13ac0fb953b01ee01942678143014e59e444388331ef601dc78985d50ba636cc021840707bd050e07c8027006a00342e985cf0f8a1164067896112ba22444c8967913a238fc83f81b50286061a032ce4f1e6e385406780652cf107e63bd84110aa107de0d380f9004e011c00681f71e5a22e449a892f1122256c0678f37034a13ac70a96791c9d07de023807703ee0f040fc963f0ba6173c61841f9933200d40a1804701f2009c00685d50ba6305c27585d3097e34e40fc8a93155e1a8c55641f98ba607e46948d151a4a1f142d782a91ece3984ae88cf483f3022458b86a3162507de2e885d3185e01dcb1f41b59a3e137c6944187830e34620d3c02708a203ea0c3c5d10ba6173c69184df1a55044e0ab823281f3011c24e4027806a3e1c01a80271b7d019e2e985cf080a1dec6ec95ba804f00d40238067004e3c7c05bc5d50ba6173c203963480cf00d400685090a0a38bc0d28f92804f00d403b8f411b7e019c01a8047001a17542e88027085a2424498895d11723dbc07b80b71c5d009e01a8027001a174422784eb07824e5c7c98e6b1c5e144417881111edd02de05b953b1f2503de28c9372819f11640c540cb8baa174c06588f5019e061c78d40cf8ba6173c3bd95bb0aa2339c78440cb8ba6173c4988947117215443bd8f6a80df174c2e78552808f0ff401a800d008e3e1c20c841f1e3e3e6c6df95bb0c2e1dec419897f019208b412593f31cd5011e1fe800d0baa174c0378419083e3c6c6dd804307be) (q (ReplayFast.packedGroup 6 0x2ebc593876b064608445d5400d83b201849f993e7054e57c400f8a1d05be0dcc0dd8303032206148b9800d0fbe0fa41a3406185c64f9c9e3961d0fde1eac3d882c906e6287202ec1230cde0c9202cd4d30299011e04480b2806b04a40958230801b012c00640118d620c9a006c00d002239f2006c00d006a1e441b4879513b61d04a2183d8806b00343c883690d710046378800d00221e441d283690fb21ae2008c00d05da0e8400893c70dea1bc44ce86b90d1200d2008c203001a1bd4378826104ce0e6434483a4801b003437886f5133a1e7c99f83450802004201ac26708020bb2008c0bd0a29003602581028017003400580111e1e08346ba400d808e002c008800d006a00dc99983c907fa145c02e4035808e00440068037041a00d41fe95d5168e35fa023c00b0022011c70c820d1c21009e01387e700b2256476740278e1a57bc013405983661f6417240279d9e19c40138612806b4ccc008400b801a002c00892e309ee145c0308f628017004400684cf001656bc7bd930d2666388c1fe850100b236ba005c00b09ee018a005c00b125a23c4008806528f64ccc1fe803480cb02dc6d3400b801a17542e885d312ae135c26a800b0bfa0f9447a894700de0ff420284e700223864a3d8e2a80c74b8c0084061816e36aa018c08901f500be5b38c0c8053361c38a8a0300d60e2403a87508023004401483fd001a0f0428e942e8053174c2e78c31001a00441fe83c50032004c1e0851d05fe139c0178031101231a40308313005101862bd8577036e10d406940298ba2173c0144031801a00441fe82ff280500a66958b1901122ac2008c063008e00342ea85d10ba6173c00880290b020184032803119fa33bc67c8a0d041e05242d384a703260fc48f440318b023b64006841900610196a41801080c300442c08ed9001a17442e9807700c207740c993c3029212ec67b82ff0a69018603b80110b023b642e885d30b9e01841e08cfd13ee33e2030c0770b023b640068031806214d403081f4806316042e885d30b9e356c5918149097a064c6b08aab03b60aac66b4029808e018c008800d0052147490388c50832005400c803100ce108c0328087010612ec2d9843e8107018c023800d0e46200c3fe85d30b9e0b8c6b2836f0fa22444041408787020fccb11408381b6174c2e78d231646116c25e86a31ac101963df85bf00c9019e00685d10ba6173c03387e919e216fc50085351ab5019e00685d50ba2174c03387492c461c441c096692cce0302033c5d50ba2174c1f980670182170a033c00d029219142bf4031801a231400b851d09e616e43034029805e389c01488d91cc100a600685d31b6602ec1228cd51e2610647bd82ff010d0046006802f00ce106420f8011005213dc28e85170062360c6cf8dab2b6e00d2018c03100b23c3c02ed5d51e1101660a180b711ea11c47b14031801a17442e985cf1c4638447158e271c3a050c2ad88f50e02251c4ae85510b5a1dd43e54029802200bc033841f083250b496f80311b06384471580291bf900c6a16841f083200bc018808300ba016478d8eed0496186417580f31e4501660a188f910a2010c5408a9700b1017600683c9002e004ca16841f0832173c7338e4b1cba02dc16781430086141c72b88f91cc213cc72488510ad6353c02e822d04820e9c71d4083a85a106400685d30b9e020c7258e5d016e0b3c0a185071cae23d473089470fd215643ba95b08107107c20c808311f2050c6b18f1a810700341e480170026107c20c85cf10a24f3c78d8f81016e0b3c02185071ed62a042eb8f8f09e639242b5822d1d3a353c1d34031a85a107c20c8dbb1b12367cadd8f1d11f100460178067083e106400680910a3a50b496f809502ba00446dd8d891b3e366cadd87e9006223e42e58d951122049416c935f1b7d00460ae800d0a3a00447c08e5d1e1e3bdcadd824b006223e47658891197d00460ae800d0b0257540088f0924123bb2008d5d5077202dc0a1804301de23e44798851120e016404480831cf600440f280a68123107c20c802f012250b404a815f1ef639846d98f131f1e092c05b80f103d502566c18e111c5637f430c82a28123106400685d50ba2174c2e784f70a2e02446c18e271c3a388c70880950352382c06389331ea256146ad80c1897634f2033c00d0ba2174c90383c1078a0bfc27b801700ce02446c18e271c3a388c04a8e0b0e2a24cc1639585267a33da04ac5d50ba2035414181a9125e384448380771c2a113c73d409182be3dec043d5d51ecd019e2e885d30b9e2bcc577899915e1018e023802f0b9e386403180671c12057c04385ed15e5021e0178e090bda057c2ea85d30b9e2bfc58289e91622113c22c8db11b6a1a2c634951280cf003428e8e19118a0f0400b80191aea57546bf8713007e13cc7248db10c8e019c1f5860680cf00342ea85cf0b9634343f284511b69018e6ba8e19005e00342e885cf00c63824aea8d7f007e3a4c3038db11b6a33c42df84511a55018e2c08a5a809f116407d4047a61a003201ad5bb028636ea017c00d005e4c346e3402f805e13dc6ea800d0baa174c2e7851d0a2e37b46f18de912ae24b44978943120e00d46ed8a911bea35ecaea855507fa10443ba8df1036651c4afe4035805e37a427b80671ba900be6f4802f1bda141c6ea8d7b016e) (ReplayFast.packedGroup 6 0x304012849b29560c4ca5393ff29ee076404286c3192e0dbcb798ba7274a07545848be6818301c4807866b0cda1904523802518020c6c5fe84a303aa2c241898bf8816f405c286409781ce025a054d4030d85029e3369397026219b41e28015272e4ccc335825908d250bc242831b098a548c04782f706de01a48848ba72bee5bcc5598a45172a271c635858505962e8204bd523011d02563e28498811f52ac1e94085947e291c52b8a4514a6334c52c407d83ae2912038c66d272d00763f380710fba00742298248803b1c5403882c9002e0f2438a80710592005c0f984a7078a0b149df933d003a2ea404784210e2a02140f984a700f9023e042871500e20b2400b82c51b0e1f7418a83c925ca4ec2042c71500e2361c3ee81f32886114c098407180e2005c042871503e6510c37d930f0df1021603880170792007c01b87152cb21fa403880e926560afc0108017070e019c3ee836f001a07cc3a3808529ae0f14047812118d20f9c156408f99e61dcc304844308f612dc703809d257e4a7486684511939021600b88d9078a106420f81210ee625cc66d8bd080fb3af4264407180fa1c540f98085094e01c43f48f84810b1c5416388d9006e0d6c187878e80fb1c5416387dd03e6510c5af835b082604c2038c715058e1c540f9891d06ae01c438a8b61070e5aea038c30f003e00da037c41f064901b65388aa3065624da035c66f0e99019e006809880c72f9c5f58bef148a39e45f6400d801a01ac3a3810700ce018a035c03300ce00344ed93e7003e0a9c302841d265201aa019c067001a4f9c3f287e703b201b4038806f006604a404b406fa856061458587c700dd01c6033812280db076400687e70fca019c9f392ef032e50540a28d8500dd019e033800d00521f943f3819925ea01b438781d9020e39dc3a6406d801a00a43ec80e280cf003401487e70fca12a4971400b8016544201cc00b12ed00de3ee82b4806b2fac3c18bee8053007c0ec8029006a05dc0068203006e0d3c3ee82b5007207240c494a680730d1419c811f218e1dcc31d8260806f00a47e28035807200a410181d913b6442ca75806702e200d401b80931b720a4c21c403782e2041407f81d900da359c01b94c4806b003401c802929d6019c885807100fa041407f810727ce0d1401a8ffb1ace3a3203ec171020a03fc083800d0406076413285dd04ce0ce401a82611ace0cf2038c0f50df1019e01c807e805300e401494df14b500a601c8a5b003e00a40068107068a1072014c071001a1f7408380291022019a014c07102e600343ee81050072041c01481d913b64f9ca5682b5045a099c21c86cf0da6502c50480b51c0e0022038c105007207644ed807d003653fa033c06b04cd00e601c930d001900e601c800d0fd2019a035c2e5083900e6ad7800c806f086c21c400d801a4404098400da7ce16fc01c88d900d60e240068071010a547c01b87e3096e501c00f84532da900de01b803914b5021601b803914b601c400685bf0b7250442648419196501c6042800d80d60e2401b8039001a4f9c03880a50fd61ac40ec8193085606e4a3f828d173901c6038943b2b1637dc2e08a1480e301ac00689db003e0f544f586f880d700dc01c82e280cf064450081d9087500de01b838900ce0034b0e83390585019e035806711b200e49f385bf2d76501c05884b72dad01ae03393e7011e118a01bc06b0fea025403880a702f2276c01b92fe814f06fc01c9466812b019c9f381bd08c501ae04a806b00ce4f9c46c80390b7e1fac07289dd09422c3ca03409580ce4f9c01c8095030a1fc43d887c708c5025603580670fc2060c00f82b51cc60d84186811f0861019e0068067014a4b8a033c00d13b6019c4f593030d59019e27096ab0df100e6033800d27ce00e43fa8b930d52029c07a8094814f019c01c87f527ce138404ac0ff020a04a40d5403980ce00344ed818d007227ac0bf93e701fe0414053403980ce063471b86f9012a00e40bf93e701fe029e070843c812b4f9c0068067031a38dc37c817302fe09841c789db02523264b5d4091809639d2035c3450019019e033800d27ce38b4052956508c5019e00689db27ce38b4052810b2d750036006806713b64f9caf880a900d501863b5806104220c7c596831d1651019e091800d00ce05c40be82c080cf019c9f38123054e007c8ff806f0d6203f484487df03b2557a037c317054d01ae05694c480cf0034083800d00ce063471b93e7054e1be46378a0a80cf4f9c0358067143901ae5c9800d0fde1ec42134067801a1fd40ba81810d524dac100812327ce16fc0338347063236e407f810525b60b5c31e8ff480cf276c9f387ef093e0a9a006c00d0712276c9f382a72be2007c03386050fc210bc1fb8f4d1f2a18ec80c406780d64f9c153801f2be200341c4836f13b616fc033806f093e079a037c2a714161214af8876b00de1604a1d8301038e1cb2043ca53054a2cea037c26d19ca0a94529406b803e4f9c153800d0712276c2df8beb148a01ac9df8365056610bc3028a0b0c8212140378083893e2d7a037c1d50ed62fbc5848be722fa049a035d3e700d6529c8ff406ba7ce0034153801f143a4fcc59695f121de01ac4ed838900ce282c10f81c7093e1002035c31f08c2081c1a34067885e0ada032c11d1dc5018e9f383d080c3))) (q (ReplayFast.packedGroup 6 0x1e452584910106293c8be862d084a50bca378e350ada0e3a041c75b0a8e045c29683cd0181015602a8b4100622cfc413806127d20dbc0128a29164e02cc39580832d122ce407d804708dd020e02a8b41167e01849ca8b27004a02cc9f4836f063600c459a80f10b4a21dc13f816c80ab2cfc03093e9272a00341c380b301f62cac59383351d7a28a40238b2904f60322018c061006201a459e403180c2048c19a8061019a048c1d781ed0106023c6228bbf065a0e140598387188e2f3c3ad8a55039a022433c836b17fe02f4836805500f226e460e88610142124c01880c48113020c047812300c207b406680ef187e0e140598a55039a0ebc6228387188e207c5df872b06de56d4546942f090a30742c0809901f6028404481a1187602fc3dd815318521d4423380f1212608e442f40ef8106023c091806103da033452a9065075e31145df832d070a02cc1c38c4706de007c4be8d470a8a30a4619946f021204046b38fc6819b518c030408f80d20182041c06100d2018404180b3001a07b46228bdb188e048c5df810f066a2f3a041c06100d2020a043c59d01f5020e03081ed20ca3aa45ed8a550272077c0438c3f1052023c25b80cd0106151461980fb0112524c1a040cd99760182047c0612a460dc48f1408794aa07345ed815700c24e549f4833526fe0e545e78ebd01f62a2c064408380c2077c52a81cd03da3aa461f84b7105217a44b488c913660edc03081ed1d520cd49bf8bcf19d608ecacc40618106021c030808f0106071c077406181de023c0418061083e0cda030c2a72be201844ed801f0e5a1ec47cc408f80c20a9caf889db003e1be4358808f1e0e088477a82d2811f020c043c3470245020e03080ef054e57c44ed801f01c6003437a865d2652020c1c882e51f2a1fbc13a838c80cb1be45e5868d07de3f7a030c2a700c257c400f80650df21ae4afa868d010d019600f95f1054e01844ed821100c9021e8e08bca80cb19740f38bcb033e1a54047406181de0a9c03284f7010e018407a8bea80c3021c5f7806517e2152c06680b3143a01844be40cd810e2fbc5f88065148a07542cb854b0e5203bc24295f113b6007c50e806116fa567c5ee8e0f178a0dbc6d28be72a8e5314189408780ca033459f8b411452074c07c80f7010d03e627b80ef01ea0a9a07bcd1112e223ac5b48a1c819b019427b80ef054e033404380f589820f02066c0f5065e03dc032854b293a2872032c06101f201945f280ef090a0a9c0668b3f168203f408180b281fb2d0407e8107166d03f608e9505267a03f459c40cd81f204740328be501ea03dc15280cd149e541499e8a5101fb133c68e8ee301650336082875901de0a9c2608025019a02cc22f864f0a8e29ea07cc065189203bc24282a70eae03fc07c80fd01ea03dc1528a4f0216021c2608025019a02cc22f864f0a8e29d2085c1d710fd03f607c806501fe1d5c59f8b41166e045c07e80b3020f0094082c0870386287207ec0ef090a0a9c0ce96a1010e239c26084bf127603349c58b3281f31d5c0328be501de121415380fd016603e45a08103833a5a8404388e9097e02fc47080fb1666320459c40f981de0a9c07b82a501f25a8404388e9097e02fc47080fb1496320452840ff96520a9452040fd820e07641a3812e81f303bc24280f7033a4f44059406597ca03bc2428bef17e22cb4522881f01f200940838beb03aa44542f38969119201943ab8bc501fa0c4c5f340fd961208ecabb40f9948a2cb45f88be501de121415380b308be03e45f584c1097e02fc07d80cd17c62fa404480550142255464040f988be02cc5228b2d17e22fbc5f280ef090a0a9c7e18965129a03e4128824d00aa2c240668be7097a03ec5f1812319022fa4a82834681f303bc24280b317e2117c5f7881f148a2cb415380f9019a193c20b83cb00c254bc5848753290103e625e80fb1eee2f8a07bc1e917e103d652b82a517dd03ce2a587f881df03bc153804b141503be15394792be1039e0668099077a0e5c3be8fb1217242dc36d822d01ce42f430b877b0cb213ac4c4907d112203a601581fc81cf007c1dd83450c863232071c46b16dd01e607192fb00f2478a071c0e3001a26ba03cc223070e01e443c80e3844a091c1d140798d2e01e41af846681c3276c260916b2841036e1a280d59e0a0172069c02b07fa21244258833111207ec2fa841b083e48e4924804307c2122c07d40cf93b63b8431884ae81973d2c3f295ec819301a4a55960a818f15ec99586450f6503061228251232d02de0148260806700cc04c40a990121d9422540a79e9e430c2038fba811f42d414040859a920fd2038c51f0a461fb2014c0fb0052403c03880a7010a19ac23485eb04b2007c974866d2956529c0dd932d2bee023c04bc5bb0781023e1cb83bb06e502160428e5f014e19ac336804b011e13146fb883504161444054408f80e2403c12c80a70cd6007c974866d0096548c047408580e2403c12c80a70cd6007c974866d009627cc9f28085011f025c1e2820b0a3a005ca5583392bee2dec3844085a01e09644f980851cbe029c335866d009602dc04785af0781023e9f2822d0db6126c04784c523be4ae48e58ea506a6432a05bc66d268e10fa042c071201e096433694ab016d00a602580291cbe01c4807831b014e1604335866d0c82) (q (ReplayFast.packedGroup 6 0xc1ca53846281ef50ec2c086a906de002c0548259003e1be4a038255042a085c006831b13b601e4095803b01eb0e3436082c105161cca03cc9031f1a3a0c03c86e5187e33945f640ef9056209c5f640e180521812069c4850dfe315a066c0b50e9503260cc81610165031627c8446800f08f43bf82fb0662234446a88b3109e001c1ee40c38c3e0b9c3bf8b4f051102be318808281530cfc0054075815e01d43f2879f001a02a41de8099018502a63f280af0f3e1dbc3f587e5015e25640088075001a026405483bd01873d6460040a9815e023c49280a90c16003c3f589590022115404b40a9801e1fac3ef86b112b20044a2183db012f002c0528c2280eb1f7c1fe807501520ff404b83fd01860314a9d84eb274e2f4469a81f0818b030c1fe800f27d6121c92684112049030e03a83fd0fd6256465786f10d620d9c63486c3001d01d603a80af8fbe0c543f587e50b0604c203ac7e50f3d016e05784b6801f003c8134027804e02d43a095ec801f003c03a9253024651ec11680292492030c06283fd083648e402180c9230200ac02d80d314a90326101800e818b4ccc007c07524a6003c92a80190189003e03a9253024600a407d93a70d76003c8b740c580ea494c091802900f2492203ac8d90c820c9200ecd4d1c724edc00e855e80d718cc34e802900d652aca03406b80d6220401481bf0c6601d433881ed019101d603580750d5e220412b939708c101ae03a86af1102095c0db81af023a10e408f822d037e19bc0358461059a007c1498b4917020024062808f14ae294c2a28a4e80d7220433786af04ae06dc0d7811d087200a411681bf0c6607bc035951d019a33fc00440cda33e1ad2035c06b003e0d3a03ac6af1102095c0db81af023a10e408c81bf0c6607bc1618075019a5474139801f052501d608e8119058606fc0d781b7087200a4116800d00ea395404180090262024c0c4871c819b1abc0df81af071604c2064c01f06da118a062c0c51f4602ec84c82db20f503160e28fe0818305cc0bf81c8817b182404140a9862a020a00cc019083e0244a8380312a7e576cb5d4091868a002a00cc41f2009003e20f83c50032003c76786f500260f04275800b274e1adc048898d0d12052c17782f30152097455a8b89098d003e37a800e808b011420385d9150102be9d3880708f501be46c92e7274e023c03784c91a5e002c97386b70d1210649d38b89015e112461a40a185ce0872047c9db017a5cbc06480c12aca049497386b7131a0d3415a88d9014203149b3864d28fa023c2dd83ab27d20a6c3b3830927420ca421440c59c8217bc0d88462818317b4b9793a713b603049b384210d761934047898d100e0d3453794cf1b320fec1e440bdae5e0304062879f0179032600686ba818b030466080e119821aea060c0c1083e17b2060c04b0182023c326879305e9030602583fe817b023ca1740a18eca023c40893a7083250bc69781b1037e14d4460946e811f3fa435d40898112433c00f816f274e5aecab290c5050a425464389b51b9e227484094a91f690226005801f00963a3412c8f30810719dc014867080f31ba40ad406588ba0c12030c0290245015601886cf13b651ac071806500aa182434691c117960d14030406580f21b3c4ed946b00ca1e7c1a78a17036240ca032c0790d9e51ac4ed83ed23320d14032407993b651ac36780e32be9018621b879e80ab276c07183e30df900e620382bc806300a4005c06103da00c436d8061003e01548328ea901062cec00585450a962cdc59a81df023e4e8ca378ee3021204048bb83051ace4bec31689f708060d74a31400b810601840058b2b0072020c51480551676075401886db1d524dfc2568b7d16524e8c030403993622d02005c031010628a402a8b3b0db63aa4413807900161e9c5a0800d016604e443480fa8017002c03c839b0062020c5148055167641e44b288d70db64dfc25681d51d52209c83280390dbe1b8435f878322e22ccc168835110f1002e03c8031010628a402a8b3b20f2259446b86db26fe12b47549065003e1ffc3ac875b166e2ca4a4a800b027205040598b39001a2d042f19505166901e61a480310db64dfc0418aed06f201e2005c08300621b6c754875b16521ffc3a98a2900aa2cec83c8967134625a44d9896526fe07544138061011200345a0872b06f21f3c0058f9d06361e32044c34912ca075457683350015020e01882a90db63aa4832829d00c2007c51f81df0106296404480b3011e290419a9547023a3264a45408f821e4be4521408980620aa40418a5900c228fc0ef86db1d520cb402a8a530c9641940e8897d0b3e08fc1c1854510ee3f6c527946f01da042408081691ace04dc199408380c200c41548a3f03be1b6c754832d00aa294c3259065003e00344d880b3076e08fc19a8fdb0566020c2a28a4f023e51bc08481011ace45dc182833325f611744fb8154810700c436d8ea90c9601541548a53065a0034059823f1fb601844d88a4303be0edc19a8a410572518c718922514a2059c3598a8880f300345a0405580f200c402a82a900c24e5418d93e90db63aa432583352b6a2a34a178a3f14821214525858101f61d6c35f8e1b14b20e1c2d88a430f52294203cc03100aa0aa403093e9272a078c36d801f0cf20dac05e8ea9148e0cd452093f325f6) (ReplayFast.packedGroup 6 0x940f094a727fe50bca3781bb00060f0475e80e7266613ac903809f2db603da023c04718b900be2e0807e804f00bc005401d8052009c00e805b02610076014866f0d6a016c68782350039016e014879504b6096403180d1186a016c35a80cb003e00342098099019103463ca81b301d502e620380b9057902860508000817f4404501405b8f2a02bc00c804b011e016a057c41b015d0286372802080c71f9c0b140218042018c61f8f27001500860058021068a02840318c3f01a24fa45f68c45105616fc05981cf00420c6c5df80bf0a1e3af408288e9185216c443d93ef1875034600594d906de018c61f80a10b7e02cc010831b003e0ea40e78bbf071a1ec415a81050b0216ec2d88c29187603c463f887310ea253447283ad17a61fdc62280d10eca30ca050c10500421604623831b00c630fc0058025068a0cfc52a845f0ac231145f68bbf072e1cac0b587a5187616bc3a880f9013242f2010cbcf00c630fc9ca8bed01fe018c61f93952d76295406d80b3004230a409880ed020604142d88c3b181e028460e8a8d03490416031942f187d040e07680b300c630fc9ca8bed188e15842d296a111d221ec07c816c8043018c61f939517da007c4ed81ff1d7a00540108c47060a5a84134827311c60d545ed40db80c6009461f406381b607b406d8bed00c608445e780ff863a2efa07ed4ab0015036e00594d9188a0654031c06301b64aac05940db801a478462340d581aa002a031c0fd00c630cc2a28543188a036c5ff406380c62efa06dc0db001503f65df93a501fa4ce2031c5df07525aec0318ce5017e0dfc0068c4681fb4e9400680be81f3011c60740f79a4e2eca032c67500ca58da079c339001501fe880807e81df182427140eb8f2a0332069c66f26e502fe1be80b2815b0f3c066402f805e3e42050c48d014102ae23e8226814f0c0c51240a38bbe1de2050c5910145027e0538bf48123276c760408d890a102a044c61f0c3a4b12043c029014a1be200ec6bb2d76002c00f803b001a537ca038087042a022408683050d1a0072044c1011c59021e00f803b22ee037473f401d8016007c01d895902023af48bb801d0432085c39095451b4a245a03ed565060901ee57284ad00f301e46548c8b0642338a03ccc7d1335019e00e96ba80cb028433a40238156008c44d807b039100d601a88a7176230046018a47004a01a45fe939117be3bac6a381c30b8e2fdc5fc8bfb1e4252fa01ac8a71762300c523800b005202cc0e6838300d22f7c1cb8eeb137e23944d187d717f601945fe8035027a097a032c0bf01320ef43a890bc806b300c5fe819d17bd00be005833f003b002c00e834513fd0076a03802f003a289a017c939063600d4017837f11da075c474896d1a224e849e880b3033a018e24284a128be12da017c939148a07545f684ad063600d4395800b0672047c5e2965f16fa4e842a78e91005e3b8c37281ac803b002ca03833901de24e418d800d003a02cc22f8e910942153c2f4896912e226cc475850f178a2fb43248cea806b1dd449c872b006a070c52782ab186500d652281d500c500be005801d0eea501c513872b006a00bc032952310f2086412a80671dc602cc5e183970b3e49f428e927680cf002c19c9407003e04a408f8fa9137a3a0c7b4834f0ee63402032d407144e1cac07d84c90b364b0c28e92bc806b0074005801f0c8209643379043052a06c4056802f00ca04b2017c00b005e0cfc49c402f801600bc19f93a0805f0c6c005833f144e27fc07981d500f9007618d800b001a02cc054801d005e00d4a0393a11272019c320866f047e27fa033c3d7001500d60e088d9186900be005802f005209f2017c01f003a0a44a9180a90636559403384c91272548c25b9407003e0a5404f800d07fa03ec46c80b3178e2fb45228745105a0a84846908106f6434200ec0a9001a02cc18d800b003a026401a80a5280e01bc07d8c57011200bc5e38744806b002c10c89db04b200749db800d0132095410a80a90166007c01a81c1097a45cc1fc8f650832553c07d8e2d056a1c5c61193ff082a17146424035840a003422f80b3280e4e8404889ff00f203bc01a4079a80e03c418d807913fd00760058259042a085c102800d0152117c059831b003e1be4a03834513fe03bc00e80ed025604a403293a1006a01e649c85990a961794a2693a512d2068c5e288c92ad100d6059837d1b8a2f142cc854b0bca0bf44b4401d80f21c8c054800b04b2007c37c834513fe019ca038215001a117c059801d274203c4043803d06fa2fb46e28bc5148a12b42a5875b22961b9401a4087a9fa276c00f819b006d0076005834504aa096410a8219042e003405989db003e1c841df94a727fe0a4c00e827504ee0e341bb802325fe0234075851318c501e6054800b04b2007c37c940704aa0034059831b01a603dc7c68e8305aa1b9403c8087187d03de06980f70152002c12c801f0df20d14a038255042a086410b800d13b604ac0948065007604ac07a810d05ae275c7fa406593b60424aa2810100c9034e07b800b068a096412a8215042e02a400689db2726500c06980dd025654c407c81090d82359c16040f98076280a069c01f0df2501c00694a7052620ec3fa8c37184616d4069907f1a5e2c3a07bc00b04b2007c37c82150152202435480f708ca)))) (q (q (ReplayFast.packedGroup 6 0x104a011d04d08364a1402183fd2b124aea00dc1ef007600c43ba9101006e38b4291851f0a3217b40808039004618cc02d93fb003627c4020806b0efe0274960401b806e38b400d8523007600c4080803900461dd40f78731024600a410b808a808300c43ba803b006e38b429181010072008c319851f0bda146488081ef0082014c09981df00ae00a40458215280e0274b15924a80af18cc030867280a700ec01880371c5a148c0808039004601463ba805a804707bc2108aa700a25164094812b015611cc01140398a3e17b428c852322021dd40f7803b2c7e047c8be940300a202bc404805900722bac038809a806f00c43ba803b09ce00dc55388c10786000c01b851f0bda014c8be9403067e11b403340538a3e17b400180370d060cfc37f8066806f18cc041403188ee00c401b910100760114095939d017e07bc0058339067e03d2022c0450016096419f86ff13fd011628f8523220200ec0228343072d01160f7943b0fda521ca4c83c4806f00dc71640418f66053201bc03127f6440428c851f0a4600dc020804528064eeca1d8396808b040401d8e890c7a148c3cf851f0bda4fec88084f703de516407781150c260dd438092c1209e492c06194df234901062f693fb2c7e010201bc51f0bda440428c852303de134c31989f1006e385c0f68396806f19045e083752582543c01b40418f3e108457a8d0319f6090c051859f26563412018c00329be00c41924039a9be0112018d4df000618cc025803109ce007402e86728063012ca6f80030076048c00f807f1782019406e807d171d005e986879e800b01b4a6f800504c2002a003ca8f2345001601d8e6d0076015c03d80790a4600148e5800f209a4aec02083c507fa562498391a2800b015c03d80791ebe276c080803b00a62304b1f80310bda00a40028a8704d60b7414b829e800b015c03d80790a4600ec46091010062001c27b8cab0e02001481290531fee412c81d877f0d4a1572002c0170072017c203800480bf4a2406193072325001600291cf01864c1c8ad4039a566030c98391a0802f47149238017246e0016294862b000a02e2003c4f70bda0c440448e6d000e409400b8084800f001c7fb91cf237e471c8e4877f080e1c2a003c03920964a0c9599211080e0b44003403980be1dfc048901523f2101c2ab8b730071017e829805f027e4a22048c2fb0efe0b4444a84c28113472c00792ad25764ad490982d105f60aec63d858915bd01e601885ed0052276c88088c10076034c1e38a03015e3d7c9fd83fd0cce58fc1888eb313e202145aa863f00f229b495a82ab13f502168e2800f248e492c8f380c5246d00c688088c10076147c0698a03021a02bc3498f5f2c7e0c4406c8eb3006247140079247204a493c8f390d9246d01ee091805780f6472c8268013000600ec1da91a3011203a4447884f008200ac02b82e11d4901ee009800b13b600a401d88c100f60214094812b2c7e0cfc045836309961174aa283c881170a7c2a0851f0bd9021601d807f8cde0f1203dc345015d01b6116800a80d300ec098404794c200261278008808b000c1334037a4b20064925403183c2037c3ab8a6d0c7e08b4014807b18de4a1490992ad2576472c1688212805f131cada4027846e133200bc40d080e48da00ac0b10955004e00f80130f2a005428e8750802b005400985810f2a00c477989db00060c6c39186410fd2098c3ed841d069e18243db8c5f056a14842898339067e1d4c3b994a72c7e51bc3b683e7039612dc533801715790056009803113b61e5405e80cd108e098a009c79500623bcc4ed87230c82004c05e8083015a03347fd95db016a211c06786311d7a00bc01381010212024400a84cd0109009e3ca803100263fec05680cd005e3af405e80cf016a576c77987230c82529c3b68015099a1cea00aca2d0029004e3ca8031004e2c7c19f841f0bda004a013c02700621e54005833f0e963af40334015802a0a645338abd06720ac452e8782804f4c343ca80311de6276c20d841f27fe17b401b822d0ea207d400680c7004e548c04584b7250e4abc89e91cd209e011495a40278f2a00dc3a6870f0ea20cfc2f69549006254a401340378f2a00c45744027803e298c51580371d29005e4148785287e179a00ac06d14e22a8c49b84950f1a2e7c4dd40138052019a001c8d90006002c19c9101002a02a40138003001a57dc6e695f50026002c58681d9028e0cf405b40158006440446c800d004e002c05b82191b9a529c50b401393b61d2c1f6874e8007009c001800b014a004c1e040038026005407980270de2002c01488d9016e05440014015804e1ae4364816e8027002c19f801311b2009c04c800b00521b6c18d8015090a106409280fb17860e5c023907d21623ec42a490b8802b009c09d8013073e009a009c8d9004e002c05283c9002602dc00a813b038209c200ac0270016236405283c91d561ac400a8441002e38b404c89db0052106426086f101c64ffc1c9840f0af2171404580971909009e013956500fe4fa404f806f00d1027e03f93e92aca53d4231407f8d761fac2f6806f01525594034c4c710f25aea031cd3b0f622f0a02dc259006250f2001c0030dfe276c26280030df21b24365910728d607842758069285e06940968a05016e046a001c04b06164e5c03486f1098a) (q (ReplayFast.packedGroup 4 0x12003c0070006005c00d801300de0014098401b8016000c795800701c9005e001800b003a0a3a000c00125a1004681a802b0102005c919800324f60044986927324fa186c07d8459005a49dc02184070a3e50b48c780bb055d004600b9233000649ec011801b007a40d4015801100ee497c01f926d24e6136c07d401b8056005c9198003003649ea015d0b91cca005c919800324f6008e00080fa802f236400b401b809e49da00bd6ef001500469338925002e004493d4017a4ce023481a800b045a23648c7861d005607ec447884f2cae499a009c011000f001c02580031f6d004624286bb0022000c9d384b7100e01ca008c08f29ae0f02007c14f0262005c802866f02450036007800d0015003e07e8e90801b52ac28689db00521b3c007800d010e1be401980b317ee000c0088eeb01f60ef403a85a32155003e28680550069001e0018122800b01b4002801b07fa004c00380031b9e468c826930d257600ac95c92b70c2a1bfc4fe80e91112260432a86590bf61dd404a849915d61efc39595410a3e3242003d30d00da001400d8013001e4aec553879f29be001a009c0230026013402480c100064e7402880448027006c26991a3209a00ac01182590026056446095272576484c17c92ac8047048c00d800f09a6468c3378023003e) (ReplayFast.packedGroup 3 0xcfc0338025068a27fc010800d0c92001c0058005068a0cfc4ff8021001a1924004825900ce0784b5d8003005e52e475e887920fe4e8407d854d000100260058005067e5aec00f8295037e019c0f0812d2b6a537c00c8260800f2f0c1cb8010800b0a3c0058007275a3fcc004800f0016001c4d493ad272a00a400f81bf0526504c0988093272e00540138004801f001c0ef83b3003e00240df829300d20d72004c00703be04ca003cf5f001600a4b5d801f052a095c003800b00525aec00f82950432003c0414007801600a4231813101260d2c06a80071c0e0022002c00b01aa00a400380470262381c09a83b3096e))) (q (ReplayFast.packedGroup 2 0x4b62006c00500160cfc03381e10636000c010834513fe009400482590002001cb5d8a8d2972035c07d80a1280e3af49d0872f016603c419c801f014e085c0068d3b00c6508c0bd803b27fd0036001803d261a49fa003c0b3280e2f0c1cb8a2700221cac37280fb013242ec66c87448003002c002800904b2) (q (ReplayFast.packedGroup 1 0xc18d80212d76501c4ff8067004a0784004825504b200041fe8007285e52e475e8099151a035c9d080fb0e5e0284006973921c641ac8dd85711aba) (ReplayFast.packedGroup 0 0x2c002800301c2002c0028345067e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37475 : (runProg 6 (evenMask 217) (s37475,get4 s37475 0) p37475).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 51] [30] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 51] [30] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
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
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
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
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h68 h72 h76 h86 h88 h90 h98 h102 h108 h114 h128
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u34 := (R u98 Z1712 98)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s37475 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u63 Z3238 63),(R Z6780 u68 68),(R u1 Z3 1)⟩,⟨(R (R Z914 u90 90) u114 114),(R (R Z4302 u22 22) u86 86),Z7602,(R (R Z914 u90 90) u114 114)⟩,⟨Z1824,(R (R Z5380 u22 22) u86 86),Z1824,Z1824⟩,⟨(R u49 Z2517 49),Z6106,(R u49 Z2517 49),(R u49 Z2517 49)⟩⟩,⟨⟨Z247,Z3462,Z6910,Z247⟩,⟨(R Z1074 u86 86),(R Z4855 u72 72),Z7773,(R Z1074 u86 86)⟩,⟨Z2028,(R Z5521 u90 90),Z2028,Z2028⟩,⟨(R u49 Z2707 49),Z6252,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u76 Z489 76),Z3660,Z7069,(R u76 Z489 76)⟩,⟨Z1366,(R Z5163 u102 102),Z1366,Z1366⟩,⟨Z2143,Z5783,Z2143,Z2143⟩,⟨Z2912,Z6571,Z2912,Z2912⟩⟩,⟨⟨Z710,Z3794,(R Z7233 u108 108),Z710⟩,⟨Z1516,Z5294,Z1516,Z1516⟩,⟨Z2348,(R Z5958 u68 68),Z2348,Z2348⟩,⟨Z3091,(R Z6679 u108 108),Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3266 63),(R Z6818 u68 68),(R u65 Z28 65)⟩,⟨Z961,(R Z4757 u72 72),Z7622,Z961⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R Z5396 u22 22) u86 86),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨Z2594,(R Z6150 u108 108),Z2594,Z2594⟩⟩,⟨⟨(R u15 Z309 15),Z3521,Z6968,(R u15 Z309 15)⟩,⟨(R u24 Z1191 24),(R Z4880 u72 72),Z7805,(R u24 Z1191 24)⟩,⟨Z2044,(R Z5577 u90 90),Z2044,Z2044⟩,⟨Z2765,Z6290,Z2765,Z2765⟩⟩,⟨⟨(R u79 Z551 79),Z3690,Z7119,(R u79 Z551 79)⟩,⟨Z1398,Z5188,Z1398,Z1398⟩,⟨Z2181,(R Z5802 u102 102),Z2181,Z2181⟩,⟨Z2961,Z6596,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z730 15),Z3837,Z7272,(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5322 u22 22) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2365,(R Z5996 u68 68),Z2365,Z2365⟩,⟨Z3124,Z6707,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3327,(R Z6853 u68 68),(R u1 Z91 1)⟩,⟨Z980,(R (R (R Z4786 u22 22) u72 72) u86 86),Z7663,Z980⟩,⟨(R (R Z1920 u97 97) u102 102),(R (R Z5413 u22 22) u86 86),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨Z2647,Z6176,Z2647,Z2647⟩⟩,⟨⟨(R u24 Z370 24),Z3566,Z7005,(R u24 Z370 24)⟩,⟨Z1274,(R (R Z5073 u22 22) u86 86),Z7829,Z1274⟩,⟨Z2073,(R Z5708 u102 102),Z2073,Z2073⟩,⟨(R u63 Z2820 63),Z6407,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z634 15),Z3725,Z7157,(R u15 Z634 15)⟩,⟨Z1438,(R (R Z5207 u22 22) u86 86),Z1438,Z1438⟩,⟨Z2245,Z5825,Z2245,Z2245⟩,⟨Z2992,Z6623,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z752 79),Z3873,Z7330,(R u79 Z752 79)⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u114 114),(R (R (R Z5338 u22 22) u86 86) u90 90),(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u114 114),(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u114 114)⟩,⟨Z2393,(R Z6026 u68 68),Z2393,Z2393⟩,⟨Z3182,(R Z6732 u68 68),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3397,(R Z6878 u68 68),(R Z167 u12 12)⟩,⟨(R (R Z1019 u68 68) u88 88),(R Z4803 u72 72),Z7709,(R (R Z1019 u68 68) u88 88)⟩,⟨Z1978,Z5458,Z1978,Z1978⟩,⟨Z2680,Z6219,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z446 65),Z3613,Z7035,(R u65 Z446 65)⟩,⟨Z1300,(R Z5103 u90 90),Z1300,Z1300⟩,⟨Z2112,Z5748,Z2112,Z2112⟩,⟨(R u24 Z2866 24),Z6480,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z690,Z3749,Z7185,Z690⟩,⟨Z1483,Z5254,Z1483,Z1483⟩,⟨Z2315,Z5857,Z2315,Z2315⟩,⟨(R u127 Z3045 127),(R Z6654 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4039 u72 72),(R Z7482 u108 108),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1788,(R (R (R Z5364 u22 22) u86 86) u102 102),Z1788,Z1788⟩,⟨Z2465,Z6076,Z2465,Z2465⟩,⟨Z3212,(R Z6752 u68 68),Z3212,Z3212⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u127 Z3253 127),(R Z6791 u68 68),(R u1 Z8 1)⟩,⟨Z927,Z4515,(R Z7607 u108 108),Z927⟩,⟨Z1828,(R (R (R Z5384 u22 22) u86 86) u102 102),Z1828,Z1828⟩,⟨(R u113 Z2530 113),Z6117,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨Z262,Z3489,Z6916,Z262⟩,⟨(R u24 Z1136 24),(R Z4860 u72 72),Z7781,(R u24 Z1136 24)⟩,⟨Z2032,(R Z5538 u90 90),Z2032,Z2032⟩,⟨(R u113 Z2731 113),Z6264,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u76 Z500 76),Z3666,Z7096,(R u76 Z500 76)⟩,⟨Z1375,Z5172,Z1375,Z1375⟩,⟨Z2152,(R Z5790 u102 102),Z2152,Z2152⟩,⟨(R u49 Z2921 49),Z6579,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z714,Z3800,Z7241,Z714⟩,⟨Z1536,Z5307,Z1536,Z1536⟩,⟨Z2352,(R Z5963 u68 68),Z2352,Z2352⟩,⟨Z3095,(R Z6686 u108 108),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u63 Z3270 63),(R Z6826 u68 68),(R u1 Z37 1)⟩,⟨Z967,(R (R (R Z4768 u22 22) u72 72) u86 86),Z7627,Z967⟩,⟨Z1886,(R (R Z5400 u22 22) u86 86),Z1886,Z1886⟩,⟨(R u49 Z2606 49),Z6156,(R u49 Z2606 49),(R u49 Z2606 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3546,(R Z6977 u108 108),(R u79 Z340 79)⟩,⟨(R u24 Z1201 24),(R Z4889 u72 72),Z7816,(R u24 Z1201 24)⟩,⟨Z2048,Z5605,Z2048,Z2048⟩,⟨(R Z2776 u22 22),Z6316,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u76 Z594 76),Z3696,(R Z7123 u108 108),(R u76 Z594 76)⟩,⟨Z1405,(R (R Z5195 u22 22) u86 86),Z1405,Z1405⟩,⟨Z2191,(R Z5806 u102 102),Z2191,Z2191⟩,⟨Z2977,Z6603,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z737 15),Z3847,Z7277,(R u15 Z737 15)⟩,⟨Z1606,(R (R Z5326 u22 22) u86 86),Z1606,Z1606⟩,⟨Z2369,(R Z6004 u68 68),Z2369,Z2369⟩,⟨(R u63 Z3140 63),(R Z6713 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3351,(R Z6862 u68 68),(R u65 Z126 65)⟩,⟨Z984,(R (R (R (R Z4790 u22 22) u72 72) u86 86) u102 102),(R Z7668 u108 108),Z984⟩,⟨Z1927,(R (R Z5417 u22 22) u86 86),Z1927,Z1927⟩,⟨Z2664,Z6198,Z2664,Z2664⟩⟩,⟨⟨(R u1 Z408 1),Z3575,Z7013,(R u1 Z408 1)⟩,⟨(R Z1286 u90 90),(R (R Z5077 u22 22) u86 86),Z7837,(R Z1286 u90 90)⟩,⟨(R (R Z2080 u72 72) u102 102),(R Z5720 u102 102),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u127 Z2834 127),(R Z6430 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z648 79),Z3730,(R Z7164 u108 108),(R u79 Z648 79)⟩,⟨Z1447,Z5219,Z1447,Z1447⟩,⟨Z2253,Z5833,Z2253,Z2253⟩,⟨(R Z3012 u114 114),Z6631,(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R u79 Z757 79),Z3878,Z7377,(R u79 Z757 79)⟩,⟨(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u114 114),(R (R (R Z5343 u22 22) u86 86) u102 102),(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u114 114),(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u114 114)⟩,⟨(R Z2399 u102 102),Z6032,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3196,(R Z6737 u68 68),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3413,(R Z6882 u68 68),(R u1 Z211 1)⟩,⟨Z1023,(R Z4810 u72 72),Z7717,Z1023⟩,⟨Z2004,(R Z5464 u102 102),Z2004,Z2004⟩,⟨Z2690,Z6224,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z452 65),Z3618,Z7040,(R u65 Z452 65)⟩,⟨Z1304,Z5138,Z1304,Z1304⟩,⟨Z2121,(R Z5756 u102 102),Z2121,Z2121⟩,⟨(R u24 Z2875 24),Z6491,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z694,Z3760,Z7216,Z694⟩,⟨Z1496,(R Z5268 u102 102),Z1496,Z1496⟩,⟨Z2326,Z5864,Z2326,Z2326⟩,⟨(R u127 Z3056 127),Z6660,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4174,(R Z7573 u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1797,(R (R Z5368 u22 22) u86 86),Z1797,Z1797⟩,⟨Z2479,(R Z6083 u108 108),Z2479,Z2479⟩,⟨Z3222,(R Z6757 u68 68),Z3222,Z3222⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3257 127),(R Z6809 u68 68),(R u1 Z18 1)⟩,⟨Z940,(R Z4606 u102 102),Z7612,Z940⟩,⟨Z1838,(R (R (R Z5388 u22 22) u86 86) u102 102),Z1838,Z1838⟩,⟨(R u113 Z2536 113),Z6135,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R Z273 u22 22),Z3496,Z6929,(R Z273 u22 22)⟩,⟨(R Z1177 u88 88),(R (R Z4869 u72 72) u102 102),(R Z7790 u108 108),(R Z1177 u88 88)⟩,⟨Z2036,(R (R Z5552 u90 90) u102 102),Z2036,Z2036⟩,⟨(R u113 Z2739 113),Z6272,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z524 15),Z3675,Z7101,(R u15 Z524 15)⟩,⟨Z1388,Z5179,Z1388,Z1388⟩,⟨(R u98 Z2167 98),(R Z5794 u102 102),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R u113 Z2943 113),(R Z6584 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z718,Z3814,Z7247,Z718⟩,⟨(R Z1549 u90 90),(R (R Z5314 u22 22) u86 86),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2357,(R Z5972 u68 68),Z2357,Z2357⟩,⟨Z3101,Z6692,Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3317,(R (R Z6834 u68 68) u108 108),(R u1 Z43 1)⟩,⟨Z972,(R (R Z4775 u72 72) u102 102),(R Z7638 u108 108),Z972⟩,⟨Z1896,(R (R Z5404 u22 22) u86 86),Z1896,Z1896⟩,⟨(R u113 Z2623 113),Z6164,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3551,Z6983,(R u79 Z346 79)⟩,⟨(R u24 (R Z1205 u22 22) 24),(R Z4894 u72 72),Z7820,(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2052,Z5641,Z2052,Z2052⟩,⟨Z2781,(R Z6331 u108 108),Z2781,Z2781⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z3703,Z7127,(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨(R Z1418 u12 12),(R (R (R Z5199 u22 22) u86 86) u102 102),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2231,(R Z5811 u102 102),Z2231,Z2231⟩,⟨Z2983,(R Z6610 u108 108),Z2983,Z2983⟩⟩,⟨⟨(R u79 Z744 79),Z3859,(R Z7284 u108 108),(R u79 Z744 79)⟩,⟨(R Z1653 u88 88),(R (R (R Z5330 u22 22) u86 86) u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2377,(R (R Z6012 u68 68) u108 108),Z2377,Z2377⟩,⟨(R u127 Z3154 127),(R Z6720 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3359,(R Z6866 u68 68),(R u65 Z130 65)⟩,⟨(R u24 Z989 24),(R (R (R Z4794 u22 22) u72 72) u86 86),Z7676,(R u24 Z989 24)⟩,⟨Z1934,(R Z5424 u90 90),Z1934,Z1934⟩,⟨Z2668,Z6204,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z423 1),Z3581,Z7020,(R u1 Z423 1)⟩,⟨Z1292,(R (R Z5081 u22 22) u86 86),(R Z7846 u108 108),Z1292⟩,⟨Z2084,Z5729,Z2084,Z2084⟩,⟨(R u127 Z2846 127),Z6445,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z659 79),Z3738,Z7169,(R u79 Z659 79)⟩,⟨Z1469,(R Z5224 u90 90),Z1469,Z1469⟩,⟨Z2263,Z5841,Z2263,Z2263⟩,⟨(R (R Z3017 u90 90) u114 114),(R Z6636 u108 108),(R (R Z3017 u90 90) u114 114),(R (R Z3017 u90 90) u114 114)⟩⟩,⟨⟨(R u15 Z762 15),Z3882,(R Z7389 u108 108),(R u15 Z762 15)⟩,⟨Z1772,(R (R Z5350 u22 22) u86 86),Z1772,Z1772⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6043,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3200,(R (R Z6743 u68 68) u108 108),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3420,Z6894,(R u65 Z226 65)⟩,⟨Z1049,(R (R Z4822 u72 72) u90 90),(R Z7723 u108 108),Z1049⟩,⟨Z2010,Z5496,Z2010,Z2010⟩,⟨(R Z2694 u114 114),Z6231,(R Z2694 u114 114),(R Z2694 u114 114)⟩⟩,⟨⟨Z478,Z3644,Z7046,Z478⟩,⟨Z1308,Z5152,Z1308,Z1308⟩,⟨(R Z2133 u97 97),Z5768,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2888,Z6504,Z2888,Z2888⟩⟩,⟨⟨Z702,Z3764,Z7221,Z702⟩,⟨Z1501,(R Z5277 u102 102),Z1501,Z1501⟩,⟨Z2330,Z5871,Z2330,Z2330⟩,⟨(R u127 Z3063 127),Z6668,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4254 u22 22) u86 86),Z7584,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1808,(R (R Z5372 u22 22) u86 86),Z1808,Z1808⟩,⟨(R Z2504 u128 128),Z6091,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨(R Z3226 u128 128),(R Z6762 u68 68),(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3261 127),(R (R Z6813 u68 68) u108 108),(R u65 Z22 65)⟩,⟨Z950,Z4658,Z7617,Z950⟩,⟨(R u98 Z1845 98),(R (R Z5392 u22 22) u86 86),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u49 Z2545 49),Z6143,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),Z3505,Z6959,(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨(R u24 Z1187 24),(R (R Z4873 u72 72) u102 102),Z7796,(R u24 Z1187 24)⟩,⟨Z2040,(R Z5568 u90 90),Z2040,Z2040⟩,⟨Z2750,Z6280,Z2750,Z2750⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3684,Z7105,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1393,Z5183,Z1393,Z1393⟩,⟨(R u98 Z2171 98),(R Z5798 u102 102),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R u113 Z2953 113),Z6590,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z722,Z3828,Z7264,Z722⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5318 u22 22) u86 86) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2361,(R Z5982 u68 68),Z2361,Z2361⟩,⟨(R Z3119 u128 128),Z6700,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3323,(R Z6848 u68 68),(R u65 Z69 65)⟩,⟨(R u24 Z976 24),(R Z4781 u72 72),(R Z7655 u108 108),(R u24 Z976 24)⟩,⟨Z1913,(R (R Z5408 u22 22) u86 86),Z1913,Z1913⟩,⟨(R u113 Z2634 113),Z6170,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z364,Z3560,Z6989,Z364⟩,⟨Z1236,(R Z4899 u72 72),(R Z7825 u108 108),Z1236⟩,⟨Z2056,(R Z5663 u102 102),Z2056,Z2056⟩,⟨(R (R (R Z2804 u86 86) u102 102) u114 114),Z6340,(R (R (R Z2804 u86 86) u102 102) u114 114),(R (R (R Z2804 u86 86) u102 102) u114 114)⟩⟩,⟨⟨(R u15 Z621 15),Z3716,Z7151,(R u15 Z621 15)⟩,⟨(R u76 Z1428 76),(R (R Z5203 u22 22) u86 86),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R Z2240 u108 108),(R Z5816 u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2988,Z6616,Z2988,Z2988⟩⟩,⟨⟨(R u79 Z748 79),Z3863,Z7291,(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5334 u22 22) u86 86) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2384,(R Z6018 u68 68),Z2384,Z2384⟩,⟨(R u127 Z3165 127),(R Z6727 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3376,(R (R Z6874 u68 68) u108 108),(R Z163 u12 12)⟩,⟨Z1005,(R (R (R Z4798 u22 22) u72 72) u86 86),Z7682,Z1005⟩,⟨Z1944,Z5440,Z1944,Z1944⟩,⟨Z2672,Z6212,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z434 65),Z3591,(R Z7029 u108 108),(R u65 Z434 65)⟩,⟨Z1296,(R (R Z5085 u22 22) u86 86),Z7852,Z1296⟩,⟨Z2107,Z5740,Z2107,Z2107⟩,⟨(R u127 Z2852 127),Z6460,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z682,Z3743,Z7176,Z682⟩,⟨Z1479,Z5243,Z1479,Z1479⟩,⟨(R Z2267 u12 12),Z5848,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u63 Z3024 63),Z6644,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z3886,Z7416,(R u79 (R u76 Z785 76) 79)⟩,⟨Z1784,(R (R Z5359 u22 22) u86 86),Z1784,Z1784⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6068,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3208,(R Z6747 u68 68),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3455,Z6904,(R u65 Z237 65)⟩,⟨Z1069,(R Z4836 u72 72),Z7729,Z1069⟩,⟨Z2022,(R Z5514 u90 90),Z2022,Z2022⟩,⟨(R Z2699 u114 114),Z6244,(R Z2699 u114 114),(R Z2699 u114 114)⟩⟩,⟨⟨(R Z483 u12 12),Z3651,Z7052,(R Z483 u12 12)⟩,⟨Z1341,(R Z5158 u102 102),Z1341,Z1341⟩,⟨Z2137,Z5775,Z2137,Z2137⟩,⟨(R (R Z2907 u88 88) u128 128),Z6519,(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨Z706,Z3771,Z7225,Z706⟩,⟨Z1507,(R Z5282 u102 102),Z1507,Z1507⟩,⟨Z2343,Z5911,Z2343,Z2343⟩,⟨Z3082,(R Z6674 u108 108),Z3082,Z3082⟩⟩,⟨⟨(R Z886 u22 22),(R (R Z4271 u22 22) u86 86),Z7598,(R Z886 u22 22)⟩,⟨(R Z1815 u97 97),(R (R Z5376 u22 22) u86 86),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2511 49),Z6099,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3233 63),(R (R Z6774 u68 68) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u63 Z3239 63),(R Z6784 u68 68),(R u1 Z4 1)⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),(R (R Z4303 u22 22) u86 86),Z7604,(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨Z1825,(R (R Z5381 u22 22) u86 86),Z1825,Z1825⟩,⟨(R u49 Z2518 49),Z6108,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨Z249,Z3463,(R Z6912 u108 108),Z249⟩,⟨Z1075,(R Z4856 u72 72),Z7776,Z1075⟩,⟨Z2029,(R Z5531 u90 90),Z2029,Z2029⟩,⟨(R u49 Z2717 49),Z6258,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z492,Z3661,Z7071,Z492⟩,⟨Z1369,(R Z5164 u102 102),Z1369,Z1369⟩,⟨Z2146,Z5784,Z2146,Z2146⟩,⟨(R u49 Z2914 49),Z6572,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z711,Z3795,Z7235,Z711⟩,⟨Z1519,Z5296,Z1519,Z1519⟩,⟨Z2349,(R Z5959 u68 68),Z2349,Z2349⟩,⟨Z3092,(R Z6680 u108 108),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),(R u63 Z3267 63),(R Z6820 u68 68),(R (R u65 Z34 65) u97 97)⟩,⟨Z964,(R Z4760 u72 72),(R Z7623 u108 108),Z964⟩,⟨Z1871,(R (R Z5397 u22 22) u86 86),Z1871,Z1871⟩,⟨(R u49 Z2595 49),(R Z6151 u108 108),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u15 Z317 15),Z3524,Z6970,(R u15 Z317 15)⟩,⟨(R u24 Z1192 24),(R Z4881 u72 72),(R Z7809 u108 108),(R u24 Z1192 24)⟩,⟨Z2045,(R Z5581 u90 90),Z2045,Z2045⟩,⟨Z2767,Z6291,Z2767,Z2767⟩⟩,⟨⟨(R u79 Z555 79),Z3691,Z7120,(R u79 Z555 79)⟩,⟨Z1399,Z5189,Z1399,Z1399⟩,⟨(R u98 Z2182 98),(R Z5803 u102 102),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z2965,Z6598,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z731 15),Z3841,(R Z7273 u108 108),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5323 u22 22) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2366,(R Z5999 u68 68),Z2366,Z2366⟩,⟨(R u63 Z3125 63),Z6708,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3328,(R Z6854 u68 68),(R u1 Z92 1)⟩,⟨(R u24 Z981 24),(R (R (R Z4787 u22 22) u72 72) u86 86),Z7664,(R u24 Z981 24)⟩,⟨(R (R Z1922 u97 97) u102 102),(R (R Z5414 u22 22) u86 86),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨Z2652,Z6182,Z2652,Z2652⟩⟩,⟨⟨(R u24 Z372 24),Z3569,Z7006,(R u24 Z372 24)⟩,⟨(R Z1282 u90 90),(R (R (R Z5074 u22 22) u86 86) u90 90),Z7831,(R Z1282 u90 90)⟩,⟨(R Z2077 u102 102),Z5714,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u63 Z2823 63),Z6414,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u79 Z645 79),Z3726,Z7160,(R u79 Z645 79)⟩,⟨(R u76 Z1439 76),(R Z5208 u90 90),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2247,Z5826,Z2247,Z2247⟩,⟨Z2994,Z6624,Z2994,Z2994⟩⟩,⟨⟨(R u79 Z753 79),Z3874,Z7331,(R u79 Z753 79)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R (R Z5339 u22 22) u86 86) u90 90),(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R Z2395 u102 102),(R Z6027 u68 68),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3188,(R Z6733 u68 68),Z3188,Z3188⟩⟩⟩,⟨⟨⟨Z194,Z3399,(R Z6879 u68 68),Z194⟩,⟨(R Z1020 u68 68),(R Z4806 u72 72),(R Z7713 u108 108),(R Z1020 u68 68)⟩,⟨Z1999,Z5460,Z1999,Z1999⟩,⟨Z2681,Z6220,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z447 65),Z3614,Z7036,(R u65 Z447 65)⟩,⟨Z1301,(R Z5104 u90 90),Z1301,Z1301⟩,⟨Z2113,Z5750,Z2113,Z2113⟩,⟨Z2871,Z6482,Z2871,Z2871⟩⟩,⟨⟨Z691,Z3756,Z7189,Z691⟩,⟨Z1492,Z5257,Z1492,Z1492⟩,⟨Z2316,Z5858,Z2316,Z2316⟩,⟨(R u127 Z3049 127),(R Z6655 u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4126 u22 22) u86 86),Z7567,(R u79 Z794 79)⟩,⟨Z1789,(R (R Z5365 u22 22) u86 86),Z1789,Z1789⟩,⟨Z2475,Z6079,Z2475,Z2475⟩,⟨Z3213,(R Z6753 u68 68),Z3213,Z3213⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3254 127),(R Z6792 u68 68),(R u1 Z9 1)⟩,⟨Z934,Z4543,Z7608,Z934⟩,⟨Z1835,(R (R (R Z5385 u22 22) u86 86) u102 102),Z1835,Z1835⟩,⟨(R u113 Z2531 113),Z6119,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3491,Z6919,(R Z268 u22 22)⟩,⟨Z1167,(R Z4864 u72 72),Z7784,Z1167⟩,⟨Z2033,(R Z5539 u90 90),Z2033,Z2033⟩,⟨(R u113 Z2732 113),Z6266,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z503,Z3668,Z7098,Z503⟩,⟨Z1376,Z5173,Z1376,Z1376⟩,⟨Z2155,(R Z5791 u102 102),Z2155,Z2155⟩,⟨(R u49 Z2932 49),Z6580,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z715,Z3810,(R Z7243 u108 108),Z715⟩,⟨Z1542,Z5308,Z1542,Z1542⟩,⟨Z2353,(R Z5964 u68 68),Z2353,Z2353⟩,⟨Z3096,(R Z6687 u108 108),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u63 Z3271 63),(R Z6827 u68 68),(R u1 Z38 1)⟩,⟨Z969,(R Z4769 u72 72),Z7629,Z969⟩,⟨Z1892,(R (R Z5401 u22 22) u86 86),Z1892,Z1892⟩,⟨(R u49 Z2610 49),Z6159,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3547,Z6978,(R u79 Z341 79)⟩,⟨(R u24 Z1202 24),(R Z4890 u72 72),Z7817,(R u24 Z1202 24)⟩,⟨Z2049,Z5606,Z2049,Z2049⟩,⟨(R Z2777 u22 22),Z6323,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u76 Z603 76),Z3697,Z7124,(R u76 Z603 76)⟩,⟨Z1407,(R (R Z5196 u22 22) u86 86),Z1407,Z1407⟩,⟨Z2212,(R Z5807 u102 102),Z2212,Z2212⟩,⟨Z2978,Z6604,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z741 15),Z3848,Z7280,(R u15 Z741 15)⟩,⟨(R u24 Z1617 24),(R (R (R Z5327 u22 22) u86 86) u90 90),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2370,(R Z6007 u68 68),Z2370,Z2370⟩,⟨(R u127 Z3151 127),(R Z6714 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3352,(R Z6863 u68 68),(R u65 Z127 65)⟩,⟨Z986,(R (R (R Z4791 u22 22) u72 72) u86 86),Z7669,Z986⟩,⟨Z1928,(R Z5418 u90 90),Z1928,Z1928⟩,⟨Z2665,Z6199,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z411 1),Z3577,(R Z7017 u108 108),(R u1 Z411 1)⟩,⟨Z1287,(R (R Z5078 u22 22) u86 86),Z7841,Z1287⟩,⟨(R Z2081 u72 72),(R Z5721 u102 102),(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u127 Z2837 127),(R Z6431 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z656 79),Z3732,(R Z7165 u108 108),(R u79 Z656 79)⟩,⟨Z1452,Z5220,Z1452,Z1452⟩,⟨Z2254,Z5835,Z2254,Z2254⟩,⟨(R (R Z3013 u90 90) u114 114),Z6632,(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨Z758,Z3879,(R Z7378 u108 108),Z758⟩,⟨Z1765,(R (R Z5345 u22 22) u86 86),Z1765,Z1765⟩,⟨(R Z2400 u102 102),Z6035,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3197,(R Z6739 u68 68),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3415,(R Z6883 u68 68),(R u1 Z213 1)⟩,⟨Z1038,(R Z4811 u72 72),(R Z7718 u108 108),Z1038⟩,⟨Z2006,Z5470,Z2006,Z2006⟩,⟨Z2691,Z6227,Z2691,Z2691⟩⟩,⟨⟨Z455,Z3619,Z7041,Z455⟩,⟨Z1305,Z5143,Z1305,Z1305⟩,⟨Z2122,(R Z5757 u102 102),Z2122,Z2122⟩,⟨(R u24 Z2878 24),Z6492,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z695,Z3761,Z7218,Z695⟩,⟨Z1497,Z5271,Z1497,Z1497⟩,⟨Z2327,Z5865,Z2327,Z2327⟩,⟨(R u127 Z3057 127),Z6663,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4189 u22 22) u86 86),Z7577,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1798,(R (R Z5369 u22 22) u86 86),Z1798,Z1798⟩,⟨Z2495,(R Z6084 u108 108),Z2495,Z2495⟩,⟨Z3223,(R (R Z6759 u68 68) u108 108),Z3223,Z3223⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u127 Z3258 127),(R Z6810 u68 68),(R u65 Z19 65)⟩,⟨Z941,Z4626,(R Z7613 u108 108),Z941⟩,⟨(R Z1839 u34 34),(R (R (R Z5389 u22 22) u86 86) u102 102),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R (R u113 (R Z2540 u97 97) 113) u114 114),Z6136,(R (R u113 (R Z2540 u97 97) 113) u114 114),(R (R u113 (R Z2540 u97 97) 113) u114 114)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z3498,Z6931,(R (R Z294 u72 72) u86 86)⟩,⟨(R Z1179 u88 88),(R (R Z4870 u72 72) u102 102),Z7791,(R Z1179 u88 88)⟩,⟨Z2037,(R Z5562 u90 90),Z2037,Z2037⟩,⟨(R u113 Z2743 113),(R Z6274 u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z525 15),Z3680,(R Z7102 u108 108),(R u15 Z525 15)⟩,⟨Z1389,Z5180,Z1389,Z1389⟩,⟨Z2168,(R Z5795 u102 102),Z2168,Z2168⟩,⟨(R u113 Z2946 113),Z6587,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z719,Z3816,Z7258,Z719⟩,⟨(R Z1550 u86 86),(R (R Z5315 u22 22) u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2358,(R Z5978 u68 68),Z2358,Z2358⟩,⟨Z3106,Z6695,Z3106,Z3106⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3318,(R Z6835 u68 68),(R u65 Z66 65)⟩,⟨Z973,(R Z4776 u72 72),Z7640,Z973⟩,⟨Z1897,(R (R Z5405 u22 22) u86 86),Z1897,Z1897⟩,⟨(R u113 Z2624 113),Z6166,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3553,Z6984,(R Z349 u72 72)⟩,⟨(R u24 (R Z1206 u22 22) 24),(R Z4895 u72 72),Z7822,(R u24 (R Z1206 u22 22) 24)⟩,⟨Z2053,Z5648,Z2053,Z2053⟩,⟨(R (R Z2800 u102 102) u114 114),(R Z6332 u108 108),(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z3704,Z7142,(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1425,(R (R Z5200 u22 22) u86 86),Z1425,Z1425⟩,⟨(R Z2236 u108 108),(R Z5812 u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2984,(R Z6611 u108 108),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z745 79),Z3860,(R Z7286 u108 108),(R u79 Z745 79)⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R (R (R Z5331 u22 22) u86 86) u90 90) u102 102),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2378,(R Z6015 u68 68),Z2378,Z2378⟩,⟨(R u127 Z3162 127),(R Z6722 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3372,(R Z6868 u68 68),(R Z139 u68 68)⟩,⟨Z990,(R (R (R Z4795 u22 22) u72 72) u86 86),(R Z7679 u108 108),Z990⟩,⟨Z1938,(R Z5428 u90 90),Z1938,Z1938⟩,⟨Z2669,Z6207,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z424 1),Z3582,Z7024,(R u1 Z424 1)⟩,⟨Z1293,(R (R Z5082 u22 22) u86 86),(R Z7847 u108 108),Z1293⟩,⟨Z2096,Z5735,Z2096,Z2096⟩,⟨(R u127 Z2847 127),Z6446,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z660 79),Z3739,Z7171,(R u79 Z660 79)⟩,⟨Z1470,(R Z5225 u90 90),Z1470,Z1470⟩,⟨(R Z2264 u12 12),Z5843,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3018,Z6639,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z766 15),Z3883,(R Z7391 u108 108),(R u15 Z766 15)⟩,⟨Z1773,(R (R Z5351 u22 22) u86 86),Z1773,Z1773⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6051,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3201,(R Z6744 u68 68),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3451,(R Z6896 u108 108),(R u65 Z227 65)⟩,⟨Z1063,(R (R Z4823 u72 72) u90 90),(R Z7724 u108 108),Z1063⟩,⟨Z2015,Z5503,Z2015,Z2015⟩,⟨(R Z2695 u114 114),Z6232,(R Z2695 u114 114),(R Z2695 u114 114)⟩⟩,⟨⟨(R Z480 u12 12),Z3645,(R Z7048 u108 108),(R Z480 u12 12)⟩,⟨Z1310,Z5153,Z1310,Z1310⟩,⟨(R Z2134 u97 97),Z5770,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨Z2891,Z6507,Z2891,Z2891⟩⟩,⟨⟨Z703,Z3765,(R Z7222 u108 108),Z703⟩,⟨Z1503,(R Z5279 u102 102),Z1503,Z1503⟩,⟨Z2338,Z5872,Z2338,Z2338⟩,⟨Z3068,Z6670,Z3068,Z3068⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4259 u22 22) u86 86) u90 90),Z7585,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1812 u97 97),(R (R (R Z5373 u22 22) u86 86) u102 102),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R (R Z2505 u108 108) u128 128),Z6092,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨(R Z3227 u128 128),(R Z6763 u68 68),(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3262 127),(R Z6814 u68 68),(R u65 Z24 65)⟩,⟨Z951,Z4678,(R Z7618 u108 108),Z951⟩,⟨(R u98 Z1847 98),(R (R Z5393 u22 22) u86 86),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u49 Z2546 49),Z6144,(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3506,Z6960,(R (R Z298 u86 86) u102 102)⟩,⟨(R u24 Z1188 24),(R (R Z4875 u72 72) u102 102),(R Z7798 u108 108),(R u24 Z1188 24)⟩,⟨Z2041,(R Z5569 u90 90),Z2041,Z2041⟩,⟨Z2753,Z6282,Z2753,Z2753⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3686,Z7106,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1394,Z5185,Z1394,Z1394⟩,⟨Z2172,(R Z5799 u102 102),Z2172,Z2172⟩,⟨(R u113 Z2955 113),Z6591,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z723,Z3829,(R Z7267 u108 108),Z723⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5319 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2362,(R Z5987 u68 68),Z2362,Z2362⟩,⟨(R (R Z3120 u108 108) u128 128),Z6703,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3324,(R Z6849 u68 68),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u24 Z977 24),(R Z4782 u72 72),Z7657,(R u24 Z977 24)⟩,⟨Z1917,(R (R Z5409 u22 22) u86 86),Z1917,Z1917⟩,⟨(R u113 Z2635 113),Z6171,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u24 Z365 24),Z3561,Z6990,(R u24 Z365 24)⟩,⟨Z1259,(R Z4900 u72 72),(R Z7826 u108 108),Z1259⟩,⟨Z2061,(R Z5673 u102 102),Z2061,Z2061⟩,⟨(R (R (R Z2805 u86 86) u102 102) u114 114),Z6347,(R (R (R Z2805 u86 86) u102 102) u114 114),(R (R (R Z2805 u86 86) u102 102) u114 114)⟩⟩,⟨⟨(R u15 Z622 15),Z3719,(R Z7153 u108 108),(R u15 Z622 15)⟩,⟨Z1429,(R (R Z5204 u22 22) u86 86),Z1429,Z1429⟩,⟨Z2241,Z5819,Z2241,Z2241⟩,⟨Z2989,Z6618,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z749 79),Z3864,Z7292,(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5335 u22 22) u86 86) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2386,(R Z6019 u68 68),Z2386,Z2386⟩,⟨(R u127 Z3166 127),(R Z6728 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨Z164,Z3378,(R (R Z6875 u68 68) u108 108),Z164⟩,⟨Z1011,(R (R Z4799 u72 72) u90 90),Z7687,Z1011⟩,⟨(R Z1945 u34 34),Z5444,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2673,(R Z6214 u108 108),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z437 65),Z3593,(R Z7030 u108 108),(R u65 Z437 65)⟩,⟨Z1297,(R (R Z5086 u22 22) u86 86),Z1297,Z1297⟩,⟨Z2108,Z5741,Z2108,Z2108⟩,⟨Z2859,Z6467,Z2859,Z2859⟩⟩,⟨⟨Z686,Z3745,Z7181,Z686⟩,⟨Z1480,Z5245,Z1480,Z1480⟩,⟨Z2295,Z5853,Z2295,Z2295⟩,⟨(R u63 Z3025 63),Z6647,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z787 79),(R (R (R Z3986 u22 22) u72 72) u86 86),(R Z7418 u108 108),(R u79 Z787 79)⟩,⟨Z1785,(R (R Z5360 u22 22) u86 86),Z1785,Z1785⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6071,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3209,(R Z6748 u68 68),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3456,Z6905,(R u65 Z238 65)⟩,⟨(R Z1070 u86 86),(R Z4849 u72 72),Z7730,(R Z1070 u86 86)⟩,⟨Z2024,(R Z5517 u90 90),Z2024,Z2024⟩,⟨Z2700,Z6246,Z2700,Z2700⟩⟩,⟨⟨Z484,Z3652,Z7055,Z484⟩,⟨Z1343,(R Z5159 u102 102),Z1343,Z1343⟩,⟨Z2139,Z5777,Z2139,Z2139⟩,⟨(R (R Z2909 u88 88) u128 128),Z6523,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨Z707,Z3773,Z7226,Z707⟩,⟨Z1510,Z5288,Z1510,Z1510⟩,⟨Z2344,(R Z5955 u68 68),Z2344,Z2344⟩,⟨Z3085,(R Z6675 u108 108),Z3085,Z3085⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4274 u22 22) u86 86),Z7599,(R Z887 u22 22)⟩,⟨(R Z1817 u97 97),(R (R Z5377 u22 22) u86 86),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u49 Z2514 49),Z6100,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3234 63),(R Z6775 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3241 63),(R Z6785 u68 68),(R u1 Z5 1)⟩,⟨Z917,(R (R Z4310 u22 22) u86 86),Z7605,Z917⟩,⟨Z1826,(R (R (R Z5382 u22 22) u86 86) u102 102),Z1826,Z1826⟩,⟨(R u49 Z2522 49),Z6111,(R u49 Z2522 49),(R u49 Z2522 49)⟩⟩,⟨⟨Z251,Z3465,Z6913,Z251⟩,⟨Z1129,(R Z4857 u72 72),(R Z7777 u108 108),Z1129⟩,⟨Z2030,(R Z5532 u90 90),Z2030,Z2030⟩,⟨(R u49 Z2719 49),Z6259,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u76 Z496 76),Z3663,Z7081,(R u76 Z496 76)⟩,⟨Z1370,Z5168,Z1370,Z1370⟩,⟨Z2148,Z5788,Z2148,Z2148⟩,⟨(R u49 Z2917 49),Z6575,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z712,Z3797,Z7236,Z712⟩,⟨Z1529,Z5299,Z1529,Z1529⟩,⟨Z2350,(R Z5960 u68 68),Z2350,Z2350⟩,⟨Z3093,(R Z6682 u108 108),Z3093,Z3093⟩⟩⟩,⟨⟨⟨Z35,(R u63 Z3268 63),(R Z6822 u68 68),Z35⟩,⟨Z965,(R Z4764 u72 72),(R Z7624 u108 108),Z965⟩,⟨Z1873,(R (R Z5398 u22 22) u86 86),Z1873,Z1873⟩,⟨(R u49 Z2597 49),(R Z6152 u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3525,Z6973,(R u15 Z318 15)⟩,⟨(R u24 Z1199 24),(R Z4883 u72 72),(R Z7810 u108 108),(R u24 Z1199 24)⟩,⟨Z2046,Z5601,Z2046,Z2046⟩,⟨Z2774,Z6292,Z2774,Z2774⟩⟩,⟨⟨(R u79 Z556 79),Z3692,Z7121,(R u79 Z556 79)⟩,⟨Z1401,(R (R Z5193 u22 22) u86 86),Z1401,Z1401⟩,⟨(R Z2185 u108 108),(R Z5804 u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2966,Z6599,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z732 15),Z3842,Z7274,(R u15 Z732 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5324 u22 22) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2367,(R Z6000 u68 68),Z2367,Z2367⟩,⟨(R u63 Z3127 63),Z6711,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3342,(R Z6855 u68 68),(R u1 Z104 1)⟩,⟨(R u24 Z982 24),(R (R (R Z4788 u22 22) u72 72) u86 86),Z7666,(R u24 Z982 24)⟩,⟨(R Z1923 u97 97),(R (R Z5415 u22 22) u86 86),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2658,Z6186,Z2658,Z2658⟩⟩,⟨⟨Z375,Z3572,Z7009,Z375⟩,⟨(R Z1283 u90 90),(R (R Z5075 u22 22) u86 86),Z7832,(R Z1283 u90 90)⟩,⟨(R (R Z2078 u72 72) u102 102),Z5716,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u63 Z2824 63),Z6416,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z646 79),Z3727,Z7162,(R u79 Z646 79)⟩,⟨(R u76 Z1440 76),Z5209,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2248,Z5828,Z2248,Z2248⟩,⟨Z2997,Z6627,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z754 79),Z3875,Z7336,(R u79 Z754 79)⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u102 102) u114 114),(R (R Z5341 u22 22) u86 86),(R (R (R u98 (R Z1761 u97 97) 98) u102 102) u114 114),(R (R (R u98 (R Z1761 u97 97) 98) u102 102) u114 114)⟩,⟨(R Z2396 u102 102),(R Z6028 u68 68),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3194,(R Z6735 u68 68),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3403,(R Z6880 u68 68),(R u1 Z200 1)⟩,⟨(R (R Z1021 u68 68) u88 88),(R Z4807 u72 72),Z7714,(R (R Z1021 u68 68) u88 88)⟩,⟨Z2001,Z5461,Z2001,Z2001⟩,⟨Z2682,Z6222,Z2682,Z2682⟩⟩,⟨⟨(R u65 Z449 65),Z3615,Z7037,(R u65 Z449 65)⟩,⟨Z1302,(R Z5105 u90 90),Z1302,Z1302⟩,⟨Z2115,(R Z5753 u102 102),Z2115,Z2115⟩,⟨(R u24 Z2872 24),Z6483,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z692,Z3758,Z7201,Z692⟩,⟨Z1494,Z5265,Z1494,Z1494⟩,⟨Z2318,Z5859,Z2318,Z2318⟩,⟨(R u127 Z3050 127),(R Z6656 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4127 u22 22) u86 86),Z7569,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1791,(R (R Z5366 u22 22) u86 86),Z1791,Z1791⟩,⟨Z2477,Z6080,Z2477,Z2477⟩,⟨Z3220,(R Z6755 u68 68),Z3220,Z3220⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 Z3255 127),(R Z6806 u68 68),(R u1 Z12 1)⟩,⟨Z935,Z4574,Z7609,Z935⟩,⟨Z1836,(R (R (R Z5386 u22 22) u86 86) u102 102),Z1836,Z1836⟩,⟨(R u113 Z2533 113),Z6127,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R Z270 u22 22),Z3493,Z6925,(R Z270 u22 22)⟩,⟨Z1168,(R Z4865 u72 72),(R Z7787 u108 108),Z1168⟩,⟨Z2034,(R Z5541 u90 90),Z2034,Z2034⟩,⟨(R u113 Z2733 113),Z6267,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R Z510 u90 90),Z3670,Z7099,(R Z510 u90 90)⟩,⟨Z1377,Z5174,Z1377,Z1377⟩,⟨Z2159,(R Z5792 u102 102),Z2159,Z2159⟩,⟨Z2935,(R Z6582 u108 108),Z2935,Z2935⟩⟩,⟨⟨Z716,Z3811,Z7244,Z716⟩,⟨(R (R Z1547 u86 86) u90 90),Z5309,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨Z2355,(R Z5966 u68 68),Z2355,Z2355⟩,⟨Z3097,(R Z6688 u108 108),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u63 Z3272 63),(R Z6828 u68 68),(R u1 Z40 1)⟩,⟨Z970,(R Z4773 u72 72),Z7631,Z970⟩,⟨Z1893,(R (R Z5402 u22 22) u86 86),Z1893,Z1893⟩,⟨(R u113 Z2621 113),Z6160,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3548,Z6979,(R u79 Z343 79)⟩,⟨(R u24 (R Z1203 u22 22) 24),(R Z4891 u72 72),(R Z7818 u108 108),(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2050,Z5636,Z2050,Z2050⟩,⟨(R Z2778 u22 22),Z6324,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),Z3699,Z7125,(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1409,(R (R Z5197 u22 22) u86 86),Z1409,Z1409⟩,⟨Z2214,(R Z5809 u102 102),Z2214,Z2214⟩,⟨Z2980,Z6607,Z2980,Z2980⟩⟩,⟨⟨(R u79 Z742 79),Z3854,Z7282,(R u79 Z742 79)⟩,⟨Z1629,(R (R (R Z5328 u22 22) u86 86) u90 90),Z1629,Z1629⟩,⟨Z2371,(R (R Z6010 u68 68) u108 108),Z2371,Z2371⟩,⟨(R u127 Z3152 127),(R Z6718 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3353,(R (R Z6864 u68 68) u108 108),(R u65 Z128 65)⟩,⟨(R u24 Z987 24),(R (R (R Z4792 u22 22) u72 72) u86 86),Z7670,(R u24 Z987 24)⟩,⟨Z1932,(R Z5420 u90 90),Z1932,Z1932⟩,⟨Z2666,Z6200,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z414 1),Z3578,Z7018,(R u1 Z414 1)⟩,⟨Z1289,(R (R (R Z5079 u22 22) u86 86) u102 102),(R Z7843 u108 108),Z1289⟩,⟨(R (R Z2082 u72 72) u102 102),(R Z5722 u102 102),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u127 Z2840 127),Z6436,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z657 79),Z3733,(R Z7166 u108 108),(R u79 Z657 79)⟩,⟨Z1453,(R Z5222 u90 90),Z1453,Z1453⟩,⟨Z2256,Z5838,Z2256,Z2256⟩,⟨(R (R Z3015 u90 90) u114 114),(R Z6634 u108 108),(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨(R u15 Z760 15),Z3880,Z7379,(R u15 Z760 15)⟩,⟨Z1770,(R (R Z5348 u22 22) u86 86),Z1770,Z1770⟩,⟨Z2401,Z6036,Z2401,Z2401⟩,⟨Z3198,(R Z6740 u68 68),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3417,Z6884,(R u65 Z221 65)⟩,⟨(R Z1046 u22 22),(R (R Z4813 u72 72) u90 90),Z7720,(R Z1046 u22 22)⟩,⟨Z2007,(R Z5474 u102 102),Z2007,Z2007⟩,⟨Z2692,Z6228,Z2692,Z2692⟩⟩,⟨⟨Z459,Z3620,Z7042,Z459⟩,⟨Z1306,Z5144,Z1306,Z1306⟩,⟨(R Z2130 u97 97),(R Z5758 u102 102),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2880,Z6499,Z2880,Z2880⟩⟩,⟨⟨Z696,Z3762,Z7219,Z696⟩,⟨Z1499,Z5273,Z1499,Z1499⟩,⟨Z2328,Z5868,Z2328,Z2328⟩,⟨(R u127 Z3061 127),Z6664,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z4190 u22 22) u86 86),Z7581,(R u113 (R u65 Z847 65) 113)⟩,⟨Z1799,(R (R Z5370 u22 22) u86 86),Z1799,Z1799⟩,⟨(R (R Z2501 u108 108) u128 128),Z6087,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨(R Z3224 u128 128),(R Z6760 u68 68),(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 Z3259 127),(R Z6811 u68 68),(R u65 Z20 65)⟩,⟨Z948,Z4630,Z7614,Z948⟩,⟨(R Z1840 u34 34),(R (R Z5390 u22 22) u86 86),(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u49 Z2542 49),Z6139,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3500,Z6939,(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1180 u88 88),(R (R Z4871 u72 72) u102 102),Z7794,(R Z1180 u88 88)⟩,⟨Z2038,(R Z5563 u90 90),Z2038,Z2038⟩,⟨(R u113 Z2744 113),(R Z6276 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z530 15),Z3682,Z7103,(R u15 Z530 15)⟩,⟨Z1390,Z5181,Z1390,Z1390⟩,⟨Z2169,(R Z5796 u102 102),Z2169,Z2169⟩,⟨(R u113 Z2947 113),Z6588,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z720,Z3817,(R Z7260 u108 108),Z720⟩,⟨(R (R Z1551 u86 86) u90 90),(R (R Z5316 u22 22) u86 86),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨Z2359,(R Z5979 u68 68),Z2359,Z2359⟩,⟨Z3112,Z6696,Z3112,Z3112⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3319,(R Z6836 u68 68),(R u65 Z67 65)⟩,⟨Z974,(R Z4778 u72 72),Z7642,Z974⟩,⟨Z1911,(R (R Z5406 u22 22) u86 86),Z1911,Z1911⟩,⟨(R u113 Z2632 113),Z6167,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z354,Z3555,Z6985,Z354⟩,⟨(R u24 (R Z1208 u22 22) 24),(R Z4897 u72 72),(R Z7823 u108 108),(R u24 (R Z1208 u22 22) 24)⟩,⟨Z2054,Z5650,Z2054,Z2054⟩,⟨(R (R Z2801 u86 86) u114 114),Z6336,(R (R Z2801 u86 86) u114 114),(R (R Z2801 u86 86) u114 114)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),Z3706,Z7144,(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨(R u76 Z1426 76),(R (R Z5201 u22 22) u86 86),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2237 u108 108),(R Z5813 u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2986,(R Z6612 u108 108),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z746 79),Z3861,Z7287,(R u79 Z746 79)⟩,⟨(R (R Z1656 u88 88) u128 128),(R (R (R Z5332 u22 22) u86 86) u90 90),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨Z2380,(R Z6016 u68 68),Z2380,Z2380⟩,⟨(R u127 Z3163 127),(R Z6724 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨Z160,Z3373,(R Z6871 u68 68),Z160⟩,⟨Z998,(R (R (R Z4796 u22 22) u72 72) u86 86),(R Z7680 u108 108),Z998⟩,⟨Z1939,(R Z5430 u90 90),Z1939,Z1939⟩,⟨Z2670,Z6210,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z426 1),Z3586,(R Z7027 u108 108),(R u1 Z426 1)⟩,⟨Z1294,(R (R Z5083 u22 22) u86 86),(R Z7848 u108 108),Z1294⟩,⟨Z2104,Z5736,Z2104,Z2104⟩,⟨(R u127 Z2849 127),Z6447,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z669,Z3741,Z7172,Z669⟩,⟨Z1471,(R Z5231 u90 90),Z1471,Z1471⟩,⟨(R Z2265 u12 12),Z5845,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u63 Z3019 63),Z6640,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z767 15),Z3884,Z7392,(R u15 Z767 15)⟩,⟨Z1782,(R (R Z5352 u22 22) u86 86),Z1782,Z1782⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6059,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3202,(R Z6745 u68 68),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3452,Z6898,(R u65 Z232 65)⟩,⟨Z1064,(R Z4827 u72 72),(R Z7726 u108 108),Z1064⟩,⟨Z2016,Z5506,Z2016,Z2016⟩,⟨(R Z2696 u114 114),Z6236,(R Z2696 u114 114),(R Z2696 u114 114)⟩⟩,⟨⟨(R Z481 u12 12),Z3647,Z7050,(R Z481 u12 12)⟩,⟨Z1311,Z5155,Z1311,Z1311⟩,⟨(R Z2135 u97 97),Z5772,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z2897,(R Z6514 u108 108),Z2897,Z2897⟩⟩,⟨⟨Z704,Z3767,Z7223,Z704⟩,⟨Z1504,(R Z5280 u102 102),Z1504,Z1504⟩,⟨Z2339,Z5883,Z2339,Z2339⟩,⟨Z3071,Z6671,Z3071,Z3071⟩⟩,⟨⟨Z864,(R (R Z4269 u22 22) u86 86),Z7587,Z864⟩,⟨(R Z1813 u97 97),(R (R Z5374 u22 22) u86 86),(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u49 Z2509 49),Z6095,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3229 u128 128),(R Z6767 u68 68),(R Z3229 u128 128),(R Z3229 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u127 Z3263 127) u128 128),(R Z6815 u68 68),(R u65 Z25 65)⟩,⟨Z952,Z4694,Z7619,Z952⟩,⟨Z1850,(R (R Z5394 u22 22) u86 86),Z1850,Z1850⟩,⟨(R u49 Z2548 49),Z6147,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),Z3517,(R Z6966 u108 108),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨(R u24 Z1189 24),(R Z4876 u72 72),Z7799,(R u24 Z1189 24)⟩,⟨Z2042,(R Z5571 u90 90),Z2042,Z2042⟩,⟨Z2755,Z6283,Z2755,Z2755⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3688,Z7107,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1395,Z5186,Z1395,Z1395⟩,⟨(R u98 Z2179 98),(R Z5800 u102 102),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨(R u113 Z2956 113),Z6592,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z726 15),Z3830,Z7269,(R u15 Z726 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5320 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2363,(R Z5988 u68 68),Z2363,Z2363⟩,⟨(R (R Z3122 u108 108) u128 128),Z6704,(R (R Z3122 u108 108) u128 128),(R (R Z3122 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3325,(R (R Z6851 u68 68) u108 108),(R u98 (R u65 Z71 65) 98)⟩,⟨Z978,(R (R (R Z4784 u22 22) u72 72) u86 86),Z7658,Z978⟩,⟨(R (R Z1918 u97 97) u102 102),(R (R Z5411 u22 22) u86 86),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u113 Z2636 113),Z6172,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z366,Z3563,Z6991,Z366⟩,⟨Z1260,(R Z4901 u72 72),Z7827,Z1260⟩,⟨Z2062,Z5694,Z2062,Z2062⟩,⟨Z2806,Z6348,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z630 15),Z3722,Z7154,(R u15 Z630 15)⟩,⟨(R u76 Z1430 76),(R (R Z5205 u22 22) u86 86),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2243,Z5823,Z2243,Z2243⟩,⟨Z2990,Z6619,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z750 79),Z3866,Z7323,(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5336 u22 22) u86 86) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2387,(R Z6020 u68 68),Z2387,Z2387⟩,⟨Z3175,(R Z6730 u68 68),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3380,(R (R Z6876 u68 68) u108 108),(R Z165 u12 12)⟩,⟨(R (R Z1017 u68 68) u88 88),(R Z4800 u72 72),Z7697,(R (R Z1017 u68 68) u88 88)⟩,⟨(R Z1950 u34 34),Z5454,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨Z2678,(R Z6215 u108 108),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z440 65),Z3595,Z7031,(R u65 Z440 65)⟩,⟨Z1298,(R (R Z5087 u22 22) u86 86),Z1298,Z1298⟩,⟨Z2109,Z5743,Z2109,Z2109⟩,⟨Z2860,(R Z6474 u108 108),Z2860,Z2860⟩⟩,⟨⟨Z688,Z3746,(R Z7183 u108 108),Z688⟩,⟨Z1481,Z5248,Z1481,Z1481⟩,⟨Z2300,Z5855,Z2300,Z2300⟩,⟨(R u63 Z3035 63),Z6648,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4034 u72 72),Z7422,(R u79 Z788 79)⟩,⟨Z1786,(R (R Z5362 u22 22) u86 86),Z1786,Z1786⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6072,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3210,(R Z6749 u68 68),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3458,Z6906,(R u65 Z239 65)⟩,⟨(R Z1071 u86 86),(R Z4852 u72 72),Z7731,(R Z1071 u86 86)⟩,⟨Z2025,(R Z5518 u90 90),Z2025,Z2025⟩,⟨(R u49 Z2705 49),Z6248,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z485 u12 12),Z3653,Z7057,(R Z485 u12 12)⟩,⟨Z1363,(R Z5160 u102 102),Z1363,Z1363⟩,⟨Z2140,Z5779,Z2140,Z2140⟩,⟨(R (R Z2910 u88 88) u128 128),Z6524,(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨Z708,Z3774,Z7227,Z708⟩,⟨Z1512,Z5289,Z1512,Z1512⟩,⟨Z2345,(R Z5956 u68 68),Z2345,Z2345⟩,⟨Z3086,(R Z6676 u108 108),Z3086,Z3086⟩⟩,⟨⟨Z888,(R (R Z4298 u22 22) u86 86),(R Z7600 u108 108),Z888⟩,⟨Z1818,(R (R Z5378 u22 22) u86 86),Z1818,Z1818⟩,⟨(R u49 Z2515 49),Z6103,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3235 63),(R Z6776 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z3247 63),(R (R Z6788 u68 68) u108 108),(R u1 Z6 1)⟩,⟨Z922,(R Z4419 u90 90),Z7606,Z922⟩,⟨Z1827,(R (R (R Z5383 u22 22) u86 86) u102 102),Z1827,Z1827⟩,⟨(R u49 Z2524 49),Z6112,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z256,Z3488,Z6914,Z256⟩,⟨(R u24 Z1130 24),(R (R Z4859 u72 72) u102 102),Z7778,(R u24 Z1130 24)⟩,⟨Z2031,(R Z5535 u90 90),Z2031,Z2031⟩,⟨(R u113 Z2727 113),Z6260,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u76 Z498 76),Z3665,Z7095,(R u76 Z498 76)⟩,⟨Z1371,Z5169,Z1371,Z1371⟩,⟨Z2149,(R Z5789 u102 102),Z2149,Z2149⟩,⟨(R u49 Z2920 49),Z6576,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z713,Z3799,Z7237,Z713⟩,⟨Z1530,Z5301,Z1530,Z1530⟩,⟨Z2351,(R Z5962 u68 68),Z2351,Z2351⟩,⟨Z3094,(R Z6683 u108 108),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u63 Z3269 63),(R (R Z6824 u68 68) u108 108),(R u1 Z36 1)⟩,⟨Z966,(R Z4765 u72 72),(R Z7626 u108 108),Z966⟩,⟨Z1880,(R (R Z5399 u22 22) u86 86),Z1880,Z1880⟩,⟨(R u49 Z2598 49),Z6155,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3545,Z6975,(R u15 Z320 15)⟩,⟨(R u24 Z1200 24),(R Z4886 u72 72),Z7812,(R u24 Z1200 24)⟩,⟨Z2047,Z5604,Z2047,Z2047⟩,⟨(R Z2775 u22 22),Z6315,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u79 Z557 79),Z3694,Z7122,(R u79 Z557 79)⟩,⟨Z1403,(R (R (R Z5194 u22 22) u86 86) u90 90),Z1403,Z1403⟩,⟨Z2189,(R Z5805 u102 102),Z2189,Z2189⟩,⟨Z2972,Z6600,Z2972,Z2972⟩⟩,⟨⟨(R u15 Z734 15),Z3843,Z7275,(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5325 u22 22) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2368,(R Z6003 u68 68),Z2368,Z2368⟩,⟨(R u63 Z3128 63),Z6712,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨Z113,Z3345,(R Z6860 u68 68),Z113⟩,⟨(R u24 Z983 24),(R (R (R Z4789 u22 22) u72 72) u86 86),Z7667,(R u24 Z983 24)⟩,⟨Z1926,(R (R Z5416 u22 22) u86 86),Z1926,Z1926⟩,⟨Z2661,Z6191,Z2661,Z2661⟩⟩,⟨⟨Z406,Z3574,(R Z7011 u108 108),Z406⟩,⟨(R Z1285 u90 90),(R (R Z5076 u22 22) u86 86),(R Z7834 u108 108),(R Z1285 u90 90)⟩,⟨(R (R Z2079 u72 72) u102 102),(R Z5717 u102 102),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u63 Z2826 63),Z6423,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z647 79),Z3729,(R Z7163 u108 108),(R u79 Z647 79)⟩,⟨(R Z1442 u90 90),Z5211,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2250,Z5832,Z2250,Z2250⟩,⟨Z3003,Z6628,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z755 79),Z3877,Z7363,(R u79 Z755 79)⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u114 114),(R (R Z5342 u22 22) u86 86),(R (R u98 (R Z1762 u97 97) 98) u114 114),(R (R u98 (R Z1762 u97 97) 98) u114 114)⟩,⟨(R Z2398 u102 102),Z6031,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3195,(R Z6736 u68 68),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3412,(R Z6881 u68 68),(R u1 Z201 1)⟩,⟨(R (R Z1022 u68 68) u88 88),(R Z4809 u72 72),Z7715,(R (R Z1022 u68 68) u88 88)⟩,⟨Z2002,Z5462,Z2002,Z2002⟩,⟨Z2683,Z6223,Z2683,Z2683⟩⟩,⟨⟨(R u65 Z450 65),Z3616,Z7038,(R u65 Z450 65)⟩,⟨Z1303,(R Z5114 u90 90),Z1303,Z1303⟩,⟨Z2116,(R Z5755 u102 102),Z2116,Z2116⟩,⟨(R u24 Z2874 24),Z6490,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z693,Z3759,Z7215,Z693⟩,⟨Z1495,Z5266,Z1495,Z1495⟩,⟨Z2319,Z5863,Z2319,Z2319⟩,⟨(R u127 Z3051 127),Z6659,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4147,Z7571,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1796,(R (R Z5367 u22 22) u86 86),Z1796,Z1796⟩,⟨Z2478,(R Z6082 u108 108),Z2478,Z2478⟩,⟨Z3221,(R Z6756 u68 68),Z3221,Z3221⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u127 Z3256 127),(R Z6807 u68 68),(R u1 Z15 1)⟩,⟨Z936,(R Z4597 u102 102),Z7611,Z936⟩,⟨Z1837,(R (R (R Z5387 u22 22) u86 86) u102 102),Z1837,Z1837⟩,⟨(R u113 Z2534 113),Z6128,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R Z272 u22 22),Z3495,(R Z6927 u108 108),(R Z272 u22 22)⟩,⟨(R Z1176 u88 88),(R (R Z4868 u72 72) u102 102),(R Z7788 u108 108),(R Z1176 u88 88)⟩,⟨Z2035,(R Z5550 u90 90),Z2035,Z2035⟩,⟨(R u113 Z2738 113),Z6270,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z512,Z3671,Z7100,Z512⟩,⟨Z1382,Z5178,Z1382,Z1382⟩,⟨(R Z2162 u34 34),(R Z5793 u102 102),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R u113 Z2940 113),(R Z6583 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z717,Z3813,Z7245,Z717⟩,⟨(R (R Z1548 u86 86) u90 90),(R (R (R Z5313 u22 22) u86 86) u90 90),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨Z2356,(R Z5968 u68 68),Z2356,Z2356⟩,⟨Z3099,Z6691,Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u63 Z3274 63),(R Z6831 u68 68),(R u1 Z41 1)⟩,⟨(R u24 Z971 24),(R Z4774 u72 72),Z7632,(R u24 Z971 24)⟩,⟨Z1894,(R (R Z5403 u22 22) u86 86),Z1894,Z1894⟩,⟨(R u113 Z2622 113),Z6163,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3550,Z6981,(R u79 Z344 79)⟩,⟨(R u24 (R Z1204 u22 22) 24),(R Z4893 u72 72),Z7819,(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2051,Z5639,Z2051,Z2051⟩,⟨(R Z2779 u22 22),(R Z6330 u108 108),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z3701,Z7126,(R (R u76 Z614 76) u108 108)⟩,⟨Z1412,(R (R Z5198 u22 22) u86 86),Z1412,Z1412⟩,⟨Z2229,(R Z5810 u102 102),Z2229,Z2229⟩,⟨Z2981,Z6608,Z2981,Z2981⟩⟩,⟨⟨(R u79 Z743 79),Z3858,(R Z7283 u108 108),(R u79 Z743 79)⟩,⟨Z1644,(R (R (R Z5329 u22 22) u86 86) u90 90),Z1644,Z1644⟩,⟨Z2375,(R (R Z6011 u68 68) u108 108),Z2375,Z2375⟩,⟨(R u127 Z3153 127),(R Z6719 u68 68),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3357,(R Z6865 u68 68),(R u65 Z129 65)⟩,⟨(R u24 Z988 24),(R (R (R Z4793 u22 22) u72 72) u86 86),Z7672,(R u24 Z988 24)⟩,⟨Z1933,(R (R Z5422 u90 90) u102 102),Z1933,Z1933⟩,⟨Z2667,Z6203,Z2667,Z2667⟩⟩,⟨⟨(R u1 Z415 1),Z3579,Z7019,(R u1 Z415 1)⟩,⟨Z1290,(R (R Z5080 u22 22) u86 86),(R Z7845 u108 108),Z1290⟩,⟨Z2083,Z5728,Z2083,Z2083⟩,⟨(R u127 Z2841 127),Z6438,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z658 79),Z3735,Z7167,(R u79 Z658 79)⟩,⟨Z1468,(R Z5223 u90 90),Z1468,Z1468⟩,⟨Z2259,Z5839,Z2259,Z2259⟩,⟨(R (R Z3016 u90 90) u114 114),(R Z6635 u108 108),(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩⟩,⟨⟨(R u15 Z761 15),Z3881,Z7382,(R u15 Z761 15)⟩,⟨Z1771,(R (R Z5349 u22 22) u86 86),Z1771,Z1771⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6040,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3199,(R Z6741 u68 68),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3418,Z6890,(R u65 Z225 65)⟩,⟨(R Z1048 u22 22),(R (R Z4815 u72 72) u90 90),Z7722,(R Z1048 u22 22)⟩,⟨Z2009,Z5491,Z2009,Z2009⟩,⟨Z2693,Z6230,Z2693,Z2693⟩⟩,⟨⟨Z466,Z3642,Z7044,Z466⟩,⟨Z1307,Z5151,Z1307,Z1307⟩,⟨(R Z2131 u97 97),Z5764,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2886,Z6500,Z2886,Z2886⟩⟩,⟨⟨Z697,Z3763,Z7220,Z697⟩,⟨Z1500,Z5275,Z1500,Z1500⟩,⟨Z2329,Z5869,Z2329,Z2329⟩,⟨(R u127 Z3062 127),Z6667,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4191 u22 22) u86 86),(R Z7583 u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1800,(R (R Z5371 u22 22) u86 86),Z1800,Z1800⟩,⟨(R (R Z2503 u108 108) u128 128),Z6088,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨(R Z3225 u128 128),(R Z6761 u68 68),(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3260 127),(R Z6812 u68 68),(R u65 Z21 65)⟩,⟨Z949,Z4634,Z7615,Z949⟩,⟨Z1843,(R (R Z5391 u22 22) u86 86),Z1843,Z1843⟩,⟨(R u49 Z2543 49),Z6140,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z3501,(R Z6941 u108 108),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1181,(R (R Z4872 u72 72) u102 102),Z7795,Z1181⟩,⟨Z2039,(R Z5566 u90 90),Z2039,Z2039⟩,⟨(R u113 Z2745 113),Z6278,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3683,Z7104,(R u15 Z531 15)⟩,⟨Z1392,Z5182,Z1392,Z1392⟩,⟨(R u98 Z2170 98),(R Z5797 u102 102),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R u113 Z2952 113),Z6589,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z721,Z3823,Z7262,Z721⟩,⟨(R (R Z1552 u86 86) u90 90),(R (R Z5317 u22 22) u86 86),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨Z2360,(R Z5980 u68 68),Z2360,Z2360⟩,⟨(R (R Z3118 u108 108) u128 128),Z6699,(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3320,(R Z6838 u68 68),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u24 Z975 24),(R Z4780 u72 72),Z7653,(R u24 Z975 24)⟩,⟨Z1912,(R (R Z5407 u22 22) u86 86),Z1912,Z1912⟩,⟨(R u113 Z2633 113),Z6168,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u24 Z359 24),Z3557,(R Z6987 u108 108),(R u24 Z359 24)⟩,⟨Z1235,(R Z4898 u72 72),(R Z7824 u108 108),Z1235⟩,⟨Z2055,Z5653,Z2055,Z2055⟩,⟨(R (R (R Z2802 u86 86) u102 102) u114 114),Z6339,(R (R (R Z2802 u86 86) u102 102) u114 114),(R (R (R Z2802 u86 86) u102 102) u114 114)⟩⟩,⟨⟨Z618,Z3713,Z7149,Z618⟩,⟨Z1427,(R (R Z5202 u22 22) u86 86),Z1427,Z1427⟩,⟨(R Z2238 u108 108),(R Z5814 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2987,Z6615,Z2987,Z2987⟩⟩,⟨⟨(R u79 Z747 79),Z3862,Z7289,(R u79 Z747 79)⟩,⟨(R (R Z1657 u88 88) u128 128),(R (R (R Z5333 u22 22) u86 86) u90 90),(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨Z2381,(R Z6017 u68 68),Z2381,Z2381⟩,⟨(R u127 Z3164 127),(R (R Z6726 u68 68) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3375,(R Z6873 u68 68),(R Z162 u12 12)⟩,⟨Z1000,(R (R (R Z4797 u22 22) u72 72) u86 86),(R Z7681 u108 108),Z1000⟩,⟨Z1940,Z5432,Z1940,Z1940⟩,⟨Z2671,Z6211,Z2671,Z2671⟩⟩,⟨⟨Z429,Z3589,(R Z7028 u108 108),Z429⟩,⟨Z1295,(R (R Z5084 u22 22) u86 86),Z7850,Z1295⟩,⟨Z2105,Z5739,Z2105,Z2105⟩,⟨(R u127 Z2850 127),Z6459,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z671,Z3742,Z7175,Z671⟩,⟨Z1478,Z5236,Z1478,Z1478⟩,⟨(R Z2266 u12 12),Z5846,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u63 Z3023 63),Z6643,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z768 15),Z3885,Z7414,(R u15 Z768 15)⟩,⟨Z1783,(R (R Z5356 u22 22) u86 86),Z1783,Z1783⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6067,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3203,(R Z6746 u68 68),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3454,Z6900,(R u65 Z233 65)⟩,⟨Z1065,(R Z4835 u72 72),Z7727,Z1065⟩,⟨Z2019,(R Z5510 u90 90),Z2019,Z2019⟩,⟨(R Z2697 u114 114),Z6242,(R Z2697 u114 114),(R Z2697 u114 114)⟩⟩,⟨⟨(R Z482 u12 12),Z3649,Z7051,(R Z482 u12 12)⟩,⟨Z1314,Z5156,Z1314,Z1314⟩,⟨Z2136,Z5774,Z2136,Z2136⟩,⟨(R Z2906 u128 128),(R Z6515 u108 108),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z705,Z3769,Z7224,Z705⟩,⟨Z1506,(R Z5281 u102 102),Z1506,Z1506⟩,⟨Z2342,Z5903,Z2342,Z2342⟩,⟨Z3074,Z6672,Z3074,Z3074⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z4270 u22 22) u86 86),Z7597,(R Z885 u22 22)⟩,⟨(R Z1814 u97 97),(R (R Z5375 u22 22) u86 86),(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u49 Z2510 49),Z6096,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3232 63),(R Z6772 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z3265 63),(R Z6817 u68 68),(R u65 Z26 65)⟩,⟨Z960,(R (R (R Z4752 u22 22) u72 72) u86 86),Z7620,Z960⟩,⟨(R u98 Z1856 98),(R (R Z5395 u22 22) u86 86),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u49 Z2550 49),Z6148,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z300,Z3519,Z6967,Z300⟩,⟨(R u24 Z1190 24),(R Z4879 u72 72),Z7800,(R u24 Z1190 24)⟩,⟨Z2043,(R Z5573 u90 90),Z2043,Z2043⟩,⟨Z2761,Z6288,Z2761,Z2761⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3689,Z7117,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1396,Z5187,Z1396,Z1396⟩,⟨(R u98 Z2180 98),(R Z5801 u102 102),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u113 Z2958 113),Z6595,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z727 15),Z3831,Z7271,(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5321 u22 22) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2364,(R Z5995 u68 68),Z2364,Z2364⟩,⟨(R (R Z3123 u108 108) u128 128),Z6706,(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3326,(R Z6852 u68 68),Z88⟩,⟨Z979,(R (R (R (R Z4785 u22 22) u72 72) u86 86) u90 90),(R Z7662 u108 108),Z979⟩,⟨(R (R Z1919 u97 97) u102 102),(R (R Z5412 u22 22) u86 86),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨Z2645,Z6175,Z2645,Z2645⟩⟩,⟨⟨(R u24 Z369 24),Z3564,(R Z7004 u108 108),(R u24 Z369 24)⟩,⟨Z1273,(R (R Z5057 u22 22) u86 86),Z7828,Z1273⟩,⟨Z2064,Z5696,Z2064,Z2064⟩,⟨(R u63 Z2814 63),Z6406,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z632 15),Z3724,Z7155,(R u15 Z632 15)⟩,⟨(R u76 Z1437 76),(R (R Z5206 u22 22) u86 86),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2244,Z5824,Z2244,Z2244⟩,⟨Z2991,Z6620,Z2991,Z2991⟩⟩,⟨⟨(R u79 Z751 79),Z3868,Z7325,(R u79 Z751 79)⟩,⟨(R u98 Z1753 98),(R (R (R Z5337 u22 22) u86 86) u90 90),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2390,(R Z6023 u68 68),Z2390,Z2390⟩,⟨Z3177,(R Z6731 u68 68),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3395,(R (R Z6877 u68 68) u108 108),(R Z166 u12 12)⟩,⟨(R Z1018 u88 88),(R Z4802 u72 72),Z7702,(R Z1018 u88 88)⟩,⟨Z1977,Z5457,Z1977,Z1977⟩,⟨Z2679,(R Z6216 u108 108),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z441 65),Z3596,Z7033,(R u65 Z441 65)⟩,⟨Z1299,(R Z5102 u90 90),Z1299,Z1299⟩,⟨Z2110,Z5747,Z2110,Z2110⟩,⟨(R u24 Z2863 24),(R Z6476 u108 108),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨Z689,Z3747,Z7184,Z689⟩,⟨Z1482,Z5251,Z1482,Z1482⟩,⟨Z2312,Z5856,Z2312,Z2312⟩,⟨(R u63 Z3037 63),Z6651,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4037 u72 72),(R Z7469 u108 108),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1787,(R (R Z5363 u22 22) u86 86),Z1787,Z1787⟩,⟨Z2454,Z6075,Z2454,Z2454⟩,⟨Z3211,(R Z6751 u68 68),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z244,Z3460,Z6909,Z244⟩,⟨(R Z1072 u86 86),(R Z4853 u72 72),Z7732,(R Z1072 u86 86)⟩,⟨Z2027,(R Z5520 u90 90),Z2027,Z2027⟩,⟨(R u49 Z2706 49),Z6250,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u76 Z486 76),Z3656,Z7067,(R u76 Z486 76)⟩,⟨Z1364,(R Z5161 u102 102),Z1364,Z1364⟩,⟨Z2142,Z5781,Z2142,Z2142⟩,⟨(R (R Z2911 u88 88) u128 128),Z6531,(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩⟩,⟨⟨Z709,Z3793,Z7231,Z709⟩,⟨Z1513,Z5292,Z1513,Z1513⟩,⟨Z2347,(R Z5957 u68 68),Z2347,Z2347⟩,⟨Z3087,(R Z6678 u108 108),Z3087,Z3087⟩⟩,⟨⟨(R Z889 u22 22),(R (R Z4299 u22 22) u86 86),Z7601,(R Z889 u22 22)⟩,⟨Z1823,(R (R Z5379 u22 22) u86 86),Z1823,Z1823⟩,⟨(R u49 Z2516 49),Z6104,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3237 63),(R Z6778 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37475 ok37475)
