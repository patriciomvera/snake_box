import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s18945 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 95667980976156) (lf 57349) (lf 57349)) (node (lf 135801968320663) (lf 1135043453861691468) (lf 135801968320663) (lf 135801968320663)) (lf 1153045214564941984) (lf 3162411)) (node (node (lf 7453250302387237781643) (lf 123156577386536) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12027736550504384708614) (lf 1564728) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 7315742795) (lf 3309929)) (node (node (lf 14429642887) (lf 136351119769646) (lf 14429642887) (lf 14429642887)) (node (lf 53331750395921) (lf 9395404812) (lf 53331750395921) (lf 53331750395921)) (lf 16577880275) (lf 9664036880)) (node (node (lf 15100813457) (lf 9150512907644345892928) (lf 15100813457) (lf 15100813457)) (node (lf 8120885273) (lf 13556596792) (lf 8120885273) (lf 8120885273)) (lf 1007711) (lf 1080959575597105176))) (node (node (node (lf 4630585349) (lf 9298023790048298139676) (lf 4630585349) (lf 4630585349)) (node (lf 11585104751532957909018) (lf 8855401042256591503444) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1990851) (lf 3522875)) (node (node (lf 5301739535) (lf 11677319212) (lf 5301739535) (lf 5301739535)) (node (lf 129207314800843) (lf 1564788) (lf 129207314800843) (lf 129207314800843)) (lf 62129722466349) (lf 3219847)) (node (node (lf 14698127515) (lf 9298023804341949300790) (lf 14698127515) (lf 14698127515)) (node (lf 120410953392339) (lf 8117450174931155845132) (lf 120410953392339) (lf 120410953392339)) (lf 16577880247) (lf 1116971880478769168)) (node (node (lf 100616656707719) (lf 16643981388) (lf 100616656707719) (lf 100616656707719)) (node (lf 9224371956933029675210) (lf 129755660517446) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105473) (lf 1080966172666970136))) (node (node (node (lf 13355786375) (lf 9150539909450900865052) (lf 13355786375) (lf 13355786375)) (node (lf 516143) (lf 882780300131205128) (lf 516143) (lf 516143)) (lf 7047274567) (lf 3211591)) (node (node (lf 10035389081661512712200) (lf 622636) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 51132727140421) (lf 990900776048754758) (lf 51132727140421) (lf 51132727140421)) (lf 16175194343) (lf 136352529055768)) (node (node (lf 990879889489084556) (lf 105565599039546) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 64327135158341) (lf 15570108436) (lf 64327135158341) (lf 64327135158341)) (lf 140754200477928) (lf 864776894657298456)) (node (node (lf 15637749897) (lf 123159664394326) (lf 15637749897) (lf 15637749897)) (node (lf 51132995575837) (lf 15838642284) (lf 51132995575837) (lf 51132995575837)) (lf 17249018049) (lf 16107044888))) (node (node (node (lf 79174032212100) (lf 8855256902879259574312) (lf 79174032212100) (lf 79174032212100)) (node (lf 1630403) (lf 1564692) (lf 1630403) (lf 1630403)) (lf 108807751488355205487820840) (lf 3244381)) (node (node (lf 5570207763) (lf 1117015860944044076) (lf 5570207763) (lf 5570207763)) (node (lf 131405666967751) (lf 630578715964833800) (lf 131405666967751) (lf 131405666967751)) (lf 132507192107241) (lf 1008922877850550356)) (node (node (lf 1564815) (lf 9150666026733141884986) (lf 1564815) (lf 1564815)) (node (lf 120960574963908) (lf 11408916522) (lf 120960574963908) (lf 120960574963908)) (lf 14020102025499227619420) (lf 1134999473395925016)) (node (node (lf 11142328850567594852366) (lf 981897974504865868) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1135030266232471708) (lf 1044942873474957380) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3490065) (lf 1135020364117164056)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9150404801462079504412) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1107989974220062870) (lf 9298113889528636407886) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 827427) (lf 3359023)) (node (node (lf 42334217707533) (lf 927833887450169384) (lf 42334217707533) (lf 42334217707533)) (node (lf 1035945575865442498) (lf 13288333382) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16846266603) (lf 3408241)) (node (node (lf 31337759285257) (lf 8855446057362144362542) (lf 31337759285257) (lf 31337759285257)) (node (lf 12396716465226540220432) (lf 107761535320076) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 112434676557187077582389332) (lf 864770298393133072)) (node (node (lf 417827) (lf 9150566950839874437184) (lf 417827) (lf 417827)) (node (lf 8120967193) (lf 15838576696) (lf 8120967193) (lf 8120967193)) (lf 2105591) (lf 864791188308672536))) (node (node (node (lf 9463472261) (lf 119857237147676) (lf 9463472261) (lf 9463472261)) (node (lf 1126004372998013082) (lf 9298239994716249522262) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 7852597349) (lf 3440961)) (node (node (lf 11745239183) (lf 954863182198259756) (lf 11745239183) (lf 11745239183)) (node (lf 981897982089117834) (lf 114355585286194) (lf 981897982089117834) (lf 981897982089117834)) (lf 1135039063399416036) (lf 3473789)) (node (node (lf 8043618171440365453450) (lf 136351656640566) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 120410953375891) (lf 8117477196528920117260) (lf 120410953375891) (lf 120410953375891)) (lf 9150697582724241866934) (lf 9298086833846011674640)) (node (node (lf 1035927981531660455) (lf 119860592590926) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 9224371956382669815962) (lf 127556905664586) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 8658067521) (lf 927847081589604376))) (node (node (node (lf 13355901063) (lf 9150593952646429409308) (lf 13355901063) (lf 13355901063)) (node (lf 1564847) (lf 747674510333100044) (lf 1564847) (lf 1564847)) (lf 16577798375) (lf 3195211)) (node (node (lf 88520417976457) (lf 14630469676) (lf 88520417976457) (lf 88520417976457)) (node (lf 51132727140365) (lf 1044946171204460618) (lf 51132727140365) (lf 51132727140365)) (lf 16040943791) (lf 13087801408)) (node (node (lf 221199) (lf 119859250413626) (lf 221199) (lf 221199)) (node (lf 7852499029) (lf 115454224302100) (lf 7852499029) (lf 7852499029)) (lf 8255135803) (lf 1080949679992307736)) (node (node (lf 90068884478223274941366282) (lf 123159932829786) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 105181121531399715726983196) (lf 990899676335603768) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 3162371) (lf 116553870311448))) (node (node (node (lf 2885787659) (lf 8264979106917989695528) (lf 2885787659) (lf 2885787659)) (node (lf 11953940565911115702338) (lf 108858027065364) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 132506789404841) (lf 3375457)) (node (node (lf 15944596496389) (lf 7084369475098456277038) (lf 15944596496389) (lf 15944596496389)) (node (lf 8191291231262545068174) (lf 74770548949000) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 132507057856721) (lf 1117015865977405536)) (node (node (lf 4362346525) (lf 117660629778496) (lf 4362346525) (lf 4362346525)) (node (lf 135804116164807) (lf 127554758180906) (lf 135804116164807) (lf 135804116164807)) (lf 139105067180253) (lf 5100634136)) (node (node (lf 855780147877691534) (lf 981901273039798348) (lf 855780147877691534) (lf 855780147877691534)) (lf 778327) (lf 3293461) (lf 1117010363385823256)))) (node (node (node (node (lf 1597573) (lf 8855274910680699322396) (lf 1597573) (lf 1597573)) (node (lf 31339772715033) (lf 9298122896727891165262) (lf 31339772715033) (lf 31339772715033)) (lf 1925349) (lf 3162419)) (node (node (lf 86321394720901) (lf 8265096200508301541416) (lf 86321394720901) (lf 86321394720901)) (node (lf 8486466157489704943750) (lf 13959422032) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16040943787) (lf 3539313)) (node (node (lf 3825410057) (lf 7084387493895012302902) (lf 3825410057) (lf 3825410057)) (node (lf 132505178595473) (lf 127552744914956) (lf 132505178595473) (lf 132505178595473)) (lf 13724936103172250566740) (lf 119856431841296)) (node (node (lf 1368103) (lf 9150666030031676768320) (lf 1368103) (lf 1368103)) (node (lf 1549304248956256280) (lf 114362363281476) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 2056439) (lf 1008906378532012056))) (node (node (node (lf 13221601413) (lf 138548935098396) (lf 13221601413) (lf 13221601413)) (node (lf 1581213) (lf 9150666047623862812768) (lf 1581213) (lf 1581213)) (lf 7852564549) (lf 3547567)) (node (node (lf 11745222791) (lf 12482723884) (lf 11745222791) (lf 11745222791)) (node (lf 59928820162635) (lf 891820484734795844) (lf 59928820162635) (lf 59928820162635)) (lf 138554371817700) (lf 3383707)) (node (node (lf 10478164982626875817996) (lf 1135007169977614390) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8929206032956583854226) (lf 11408850964) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 8121131113) (lf 9150548910053085855760)) (node (node (lf 1384489) (lf 138552290541646) (lf 1384489) (lf 1384489)) (node (lf 53332555816989) (lf 129756331606096) (lf 53332555816989) (lf 53332555816989)) (lf 8657969249) (lf 1116998268757737496))) (node (node (node (lf 79790579942186610048679940) (lf 11274649640) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11806492703664705568800) (lf 76972189745164) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16040911015) (lf 3211601)) (node (node (lf 720655664502898824) (lf 16912449580) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 59928551661581) (lf 1044949469739343952) (lf 59928551661581) (lf 59928551661581)) (lf 8855513644349823500462) (lf 14362894422)) (node (node (lf 1319067) (lf 1008908577555447866) (lf 1319067) (lf 1319067)) (node (lf 64327672045637) (lf 990907372917112852) (lf 64327672045637) (lf 64327672045637)) (lf 16846315739) (lf 819747494782369816)) (node (node (lf 128654538793098) (lf 131956428636256) (lf 128654538793098) (lf 128654538793098)) (node (lf 139103053766869) (lf 1062963868517138488) (lf 139103053766869) (lf 139103053766869)) (lf 3285391) (lf 131948912148504))) (node (node (node (lf 10403029131) (lf 8265006128515753967656) (lf 10403029131) (lf 10403029131)) (node (lf 97926681115943859833552900) (lf 120952655151124) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 136904835899561) (lf 3514795)) (node (node (lf 10182981044251920580612) (lf 105564793733166) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1712209) (lf 9127215112) (lf 1712209) (lf 1712209)) (lf 1153054011731837160) (lf 7084252365015470014480)) (node (node (lf 6509830169) (lf 136352327729216) (lf 6509830169) (lf 6509830169)) (node (lf 999917328870719638) (lf 458802) (lf 999917328870719638) (lf 999917328870719638)) (lf 17249050861) (lf 131948911886360)) (node (node (lf 8781505959233624260750) (lf 1080983764853276748) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1827031) (lf 3522845) (lf 1117015860944044056)))) (node (node (node (node (lf 1597579) (lf 864776895462899740) (lf 1597579) (lf 1597579)) (node (lf 66524816023593) (lf 9298140911126400680014) (lf 66524816023593) (lf 66524816023593)) (lf 1990887) (lf 3424567)) (node (node (lf 85771370446980) (lf 8855419032465845207080) (lf 85771370446980) (lf 85771370446980)) (node (lf 99740291233317385855918146) (lf 15570821224) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 9224444023324234301610) (lf 3309941)) (node (node (lf 6107389979) (lf 7600923349557583544374) (lf 6107389979) (lf 6107389979)) (node (lf 131955422773392) (lf 909804095509299212) (lf 131955422773392) (lf 131955422773392)) (lf 16712130791) (lf 954842291477512208)) (node (node (lf 88859811120682653817520134) (lf 14362001484) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 138003542139091) (lf 13154287684) (lf 138003542139091) (lf 138003542139091)) (lf 2023615) (lf 864793387331960856))) (node (node (node (lf 4765048839) (lf 1008892084881031196) (lf 4765048839) (lf 4765048839)) (node (lf 1564735) (lf 74773166194696) (lf 1564735) (lf 1564735)) (lf 15906676933) (lf 3260741)) (node (node (lf 44531361882121) (lf 105558217064492) (lf 44531361882121) (lf 44531361882121)) (node (lf 42336231399437) (lf 990899676537126980) (lf 42336231399437) (lf 42336231399437)) (lf 7584210991) (lf 1597464)) (node (node (lf 121506572230797) (lf 8855392018564662329398) (lf 121506572230797) (lf 121506572230797)) (node (lf 5704933445) (lf 13288128532) (lf 5704933445) (lf 5704933445)) (lf 140754200477928) (lf 9150666003643397701648)) (node (node (lf 57728185999369) (lf 131955623329876) (lf 57728185999369) (lf 57728185999369)) (node (lf 68725987057741) (lf 129757136912476) (lf 68725987057741) (lf 68725987057741)) (lf 17249050865) (lf 14227767320))) (node (node (node (lf 9740061028098951421958) (lf 7084369471799921393704) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 581699) (lf 936825694683004940) (lf 581699) (lf 581699)) (lf 9076870068535266164902) (lf 3277145)) (node (node (lf 936836693155233928) (lf 136347495530540) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 100949364644900102929465358) (lf 1044956066809110620) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 13577312605488510992464) (lf 16644595832)) (node (node (lf 1269911) (lf 8265123232001670463546) (lf 1269911) (lf 1269911)) (node (lf 121510330785989) (lf 108862791794726) (lf 121510330785989) (lf 121510330785989)) (lf 16846119099) (lf 927833887449874456)) (node (node (lf 164933992292394) (lf 138554572243056) (lf 164933992292394) (lf 164933992292394)) (node (lf 123709890928797) (lf 7748542345840383574084) (lf 123709890928797) (lf 123709890928797)) (lf 3326217) (lf 981897974504865816))) (node (node (node (lf 13624270987) (lf 11274911784) (lf 13624270987) (lf 13624270987)) (node (lf 1026937276495052932) (lf 12819185706) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1117020816129425576) (lf 3342691)) (node (node (lf 5838921751) (lf 113261375242286) (lf 5838921751) (lf 5838921751)) (node (lf 62128917192783) (lf 114358336749576) (lf 62128917192783) (lf 62128917192783)) (lf 1153054011597586640) (lf 92368640737296)) (node (node (lf 10805813393) (lf 1080969471202000960) (lf 10805813393) (lf 10805813393)) (node (lf 8120885333) (lf 15570108466) (lf 8120885333) (lf 8120885333)) (lf 1056891) (lf 864786790262095896)) (node (node (lf 1499191) (lf 1117015860944044108) (lf 1499191) (lf 1499191)) (lf 106390194929471084095471648) (lf 3162407) (lf 8043537106642709839900))))) (node (node (node (node (node (lf 155653) (lf 8264925057125391384604) (lf 155653) (lf 155653)) (node (lf 104465886920854) (lf 7896161339924160348238) (lf 104465886920854) (lf 104465886920854)) (lf 9445746397716005126304) (lf 3375405)) (node (node (lf 1155085) (lf 131952670539816) (lf 1155085) (lf 1155085)) (node (lf 98531217821735768159698950) (lf 13154902084) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7315742763) (lf 3342697)) (node (node (lf 14429905047) (lf 138550143057966) (lf 14429905047) (lf 14429905047)) (node (lf 62127843418129) (lf 76969572204556) (lf 62127843418129) (lf 62127843418129)) (lf 16846315731) (lf 954842291477250064)) (node (node (lf 15101075617) (lf 8855392024062220468288) (lf 15101075617) (lf 15101075617)) (node (lf 8120967253) (lf 13959299128) (lf 8120967253) (lf 8120967253)) (lf 909407) (lf 1116988373152940056))) (node (node (node (lf 1409392645) (lf 10469605404) (lf 1409392645) (lf 1409392645)) (node (lf 11585104751532957843482) (lf 9150548947436481200212) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1089999768121016514) (lf 3350935)) (node (node (lf 5301985295) (lf 864791188308672556) (lf 5301985295) (lf 5301985295)) (node (lf 120410416439435) (lf 950367) (lf 120410416439435) (lf 120410416439435)) (lf 68726792233005) (lf 3375485)) (node (node (lf 12550627475) (lf 116560447045686) (lf 12550627475) (lf 12550627475)) (node (lf 133605092925651) (lf 8707745985290935238668) (lf 133605092925651) (lf 133605092925651)) (lf 16577781975) (lf 7896134284241535614992)) (node (node (lf 127005875314855) (lf 16912449612) (lf 127005875314855) (lf 127005875314855)) (node (lf 8191345281055680184474) (lf 13288505414) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 8658067577) (lf 1116994970222805016))) (node (node (node (lf 11208351879) (lf 8265123215508996046876) (lf 11208351879) (lf 11208351879)) (node (lf 1581247) (lf 990866691188293640) (lf 1581247) (lf 1581247)) (lf 7047274535) (lf 3293511)) (node (node (lf 79724190736521) (lf 13825065004) (lf 79724190736521) (lf 79724190736521)) (node (lf 59928820162629) (lf 108864469893190) (lf 59928820162629) (lf 59928820162629)) (lf 16175194319) (lf 13087506460)) (node (node (lf 270363) (lf 8265006138411358617658) (lf 270363) (lf 270363)) (node (lf 46734814781461) (lf 15838576660) (lf 46734814781461) (lf 46734814781461)) (lf 17181909224) (lf 10469212184)) (node (node (lf 127554691580040) (lf 131955757547606) (lf 127554691580040) (lf 127554691580040)) (node (lf 68725718556701) (lf 909834881834975288) (lf 68725718556701) (lf 68725718556701)) (lf 17248952545) (lf 16643981336))) (node (node (node (lf 92368171745412) (lf 9150404808059149271080) (lf 92368171745412) (lf 92368171745412)) (node (lf 1663171) (lf 778260) (lf 1663171) (lf 1663171)) (lf 13282160193960349040680) (lf 3277149)) (node (node (lf 14161207443) (lf 1135030259721961516) (lf 14161207443) (lf 14161207443)) (node (lf 131405532717255) (lf 76974940848136) (lf 131405532717255) (lf 131405532717255)) (lf 132507192107217) (lf 1117009268907638868)) (node (node (lf 8191210140627507527822) (lf 12885524544) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14765695172) (lf 11408965674) (lf 14765695172) (lf 14765695172)) (lf 14020102025499227553884) (lf 100059182366744)) (node (node (lf 11142328850567594819598) (lf 1117005965339246668) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1826911) (lf 8707773038774536716358) (lf 1826911) (lf 1826911)) (lf 3522833) (lf 1008922871206674456)))) (node (node (node (node (lf 1106053) (lf 9297978754052024352796) (lf 1106053) (lf 1106053)) (node (lf 35737953558569) (lf 8265105228598277226574) (lf 35737953558569) (lf 35737953558569)) (lf 942183) (lf 3408175)) (node (node (lf 42334217805837) (lf 1008898681950797864) (lf 42334217805837) (lf 42334217805837)) (node (lf 963883583311200390) (lf 13557555274) (lf 963883583311200390) (lf 963883583311200390)) (lf 15906726091) (lf 3457393)) (node (node (lf 1677893641) (lf 9150593962542034059310) (lf 1677893641) (lf 1677893641)) (node (lf 12396716473473078755344) (lf 111060070252556) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 13724936103172250681428) (lf 9664299024)) (node (node (lf 1384581) (lf 8855446067257749012544) (lf 1384581) (lf 1384581)) (node (lf 1549304248956272724) (lf 950328) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 2105583) (lf 12214255640))) (node (node (node (lf 1122437) (lf 123155772080156) (lf 1122437) (lf 1122437)) (node (lf 1581243) (lf 9298276023513268551766) (lf 1581243) (lf 1581243)) (lf 7047258181) (lf 3473729)) (node (node (lf 13892722831) (lf 1008906378532012076) (lf 13892722831) (lf 13892722831)) (node (lf 1053955576127045770) (lf 111057050353720) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1135039063399416036) (lf 3506557)) (node (node (lf 1286173) (lf 954863182198439990) (lf 1286173) (lf 1286173)) (node (lf 8929206034056162730178) (lf 8707773006888699510796) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 2039929) (lf 7896161305839299887120)) (node (node (lf 1035923583082487942) (lf 123159127523406) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1810525) (lf 129755928952906) (lf 1810525) (lf 1810525)) (lf 8658034801) (lf 981890277923356696))) (node (node (node (lf 13356032135) (lf 9298239962830412316700) (lf 13356032135) (lf 13356032135)) (node (lf 1581121) (lf 765688908842614796) (lf 1581121) (lf 1581121)) (lf 15638257863) (lf 3260747)) (node (node (lf 114908697043081) (lf 15033172012) (lf 114908697043081) (lf 114908697043081)) (node (lf 59928820162573) (lf 1062960569982378058) (lf 59928820162573) (lf 59928820162573)) (lf 16040911055) (lf 1597516)) (node (node (lf 778267) (lf 123157785346106) (lf 778267) (lf 778267)) (node (lf 7852433477) (lf 945863679390810132) (lf 7852433477) (lf 7852433477)) (lf 16980599027) (lf 1116978477548142616)) (node (node (lf 102816082649227) (lf 131956025983066) (lf 102816082649227) (lf 102816082649227)) (node (lf 123709890978005) (lf 1062957271447273528) (lf 123709890978005) (lf 123709890978005)) (lf 3187075) (lf 117653516156952))) (node (node (node (lf 5033271307) (lf 105564391079976) (lf 5033271307) (lf 5033271307)) (node (lf 11953868503918561476612) (lf 111057050353684) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 136904835915945) (lf 3408225)) (node (node (lf 46731190542357) (lf 8264961095818015064110) (lf 46731190542357) (lf 46731190542357)) (node (lf 8781650092566125297806) (lf 1062924286098046984) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 141303419347153) (lf 702640708586242064)) (node (node (lf 6509830173) (lf 119859653066816) (lf 6509830173) (lf 6509830173)) (node (lf 118211661586583) (lf 129753781469226) (lf 118211661586583) (lf 118211661586583)) (lf 16980599021) (lf 116553870049304)) (node (node (lf 1071961176664260774) (lf 1117010363385823308) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 778319) (lf 3326229) (lf 1080983764853276696)))) (node (node (node (node (lf 1138823) (lf 9150422815860589019164) (lf 1138823) (lf 1138823)) (node (lf 66524279136297) (lf 8265123242996786741326) (lf 66524279136297) (lf 66524279136297)) (lf 1990885) (lf 3277107)) (node (node (lf 702640716170477700) (lf 8265105207707556298792) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1663051) (lf 14093639762) (lf 1663051) (lf 1663051)) (lf 16846250187) (lf 3178869)) (node (node (lf 3959660571) (lf 9150422830154240180278) (lf 3959660571) (lf 3959660571)) (node (lf 132506252353681) (lf 129751768203276) (lf 132506252353681) (lf 132506252353681)) (lf 8121147479) (lf 123154966773776)) (node (node (lf 30239724216359) (lf 9298239982621621616704) (lf 30239724216359) (lf 30239724216359)) (node (lf 104576584825608357357961242) (lf 120959433146436) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2056431) (lf 1080963973643681816))) (node (node (node (lf 1613957) (lf 954848888547278876) (lf 1613957) (lf 1613957)) (node (lf 2072769) (lf 9298240000213807661152) (lf 2072769) (lf 2072769)) (lf 15906709733) (lf 3178821)) (node (node (lf 13892706439) (lf 102259682132012) (lf 13892706439) (lf 13892706439)) (node (lf 44535388921869) (lf 909834883244310596) (lf 44535388921869) (lf 44535388921869)) (lf 138554573168868) (lf 3506559)) (node (node (lf 10478164980977407000588) (lf 7822347328837284118582) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8929206034056095482002) (lf 409620) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 66528306077753) (lf 9298122862643030704144)) (node (node (lf 31338833174537) (lf 117661971955796) (lf 31338833174537) (lf 31338833174537)) (node (lf 68725718605901) (lf 13959594064) (lf 68725718605901) (lf 68725718605901)) (lf 8657969217) (lf 1135012667535654936))) (node (node (node (lf 9739988966106397196292) (lf 1008898681950535720) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1441222253865320480) (lf 882782499154460684) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 16577781959) (lf 3244369)) (node (node (lf 7674566190327676371080) (lf 116553870311468) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 59929625468941) (lf 1062963868517261392) (lf 59929625468941) (lf 59929625468941)) (lf 1974385) (lf 14631329882)) (node (node (lf 1319063) (lf 1080966172667117626) (lf 1319063) (lf 1319063)) (node (lf 51132995510293) (lf 11140481062) (lf 51132995510293) (lf 51132995510293)) (lf 16846315707) (lf 864783491727163416)) (node (node (lf 128655344099466) (lf 136354475212896) (lf 128655344099466) (lf 128655344099466)) (node (lf 121510733455517) (lf 1062970465587003448) (lf 121510733455517) (lf 121510733455517)) (lf 3211529) (lf 136347495530520))) (node (node (node (lf 11476770955) (lf 8855301938875533361192) (lf 11476770955) (lf 11476770955)) (node (lf 125358554259650) (lf 129749620613140) (lf 125358554259650) (lf 125358554259650)) (lf 136905372803241) (lf 3539297)) (node (node (lf 10182981046450943836164) (lf 8265006131814288850990) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 53331750412365) (lf 9127264264) (lf 53331750412365) (lf 53331750412365)) (lf 1085498367919587536) (lf 85771570872336)) (node (node (lf 4362346513) (lf 138551351017536) (lf 4362346513) (lf 4362346513)) (node (lf 1108007568553951382) (lf 13153894450) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 17249050845) (lf 136347495268376)) (node (node (lf 11289920815357227327522) (lf 1117012562409111628) (lf 11289920815357227327522) (lf 11289920815357227327522)) (lf 1827023) (lf 3359007) (lf 1117024657037197336)))) (node (node (node (node (lf 873778601320824964) (lf 8265006121918684200988) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 66524816023577) (lf 9150666037728258162766) (lf 66524816023577) (lf 66524816023577)) (lf 1892547) (lf 3359035)) (node (node (lf 85771571798148) (lf 8855446054063609479208) (lf 85771571798148) (lf 85771571798148)) (node (lf 99739700883462732043010058) (lf 15570108511) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1941613) (lf 3252619)) (node (node (lf 10537361555) (lf 8265006136212335362102) (lf 10537361555) (lf 10537361555)) (node (lf 131956429430928) (lf 936825693676175372) (lf 131956429430928) (lf 131956429430928)) (lf 16712130775) (lf 963849490866470928)) (node (node (lf 100617059377319) (lf 14630469708) (lf 100617059377319) (lf 100617059377319)) (node (lf 138003542139083) (lf 111063962566726) (lf 138003542139083) (lf 138003542139083)) (lf 1958111) (lf 12482723864))) (node (node (node (lf 9597689991) (lf 1116978477548535836) (lf 9597689991) (lf 9597689991)) (node (lf 532543) (lf 12818907144) (lf 532543) (lf 532543)) (lf 1941733) (lf 3293509)) (node (node (lf 10035172900632860393480) (lf 1008911876090232876) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 59929625469003) (lf 1044942878508122180) (lf 59929625469003) (lf 59929625469003)) (lf 7449960527) (lf 116561319460888)) (node (node (lf 10805813389) (lf 8855446061760190873654) (lf 10805813389) (lf 10805813389)) (node (lf 7852433491) (lf 13556596756) (lf 7852433491) (lf 7852433491)) (lf 140754200477928) (lf 783712100156669976)) (node (node (lf 11342766217) (lf 136353669906516) (lf 11342766217) (lf 11342766217)) (node (lf 53332555702301) (lf 14764900444) (lf 53332555702301) (lf 53332555702301)) (lf 17249050849) (lf 14362001432))) (node (node (node (lf 9740061028098951421956) (lf 100066832859176) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 614467) (lf 990868890211549196) (lf 614467) (lf 614467)) (lf 1908841) (lf 3391835)) (node (node (lf 936836693155217544) (lf 138546787221548) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 114912858300615) (lf 1062970465587028060) (lf 114912858300615) (lf 114912858300615)) (lf 13577380161132323242064) (lf 16913031292)) (node (node (lf 1269903) (lf 9150566947541339553850) (lf 1269903) (lf 1269903)) (node (lf 120960574963908) (lf 127554489745446) (lf 120960574963908) (lf 120960574963908)) (lf 2072701) (lf 1008898681950502936)) (node (node (lf 1351139264859291660) (lf 138555109113976) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 139103322218653) (lf 8117513256112264724548) (lf 139103322218653) (lf 139103322218653)) (lf 3178765) (lf 1008919572671741976))) (node (node (node (lf 11476885643) (lf 116559507521576) (lf 11476885643) (lf 11476885643)) (node (lf 12027736550504854511682) (lf 11409285162) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 1117024664621465768) (lf 3178857)) (node (node (lf 12282159251) (lf 116559910174766) (lf 12282159251) (lf 12282159251)) (node (lf 53331750412305) (lf 127552476479496) (lf 53331750412305) (lf 53331750412305)) (lf 1990771) (lf 756683907336044560)) (node (node (lf 12953329821) (lf 1116998268757835840) (lf 12953329821) (lf 12953329821)) (node (lf 5839167513) (lf 15838576690) (lf 5839167513) (lf 5839167513)) (lf 1056879) (lf 11677319192)) (node (node (lf 31339772796967) (lf 1135030259721961548) (lf 31339772796967) (lf 31339772796967)) (lf 123709890896033) (lf 3211559) (lf 8264898035527627112476))))) (node (node (node (node (node (lf 286725) (lf 9297942725255005323292) (lf 286725) (lf 286725)) (node (lf 135252682399910) (lf 8043735292514105196622) (lf 135252682399910) (lf 135252682399910)) (lf 1153045214564843680) (lf 3391789)) (node (node (lf 24740957921293) (lf 136350717116456) (lf 24740957921293) (lf 24740957921293)) (node (lf 127008023109831) (lf 13154115652) (lf 127008023109831) (lf 127008023109831)) (lf 7181262891) (lf 3285391)) (node (node (lf 963870385950048390) (lf 1008901980485681198) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 62128917192721) (lf 9395650572) (lf 62128917192721) (lf 62128917192721)) (lf 137455464243410) (lf 837748700628860944)) (node (node (lf 319523) (lf 9150539929242110165056) (lf 319523) (lf 319523)) (node (lf 6510256153) (lf 14764703800) (lf 6510256153) (lf 6510256153)) (lf 115457138689183988937637950) (lf 1135002771930857496))) (node (node (node (lf 4630618117) (lf 116558702215196) (lf 4630618117) (lf 4630618117)) (node (lf 12550758555) (lf 9150593984532266614870) (lf 12550758555) (lf 12550758555)) (lf 1876069) (lf 3375425)) (node (node (lf 9731956875) (lf 12214255660) (lf 9731956875) (lf 9731956875)) (node (lf 129206509461643) (lf 107758515421234) (lf 129206509461643) (lf 129206509461643)) (lf 139104396091627) (lf 3391869)) (node (node (lf 12550627467) (lf 123157516910646) (lf 12550627467) (lf 12550627467)) (node (lf 133605361361107) (lf 7453376395475658784780) (lf 133605361361107) (lf 133605361361107)) (lf 16577781943) (lf 8043708236831480463376)) (node (node (lf 127004935774343) (lf 116562057658446) (lf 127004935774343) (lf 127004935774343)) (node (lf 9224371956933029675162) (lf 114362765934666) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8658067569) (lf 12885426200))) (node (node (node (lf 13355835527) (lf 9150566931048665137180) (lf 13355835527) (lf 13355835527)) (node (lf 1564859) (lf 1062924286098661384) (lf 1564859) (lf 1564859)) (lf 6912794663) (lf 3342663)) (node (node (lf 114908697059469) (lf 14227767340) (lf 114908697059469) (lf 114908697059469)) (node (lf 44535388872717) (lf 936859779543466058) (lf 44535388872717) (lf 44535388872717)) (lf 16175194287) (lf 963877533110681628)) (node (node (lf 270351) (lf 9150449853951027707962) (lf 270351) (lf 270351)) (node (lf 64327135158293) (lf 950292) (lf 64327135158293) (lf 64327135158293)) (lf 8389615707) (lf 954848888546885656)) (node (node (lf 1400875) (lf 136353804124246) (lf 1400875) (lf 1400875)) (node (lf 68725718491165) (lf 936856480001851448) (lf 68725718491165) (lf 68725718491165)) (lf 17248952513) (lf 16912449560))) (node (node (node (lf 92368641532038) (lf 9297978760649094119464) (lf 92368641532038) (lf 92368641532038)) (node (lf 1728707) (lf 107758515421204) (lf 1728707) (lf 1728707)) (lf 13282196222757368004648) (lf 3293533)) (node (node (lf 14161240211) (lf 1117024657037197356) (lf 14161240211) (lf 14161240211)) (node (lf 113813078204559) (lf 630578718380752904) (lf 113813078204559) (lf 113813078204559)) (lf 132507192074449) (lf 1008923977362178134)) (node (node (lf 2214830105) (lf 113262583201856) (lf 2214830105) (lf 2214830105)) (node (lf 1761367) (lf 107763548586026) (lf 1761367) (lf 1761367)) (lf 14020088513050675347548) (lf 105557411594264)) (node (node (lf 96218744414351) (lf 1135020364117164108) (lf 96218744414351) (lf 96218744414351)) (node (lf 794719) (lf 8707809069770579001418) (lf 794719) (lf 794719)) (lf 3195157) (lf 1080980466318344216)))) (node (node (node (node (lf 1138821) (lf 102265050841116) (lf 1138821) (lf 1138821)) (node (lf 35737953558553) (lf 8855401038958056620110) (lf 35737953558553) (lf 35737953558553)) (lf 106994141370981130044981282) (lf 3457327)) (node (node (lf 81000834017446539126980612) (lf 1116985074618302504) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1035941177349128326) (lf 13556768842) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 15906726059) (lf 3482023)) (node (node (lf 3825410069) (lf 9150666020136072118318) (lf 3825410069) (lf 3825410069)) (node (lf 132506252353743) (lf 114358605185036) (lf 132506252353743) (lf 132506252353743)) (lf 13724918087124272316500) (lf 113259361976336)) (node (node (lf 1876137) (lf 9150593972437638709312) (lf 1876137) (lf 1876137)) (node (lf 1549291054145634328) (lf 108864805060676) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 2105567) (lf 100060658843672))) (node (node (node (lf 13221568645) (lf 131951865233436) (lf 13221568645) (lf 13221568645)) (node (lf 1532061) (lf 8855446081551400173658) (lf 1532061) (lf 1532061)) (lf 7852630117) (lf 3506497)) (node (node (lf 11745222795) (lf 1116992771199516716) (lf 11745222795) (lf 11745222795)) (node (lf 1053962173196812426) (lf 114355585286200) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 131957302051044) (lf 3539325)) (node (node (lf 51129237020685) (lf 1080963973643862070) (lf 51129237020685) (lf 51129237020685)) (node (lf 8043744303020015894674) (lf 8707854071681992327180) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8121147497) (lf 9150539902853831098384)) (node (node (lf 1035927981128999046) (lf 131955220676686) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 53332555817037) (lf 120960238452816) (lf 53332555817037) (lf 53332555817037)) (lf 8658034785) (lf 1008911876090232856))) (node (node (node (lf 7305658333200028598407) (lf 819747494782402600) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1441187619047669792) (lf 12818939916) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 15638257831) (lf 3359055)) (node (node (lf 114909770817677) (lf 16107044908) (lf 114909770817677) (lf 114909770817677)) (node (lf 59929625468997) (lf 945870277333106768) (lf 59929625468997) (lf 59929625468997)) (lf 16040911023) (lf 13826023502)) (node (node (lf 778255) (lf 131953878499386) (lf 778255) (lf 778255)) (node (lf 5704818709) (lf 990899676335603732) (lf 5704818709) (lf 5704818709)) (lf 16980599019) (lf 1134992876326060056)) (node (node (lf 102266259726474) (lf 136354072559706) (lf 102266259726474) (lf 102266259726474)) (node (lf 139103322218715) (lf 990902974870536248) (lf 139103322218715) (lf 139103322218715)) (lf 3195139) (lf 119852807847960))) (node (node (node (lf 5033517067) (lf 864783492532666408) (lf 5033517067) (lf 5033517067)) (node (lf 11953940561512599404548) (lf 114355585286164) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 136905372803301) (lf 3473761)) (node (node (lf 83418980732527781374738436) (lf 9150404811357684154414) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8781650092566125265038) (lf 91268592222216) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 141303419314385) (lf 864770297587499024)) (node (node (lf 2214797329) (lf 123158187999296) (lf 2214797329) (lf 2214797329)) (node (lf 135804116066455) (lf 11409457194) (lf 135804116066455) (lf 135804116066455)) (lf 16980599005) (lf 117653515894808)) (node (node (lf 1071961176664260750) (lf 1135024762163740748) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 1843423) (lf 3391773) (lf 1117012562409111576)))) (node (node (node (node (lf 1204359) (lf 9297996768450533867548) (lf 1204359) (lf 1204359)) (node (lf 66524279136281) (lf 8855419053356566134862) (lf 66524279136281) (lf 66524279136281)) (lf 1876163) (lf 3309875)) (node (node (lf 79174300680324) (lf 8855401018067335692328) (lf 79174300680324) (lf 79174300680324)) (node (lf 50033081294923) (lf 14765514844) (lf 50033081294923) (lf 50033081294923)) (lf 16846250155) (lf 3195253)) (node (node (lf 6107144219) (lf 105565330604086) (lf 6107144219) (lf 6107144219)) (node (lf 131956429430990) (lf 9396191244) (lf 131956429430990) (lf 131956429430990)) (lf 7986667575) (lf 131951059927056)) (node (node (lf 56628540137479) (lf 13825065036) (lf 56628540137479) (lf 56628540137479)) (node (lf 104576584825608357357895706) (lf 127556503011396) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2023663) (lf 1116992771199516696))) (node (node (node (lf 2617319431) (lf 963856087936237596) (lf 2617319431) (lf 2617319431)) (node (lf 2072733) (lf 9298276037806919712880) (lf 2072733) (lf 2072733)) (lf 15638241477) (lf 3195205)) (node (node (lf 13892968591) (lf 1008908577555300396) (lf 13892968591) (lf 13892968591)) (node (lf 51132458688581) (lf 936856481008582724) (lf 51132458688581) (lf 51132458688581)) (lf 1957999) (lf 13087408144)) (node (node (lf 10478164982626875768844) (lf 9150512902146787754038) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1744981) (lf 458772) (lf 1744981) (lf 1744981)) (lf 8121131065) (lf 8265123208911926280208)) (node (node (lf 57728185999399) (lf 119860995244116) (lf 57728185999399) (lf 57728185999399)) (node (lf 51133398229021) (lf 129756465823826) (lf 51133398229021) (lf 51133398229021)) (lf 8657838145) (lf 622616))) (node (node (node (lf 9740061023700435124228) (lf 1116985074618040360) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 140750441922720) (lf 891789698409218060) (lf 140750441922720) (lf 140750441922720)) (lf 16577781927) (lf 3277139)) (node (node (lf 936828446616682632) (lf 119852807847980) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1695823) (lf 1044950569250971730) (lf 1695823) (lf 1695823)) (lf 62129722695761) (lf 15033983072)) (node (node (lf 1319055) (lf 1116994970222952506) (lf 1319055) (lf 1319055)) (node (lf 64327672045589) (lf 11140530214) (lf 64327672045589) (lf 64327672045589)) (lf 16846250203) (lf 11274616856)) (node (node (lf 1053944579064422538) (lf 138553498501216) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 139103053766813) (lf 1062977062656868408) (lf 139103053766813) (lf 139103053766813)) (lf 3260681) (lf 138546787221528))) (node (node (node (lf 13624254603) (lf 9150449844055423057960) (lf 13624254603) (lf 13624254603)) (node (lf 116561454579844) (lf 12819152934) (lf 116561454579844) (lf 116561454579844)) (lf 1117024664621465828) (lf 3162467)) (node (node (lf 10182981046451145187332) (lf 9150449847353957941294) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 62127843434573) (lf 107761266884616) (lf 62127843434573) (lf 62127843434573)) (lf 1153054011731837136) (lf 7822122127965194256400)) (node (node (lf 6509830161) (lf 963875879145537600) (lf 6509830161) (lf 6509830161)) (node (lf 1108007568553853078) (lf 13288128562) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16980484317) (lf 138546786959384)) (node (node (lf 11289920813158002606098) (lf 1135026961187029068) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1843297) (lf 3473695) (lf 1135039055815114776)))) (node (node (node (node (lf 1089541) (lf 8855301932278463594524) (lf 1089541) (lf 1089541)) (node (lf 66524279021593) (lf 9298239990318203011150) (lf 66524279021593) (lf 66524279021593)) (lf 1990891) (lf 3391803)) (node (node (lf 1171471) (lf 9150593959243499175976) (lf 1171471) (lf 1171471)) (node (lf 99740291179273090748661770) (lf 15839256684) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 68727060930637) (lf 3449251)) (node (node (lf 10537361547) (lf 8855301946572114755638) (lf 10537361547) (lf 10537361547)) (node (lf 50033618231379) (lf 1062926485121597452) (lf 50033618231379) (lf 50033618231379)) (lf 16712130743) (lf 981863889644388368)) (node (node (lf 96218610196615) (lf 15033172044) (lf 96218610196615) (lf 96218610196615)) (node (lf 121510733373595) (lf 114362497499206) (lf 121510733373595) (lf 121510733373595)) (lf 1958079) (lf 102259682131992))) (node (node (node (lf 10134560903) (lf 8043708243428550230044) (lf 10134560903) (lf 10134560903)) (node (lf 516155) (lf 9127583752) (lf 516155) (lf 516155)) (lf 1876165) (lf 3342661)) (node (node (lf 10035389073414974177288) (lf 1116998268757737516) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 51132458688525) (lf 1044942872669577284) (lf 51132458688525) (lf 51132458688525)) (lf 7449731119) (lf 117660831105048)) (node (node (lf 121506840682637) (lf 9150666024534118629430) (lf 121506840682637) (lf 121506840682637)) (node (lf 5704933397) (lf 13959299092) (lf 5704933397) (lf 5704933397)) (lf 17181909238) (lf 819740897712504856)) (node (node (lf 15637749927) (lf 138552693194836) (lf 15637749927) (lf 15637749927)) (node (lf 68725987057693) (lf 129757942218856) (lf 68725987057693) (lf 68725987057693)) (lf 17249018097) (lf 14630469656))) (node (node (node (lf 92918464454791) (lf 7600878305864728363048) (lf 92918464454791) (lf 92918464454791)) (node (lf 680003) (lf 1044912086343999500) (lf 680003) (lf 680003)) (lf 66528037642281) (lf 3490139)) (node (node (lf 1204243) (lf 1008926169741606956) (lf 1204243) (lf 1204243)) (node (lf 131405666967755) (lf 1062977062656868447) (lf 131405666967755) (lf 131405666967755)) (lf 13577380161132323209296) (lf 116561319460940)) (node (node (lf 1237135) (lf 8855446063959214129210) (lf 1237135) (lf 1237135)) (node (lf 14765695186) (lf 129753513033766) (lf 14765695186) (lf 14765695186)) (lf 68727329366109) (lf 1080956277062172696)) (node (node (lf 164933992292364) (lf 954876376337989708) (lf 164933992292364) (lf 164933992292364)) (node (lf 1135030266232520860) (lf 945863681672626244) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3375377) (lf 1080977167783411736))) (node (node (node (lf 13624369291) (lf 117659019165736) (lf 13624369291) (lf 13624369291)) (node (lf 12027664488512300269574) (lf 936842187357421610) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1117024664621449384) (lf 3211625)) (node (node (lf 14429642899) (lf 123156980039726) (lf 14429642899) (lf 14429642899)) (node (lf 62127843434513) (lf 129751499767816) (lf 62127843434513) (lf 62127843434513)) (lf 7852679251) (lf 7600815242275805528080)) (node (node (lf 15100813469) (lf 1135012667535753280) (lf 15100813469) (lf 15100813469)) (node (lf 8120967255) (lf 13153894456) (lf 8120967255) (lf 8120967255)) (lf 1056863) (lf 95662612267032)) (node (node (lf 65424633258007) (lf 1117024657037197388) (lf 65424633258007) (lf 65424633258007)) (lf 1153045214564942032) (lf 3260711) (lf 10469343260))))) (node (node (node (node (node (lf 155655) (lf 7084369465202851627036) (lf 155655) (lf 155655)) (node (lf 135252682399894) (lf 8265096221399022469198) (lf 135252682399894) (lf 135252682399894)) (lf 942181) (lf 3457325)) (node (node (lf 42333143965709) (lf 138549740404776) (lf 42333143965709) (lf 42333143965709)) (node (lf 118211393151111) (lf 13289119814) (lf 118211393151111) (lf 118211393151111)) (lf 16040960235) (lf 3375473)) (node (node (lf 31337759301641) (lf 1116988373153185838) (lf 31337759301641) (lf 31337759301641)) (node (lf 12396644407632502292496) (lf 9395699724) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 68727597867093) (lf 105562780467216)) (node (node (lf 352291) (lf 8265123235300205346880) (lf 352291) (lf 352291)) (node (lf 8120868889) (lf 15570108472) (lf 8120868889) (lf 8120868889)) (lf 2105595) (lf 837769590141796376))) (node (node (node (lf 4630683653) (lf 117658213859356) (lf 4630683653) (lf 4630683653)) (node (lf 16845856939) (lf 9150666042126304673878) (lf 16845856939) (lf 16845856939)) (lf 7315726437) (lf 3408193)) (node (node (lf 9731956871) (lf 100060658843692) (lf 9731956871) (lf 9731956871)) (node (lf 1053962173398212802) (lf 111057050353714) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 139104396091621) (lf 3416479)) (node (node (lf 14698373275) (lf 131953610063926) (lf 14698373275) (lf 14698373275)) (node (lf 133605361377491) (lf 7748542315054057996300) (lf 133605361377491) (lf 133605361377491)) (lf 16577650871) (lf 9150512881256066826256)) (node (node (lf 819750800968704134) (lf 117661569302606) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 9224371956933029609626) (lf 120959835799626) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 8658067553) (lf 105558217064472))) (node (node (node (lf 11208417415) (lf 8855446047466539712540) (lf 11208417415) (lf 11208417415)) (node (lf 1564855) (lf 76972189450252) (lf 1564855) (lf 1564855)) (lf 16040927463) (lf 3162443)) (node (node (lf 114908697059465) (lf 14362001452) (lf 114908697059465) (lf 114908697059465)) (node (lf 59929625501773) (lf 990902975072010314) (lf 59929625501773) (lf 59929625501773)) (lf 16040943823) (lf 13087653934)) (node (node (lf 778273) (lf 12482871354) (lf 778273) (lf 778273)) (node (lf 6241820741) (lf 107756703383572) (lf 6241820741) (lf 6241820741)) (lf 8389615675) (lf 1008892084880637976)) (node (node (lf 32438747504683) (lf 138552827412566) (lf 32438747504683) (lf 32438747504683)) (node (lf 105181121531399715726983244) (lf 945863679390810168) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 17248821441) (lf 113254932774936))) (node (node (node (lf 92368641532036) (lf 102265856147496) (lf 92368641532036) (lf 92368641532036)) (node (lf 1613893) (lf 108864469516308) (lf 1613893) (lf 1613893)) (lf 136905372803303) (lf 3318163)) (node (node (lf 115459056910483) (lf 1135043453861691436) (lf 115459056910483) (lf 115459056910483)) (node (lf 8781650092566125297862) (lf 9126969352) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 141303419347177) (lf 1117010368419266646)) (node (node (lf 2214830097) (lf 116561118134336) (lf 2214830097) (lf 2214830097)) (node (lf 5839151175) (lf 114360618450986) (lf 5839151175) (lf 5839151175)) (lf 14020102025498824900700) (lf 360472)) (node (node (lf 131403384971431) (lf 963886874261880908) (lf 131403384971431) (lf 131403384971431)) (node (lf 778331) (lf 1062977063193772136) (lf 778331) (lf 778331)) (lf 3277077) (lf 1008923970718318616)))) (node (node (node (node (lf 1204357) (lf 8264979100320919928860) (lf 1204357) (lf 1204357)) (node (lf 66524816023607) (lf 9150548944137946316878) (lf 66524816023607) (lf 66524816023607)) (lf 1892581) (lf 3506479)) (node (node (lf 86321394720907) (lf 8265069178910537269288) (lf 86321394720907) (lf 86321394720907)) (node (lf 1035945575395639430) (lf 13960208464) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 16040943819) (lf 3506545)) (node (node (lf 31338296188937) (lf 9298276001523035996206) (lf 31338296188937) (lf 31338296188937)) (node (lf 123709085573265) (lf 120955675049996) (lf 123709085573265) (lf 123709085573265)) (lf 13724936101522781798484) (lf 116557896908816)) (node (node (lf 15302197380) (lf 9298167925027583557696) (lf 15302197380) (lf 15302197380)) (node (lf 12691900407449786155032) (lf 111063828348996) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 2105535) (lf 927841584031383576))) (node (node (node (lf 1155205) (lf 136349911810076) (lf 1155205) (lf 1155205)) (node (lf 2072763) (lf 9150666044325327929434) (lf 2072763) (lf 2072763)) (lf 7315693637) (lf 3522881)) (node (node (lf 13892706443) (lf 1135007169977434156) (lf 13892706443) (lf 13892706443)) (node (lf 44535388921925) (lf 129749620613176) (lf 44535388921925) (lf 44535388921925)) (lf 138554573168874) (lf 3359103)) (node (node (lf 10478164982626875818004) (lf 1116992771199696950) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 8929188018558074372242) (lf 11140382740) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 66528440295481) (lf 8855401004873196158992)) (node (node (lf 1035927981531652230) (lf 136353267253326) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 68725987057755) (lf 127557308317776) (lf 68725987057755) (lf 68725987057755)) (lf 8658034753) (lf 1080969471201902616))) (node (node (node (lf 22541666230281) (lf 864783491727196200) (lf 22541666230281) (lf 22541666230281)) (node (lf 1441222253865320504) (lf 9396019212) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 16040911047) (lf 3539279)) (node (node (lf 114909770817673) (lf 16643981356) (lf 114909770817673) (lf 114909770817673)) (node (lf 51132458639373) (lf 990906273606893648) (lf 51132458639373) (lf 51132458639373)) (lf 16040714415) (lf 14228676692)) (node (node (lf 86441664369572614215221262) (lf 136351925076026) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7852433429) (lf 945866977925742612) (lf 7852433429) (lf 7852433429)) (lf 16980599003) (lf 92361929850904)) (node (node (lf 128655344124075) (lf 138553095848026) (lf 128655344124075) (lf 128655344124075)) (node (lf 123709890977949) (lf 1062960569982206008) (lf 123709890977949) (lf 123709890977949)) (lf 3219847) (lf 123151745384472))) (node (node (node (lf 9597722763) (lf 7600923341861002149928) (lf 9597722763) (lf 9597722763)) (node (lf 11953940565910645915652) (lf 115455096930324) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 132506789388457) (lf 3490145)) (node (node (lf 10182981046451145187346) (lf 9297996778346138517550) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 8781650092016033906830) (lf 93467615510536) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 9445818464107210014928) (lf 9663873040)) (node (node (lf 4362346521) (lf 131954281152576) (lf 4362346521) (lf 4362346521)) (node (lf 1108007568553951430) (lf 936842186350542890) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 141304224653533) (lf 123151745122328)) (node (node (lf 1071961176664227982) (lf 1008926169741606988) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1827035) (lf 3490077) (lf 1080987063388209176)))) (node (node (node (node (lf 1204363) (lf 105563585773596) (lf 1204363) (lf 1204363)) (node (lf 35737953443865) (lf 9150566958536455831630) (lf 35737953443865) (lf 35737953443865)) (lf 1925351) (lf 3326259)) (node (node (lf 85771571798154) (lf 8265123222106065813544) (lf 85771571798154) (lf 85771571798154)) (node (lf 58829174317131) (lf 14764728412) (lf 58829174317131) (lf 58829174317131)) (lf 15772246187) (lf 3277173)) (node (node (lf 3959644179) (lf 864791189114060854) (lf 3959644179) (lf 3959644179)) (node (lf 123159329751184) (lf 882782497342423052) (lf 123159329751184) (lf 123159329751184)) (lf 16712130803) (lf 136349106503696)) (node (node (lf 88859811084653856798556166) (lf 14227767372) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510733439179) (lf 129755526299716) (lf 121510733439179) (lf 121510733439179)) (lf 2023647) (lf 1135007169977434136))) (node (node (node (lf 4764803079) (lf 981870486714155036) (lf 4764803079) (lf 4764803079)) (node (lf 138551351525532) (lf 630578720997998600) (lf 138551351525532) (lf 138551351525532)) (lf 1908965) (lf 3227973)) (node (node (lf 1187857) (lf 12885426220) (lf 1187857) (lf 1187857)) (node (lf 59928551710789) (lf 945863680263340100) (lf 59928551710789) (lf 59928551710789)) (lf 7584211023) (lf 954870333050617872)) (node (node (lf 10537361549) (lf 8265096208204882935862) (lf 10537361549) (lf 10537361549)) (node (lf 6241820755) (lf 13153894420) (lf 6241820755) (lf 6241820755)) (lf 8121032761) (lf 9150593946049359642640)) (node (node (lf 57727112241161) (lf 123159530176596) (lf 57727112241161) (lf 57727112241161)) (node (lf 68725718605853) (lf 14093811794) (lf 68725718605853) (lf 68725718605853)) (lf 17249050873) (lf 13825064984))) (node (node (node (lf 9740061028098481635332) (lf 8264925063722461151272) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 565315) (lf 909804096918732812) (lf 565315) (lf 565315)) (lf 15503777959) (lf 3211609)) (node (node (lf 936836693155233932) (lf 123151745384492) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 44535523139655) (lf 1062964968028889170) (lf 44535523139655) (lf 44535523139655)) (lf 13577380161132323242088) (lf 16107724912)) (node (node (lf 1564833) (lf 1135009369000869946) (lf 1564833) (lf 1564833)) (node (lf 64327135043605) (lf 107763280150566) (lf 64327135043605) (lf 64327135043605)) (lf 16846250171) (lf 92364077334552)) (node (node (lf 59926403964941) (lf 136355548954736) (lf 59926403964941) (lf 59926403964941)) (node (lf 139103322218709) (lf 7453376426261984362564) (lf 139103322218709) (lf 139103322218709)) (lf 3293449) (lf 954876376337989656))) (node (node (node (lf 11476787339) (lf 9298023796645367906344) (lf 11476787339) (lf 11476787339)) (node (lf 125357547602052) (lf 990883183862710310) (lf 125357547602052) (lf 125357547602052)) (lf 1080992019110461608) (lf 3195235)) (node (node (lf 5838675991) (lf 11677564974) (lf 5838675991) (lf 5838675991)) (node (lf 44535523155985) (lf 108860778528776) (lf 44535523155985) (lf 44535523155985)) (lf 1153054011731804368) (lf 7895909104260166680592)) (node (node (lf 6510092321) (lf 1008911876090331200) (lf 6510092321) (lf 6510092321)) (node (lf 6510272597) (lf 13959299122) (lf 6510272597) (lf 6510272597)) (lf 1153060609606910172) (lf 819750793317302296)) (node (node (lf 11289920815357025861650) (lf 1080987063388209228) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 6510321745) (lf 3522847) (lf 92369446043676)))) (node (node (node (node (lf 1409359877) (lf 9150449837458353291292) (lf 1409359877) (lf 1409359877)) (node (lf 1531963) (lf 9298276019115222040654) (lf 1531963) (lf 1531963)) (lf 1925315) (lf 3506491)) (node (node (lf 3154255887) (lf 9150666016837537234984) (lf 3154255887) (lf 3154255887)) (node (lf 99740291233317385788735498) (lf 15838576735) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 68727060930605) (lf 3187075)) (node (node (lf 12550643867) (lf 9150449851752004452406) (lf 12550643867) (lf 12550643867)) (node (lf 102158438020456222141603906) (lf 7453367388276404027404) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16577880279) (lf 1080943082922934288)) (node (node (lf 127005338443943) (lf 16107044940) (lf 127005338443943) (lf 127005338443943)) (node (lf 138003407855819) (lf 127556637229126) (lf 138003407855819) (lf 138003407855819)) (lf 9445859000902036996286) (lf 1008908577555300376))) (node (node (node (lf 11208302727) (lf 9150512887853136592924) (lf 11208302727) (lf 11208302727)) (node (lf 516151) (lf 74773166489608) (lf 516151) (lf 516151)) (lf 1892455) (lf 3162439)) (node (node (lf 10035389081661512728588) (lf 1135012667535654956) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 59928551710733) (lf 1062957271447494724) (lf 59928551710733) (lf 59928551710733)) (lf 16175194347) (lf 123158389325848)) (node (node (lf 14832345229) (lf 9298239977124063477814) (lf 14832345229) (lf 14832345229)) (node (lf 51132995624981) (lf 14764703764) (lf 51132995624981) (lf 51132995624981)) (lf 16712122600) (lf 837755296490422296)) (node (node (lf 128104447402121) (lf 119861129461846) (lf 128104447402121) (lf 128104447402121)) (node (lf 68725718556749) (lf 15570206824) (lf 68725718556749) (lf 68725718556749)) (lf 17249018081) (lf 15033171992))) (node (node (node (lf 92918464454789) (lf 8264961092519480180776) (lf 92918464454789) (lf 92918464454789)) (node (lf 1614019) (lf 1062926485121916940) (lf 1614019) (lf 1614019)) (lf 13282196226605860044900) (lf 3178845)) (node (node (lf 3422724115) (lf 1080987063388209196) (lf 3422724115) (lf 3422724115)) (node (lf 114912858300559) (lf 127556167565416) (lf 114912858300559) (lf 114912858300559)) (lf 13577380161132188991568) (lf 963886881576763476)) (node (node (lf 1564823) (lf 9150593969139103825978) (lf 1564823) (lf 1564823)) (node (lf 14295908548) (lf 11141021734) (lf 14295908548) (lf 14295908548)) (lf 14020102025499227619436) (lf 1116985074618007576)) (node (node (lf 1433647) (lf 963883575726948428) (lf 1433647) (lf 1433647)) (node (lf 1135028616763703452) (lf 8707908145663846449220) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3457297) (lf 1117005965339246616))) (node (node (node (lf 13624500363) (lf 119858042454056) (lf 13624500363) (lf 13624500363)) (node (lf 12027736546106338197510) (lf 1564722) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1925227) (lf 3260777)) (node (node (lf 12282159239) (lf 131953073193006) (lf 12282159239) (lf 12282159239)) (node (lf 62128917192781) (lf 9127755784) (lf 62128917192781) (lf 62128917192781)) (lf 7852679219) (lf 8264898028930557345808)) (node (node (lf 12953329809) (lf 8043708263219759530048) (lf 12953329809) (lf 12953329809)) (node (lf 6510272537) (lf 13288128568) (lf 6510272537) (lf 6510272537)) (lf 1007727) (lf 1008901980485435416)) (node (node (lf 93696104730989123407757334) (lf 1135039055815114828) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1013431976714698912) (lf 3309863) (lf 1008892084880769052))))))
set_option maxRecDepth 524288 in
private def p18945 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1832303c68d0c0d19e635386a48cb71a9c32d461d8d4e1872302c6a70c0919d635886748b9b1ac42e6464d8d62193230dc6b10c3519de34286968cc71a1433146598d0a1962330c69b0cc1194e34d86528caf1a8432b46518d4219422fbc69f0bed172634f85c88b0b1acc2c246758d5e1612206c677081917de33a840c8beb19e4206414f8bea053a2f9c5f7029d17362f9814e8013173400445c98b920022110c23d0441088e11e82228537096c14d429984b60a621a3c34d068d323e0dd8c8e87df06f4648406787de019a12ac18304a92fa62da8be898ab098c62a4c5784c6315a61fc263187d307612b8c1c986705f46194c238082308a625c263189530ae12c8c2a982f097c60b4c3d87de30f2609c249182507ae12481ea83e309240f842ef87e60bba1d0c3ef074109d612f827484f3097c13c427384be09ca154c26305510a9e13182a685d30fcc17442e787e60b9a176c3f305d9081612382048413091c104432b84ca0caa114c24504512fee03b8bfa86670994199432d84ca0cb2147c261051d0dd61f8837486e70fc41b94203848e080a103c247040d0a36130828c85130984144428b84c20a2a155c26305550ab613182ac86630994198436f87e20dba1b8c3f106e110061f6840087530fbc1d443a587de0e921d1c3ef07450e9e1f783a697ef098c5fb43ff87da0ffa1fec3ed07f9100e1f68402852309841484caf8876316260cc3f11831307e1238c1e886b00c421a4cad898a13da655c0d9008606aa34ec02704dd186634e86189953303c0fa4ca7898a13c2652c50d194709bc650c63b0d31327e06f8794993b17a434c4c9b894a129c21142918096115c1484c99816202b400d426f84ae09ba64bc3d70801322e19d834f06962d2a42dcc9719161d54106885a9917085c6454c978f4a2454108886a992b09240548c12991f00ac6478c93881e063a648c44d18be002c0d64859822604ba2f8c6310be10e4e08c8549063a0e4a3f3c44d08f11e261c3838306f21f9a3a9c4c1097e108a3a8c78910b21d4c107875090b3086c10a88588f13087410982190f1131be21e8c6e976f16242c885768f2b095c01380f118e209ba3afc7950ebd247e132825f06bd21d65cc8b4506862eda431c7c3009e1c5a3cac795042e0834431479590ea084448f475f8f2a1d7c10587b0991f00fc0d64c8d88aa11442cf41f5831207d261ac5b918690cbe132832e99171e2c10587a49913110401b846500ae1a0634085d78cce175a643c44d0351321624b807f03a507be12481ee990710ac2324c8183d62ca626684c9084509ae12b826a96471c2c411808511812c861c0837f13a52c0e088810b160509562e38254963f2c7c5918b21056e2cb2591cb1f16520ad45914c7f885609ba595c207035d2ca615d8b1f96562ca41668b1e98fb2bcc05c8b0698f72cd40858af298f316442c385408ac316942b04c77885e09c231dc6670c7517a633385e898eb08742864c7384ae0b3c0968c1d185a31c631e85eb8c4617aa637c033031d2ffe22b8bfe98db10cc2268c4c85d70fb418780ab05d531ae25c849f09b531a62d4825098cf095c161842f04d9319662685b70b3d026e0c0809a880b171c20249fb82160d3c07848e389fe0d3c06f850f181e07da308c69f0c21036e06d849f094227ea06dc8d7093a238a06ac0db02aa0352202c3ed03061012631c0ab01a531862e9863498bf10dc0c74be984762fa262ec02104d92dbe0c3818916dd316e21b8c59805e063a62bc07505513156090811d0551314e1f884b30036046c0b14c518c4a18263588608989f19ac2f6c6a70bd931362a6854b0845026e05480d8812f025c006809a989701d41554c4997620adc5d24c4789260a9c2a88422988b090c12a4c43829202fa620c115072930361f980b5181930fe03a82ac987b154419283a498770f940bb8be907f230e6316866f8ce219ba61bc2450aae30d625f859e98670fb41ec84009863060c12a4c2f815205fc0684c2d86ae037c0794c2b888a00e414045d38d42174a2a1c4c509e914fe2a185890a7d30a62dc8576984f172c3194c258aea12ba611c415081e0a32610c55d06aa143a60fc5270206081a323c6470d3e18ca13bc019001a09da60ec431004e0d5c1384c1b89ce13842cf4c198a4e040c1b945e78d0a179a60bc03104ed305626184f4982713140f740678a9e0e92032c06700160192608c3ed080930261318c0889f3011c0d644f389e6162c27c4c09892e01fc1554005800a000c6044c0f8c221a7c3494c0d899e0baa0f6c24903d9302e1f984cf05dd302627f81f4980f0fcc17546438cce190a31fc69f0c8d172e2e5863e8c031a7c30046418c82192232ac2bb172517462e886548cfb11942e7c5cf0cf91426232840b0a11184e2e886128c83173c32045fb8d4217ea21ac25f086a09da0f4c24903d1301612f82768bf31a7c2fc45df8cda1a342ef44b381fa040400d44af896610442574c0381fe03ec00d4c0189ea10cc27b4bff809606b2129c23b04a52ff602e805f00352fee0f281cc8fd30e141c183770fd12fe63e989f906fe27aa5fbc11d02420ab25facbf5179e0b445e14bf5857e0ae45e54bf396f613545bc4bf1933a0c143854bef93a20c0438a4bed85fe0bd44d54beb8b1e16345a8c043008e058a1a3c339068e2d425f4c17704a1) (ReplayFast.packedGroup 6 0x84e10882131b4703c464e850c9b4301cc0e6423f888200dc11f4c838882320a6cfc58f0b3214f26cec02d1809366e1238249007e069a68cc30d1a3130b61888c2c9b3308f42a386749b2f16cc66ec17319b9365604381670261364e2e181810626100a6c8c58b1821363e0c083131a3136360aa8c069b1712342544d8982b20ea2684c0a31a11361e2c4859509e109ae01a802100ae31841354d858b6e14f26c1c5bf0a79360605280a7003532ee1ec85158b7e31ca110ccbb04a107fe0898547044103e628a80f903fd357e0bf8c44985f05fc0548c2f1abd35fe1de81309afb103c62c4c458b8231126bdc073191d35e62088c589aef300c1034d7589660dd2698c41108e9036e6bb80db11bd30be61780730462323e0178098876305ac1d84c2f815205fc6178d751a6231142c58c8f03dd35de06d8a33094627da6bacc2f1ac602a42c581ef007e35ce015806296431efc59089c09acb35943e14bf997f227141c487ba97f30df41bf87c281cb0e245fc40e381ca038c0b14d71894212744734d6f8eea12743b84d699ad212843fa4d6d86420dba6b5cd690fea12843ea4d698946127c3e84d67870a26ea6b2c3830f71358e0bf8c44963f0af458f4d61801a004c0314d5f83da162c6224d5d82fe356e2e28c449ab3002c00980989aaf05f41ec83fe9aab16a42a283b319e9349e0e884c71a4d354e26780b505d9334e0e38cd29a9f088c6a78252996b071c2a48119196a35461118d4f8c3a189a6a6c0731a9712340e846038972071c0ed86030c0e182431581e1028a32f239cc73913ad346e0bb8cb48e1b0bcc180870c8e730bfc4d047379a361cdc39c82ff0e41346e68d8301060a27f268dca31060627e21d8c1130a920ec430fc2230c3e04c2336c3c5093a16940b582ff19fe19b461a447d82ce16940438d1a88f711ec207847c9887059c2f085ef1885177e04381670602177a6a4c0a102ce0bec2efccff0bbe02fa6a3c32106e534ee2678d3a8b8f171c2004d458a8a158a6a1c4af162521266a18849078a27e26a1c3bd077220ea07dc0fb040535060818374986b169c61a4d3f993207ba69ec26504c60e8a69dc0b503dd34e66068c85188d193e2d28167093e02142f145f38be6193a69bc5870b1634d61d3815b180d34c662285890b1634c2339c5f10261187e2f7861e8cdb19b42bf86729a67173c2064d31833607bc0ae8208988f02d46234d2f8afe158a696c5cf0c6933ee0be8cfa9a57056c06c4d29805a09d2693c497180d3496229828e987305dc61c4c4998922e42691c1810b763042690c2530262347e2f7862c9a3b028405f4d1b893a34121edc5bb07b534662e18c10996f16ec65b4d17823604745fe4d158122314a689c11b023a006a677c5a919dd34465878b09056a2c2a687c2b9172d343628f859e9a170a54684c4bd05b1341e25e81e0857b341c16782bd171d341e5c982b9174d341604f84b90bc5340e2d482529a03027c05f4cff877a169c1404cfd8226151c1114cfb8b86100a67cc48d039d33de2d48cf584a633ce2b18cf18cf2189a677c17301123372676c1c7044533ae018827499ab16cc66a4ce983d207bc26481d299cf0f3420043958a920a541ca4ce598060822671c559075133861d483a706420f8266fc09f19bb094c65d80be99b3154c66c4cdb814e036266cc1230451335e25c8cd5997e1ab631784da8be317c43564cd3823215241114cd1807e06aa667c5a70772128c61acc350501310e6218130999b10e413943db82fa0f6c2014ccb82fa3042664c121074d331e22b828e998b04541db854507291abe2a386af0972071c635c6870c12186c63581e09987049c2ac83a6998303ac09744df8b2a0dd226cc4df0af6136265fc169197b16cc1294cbb8bc218b265cc0a903d932de1ed8c72996b16d41294c5d8152317261cc5b504a630e41404cb38d0a1372658c113026132965c982c5161d325e03a809899230b0c5844c8b8262313c14046918a9e0e9a317c62f0d2132060c0840098ff0d2c5be4c7783023042639c17d080131ae0a482228d1f0a04337868e98d319342ee4c5d898a07b2623c4cf03d921d6645887498832bd41a58afe9877174431c4c358ac619e43354255848609520bdc17b188930c601d803d02c5178e05f84db0bc61a42616c4c305d930862188ca489df130c2774ae395c62bf40eb8aee93f72c445de81d716d119ce34284da8c43188433948e395fa10bc57a4509885214223afc24919011ace0c488e28d63007c4fd46af8b4a31aa353c42d18411a9611d8c3a8d430fb464b439387ce0e4a34fc02118fd1a6e2a68c348d2f1d443af468d847631a2345c25718ed19c612b8c5c8ccf009c639465d87ce3102318c5c318610fe61318c46863f009c61641e1848207820e4c18703910a7e12d829e85030f941fc427b84b209ea11fc259050107fe11f81fe833306140cc4197830a065a0f1c24103c50a7612d829c83ef06240fb41f3831207ca128c23b04a1093e11d824e849b08ec126426d84ae09b2134c25704d109c612b827084fb096413e427f84b209fa141c2590505097612e831e872b0f9c1ca42d987d60b622f9c6310be518be318862e8c4318c431045e38c62178a2f7c6710bdd188e338865c8bc319c42f045d98c46176230bc6230c2d199633386648d0b1a34345460d8d1a)) (q (ReplayFast.packedGroup 6 0xbcc4604cab99a232aa737c3890ed13326075813287ab0f546644ce9810e1ff2444c3f506022222322ce6f19d108fe01b823f0c8a0152759c9d71d630e1c4dc493d8436083449e4eaf82f20fca756c3d706c53aae07e8330801301542e980089d5305ac6584ea792e225b41c487a49d4b0f341d34d4587121d92678c8cb0ece0e24467468d8d1a33c46a24a75806e39a453a4bf5861e31da58ccbf5163a2c5c15b8b189d47152433a4ea1888a0a0a73dc2b70d15040e08182089b23034473d80d48cb7196c3134673822a19cc6a2413583023642099c133028604d274fc28d016207a2743ce870096133c7194e718f6a258c10d89a0832f111401c8e71032d3a760d68e5a9d3708743d748618eba21cc10688609d3308b404c41838796060a74bc07501293a563ae889f07022252749ce7718613a4624f897c9d1f127c25089a29d1b0dfc4e14e8b824e08a2744c9d90946267a743c04b03553a163e08e8393ae0e244e84e819cc631cc04b4e6f815a39ba733c5930b16399a6b2cd0b1ac939fe190835a9cfb05e418a80d89cf7060418a4e79861e101273bc071026e0262729c00d1ca5399615b8e649ceb233c10d88b69ce7083c3b14e718bfe190c6154e6f80e607a2736c13f06c539ae0ae80d09cd31a0402a4e6787ae15da732c0370ce1398e09f80969cc3162c2ca85388ce300843384e5f808237f272ec8cd11a21274460467180aa31843384e5b815207a272cc0a91caf05e406c4e5580e60252729c01300c139460a8815b01a1393e16e8c4a9c9b13fc6104e4b80820a32724c46304d9391e0bc80d09c8b037c70d40e587ea03926f0c4291bc101460d980509bb7109c6ed4d7f82d635fa23ec30308f9335e2d98cd699bf05cc66f4e0d869638f26efc0251c1932760128c9c9acf109c6ef4d0b8712359a1cac0a31a15046608c83949c8705cc68041c983ae0722720c1691a0533fe0b58cfe8d4316ec350469f84ae1a7a318c2430c6128960158a24985b02ac6164e3f82a2056c06b40318062325a444c88905f6222a0e4c0690906072271ec43104dd0ab61cb82ac9a83149c6a04e37888e11242cf43d387a638da71dc437038538e6039806f03d938de1908121074938d60be83fe9c67113c1464e318b3a16541f8810106ea38be02281629c5b0c04182899e9c5727544de83850f8938a60bc80a702c528960e08c5e87e70fcc05581628d7b1af421146eb82d205cc0b786ea8fd31fa43f887e906f62892713c4c708451a962da86a48b8f127c2d284da8307060c2e3439d80fa0e741564e2580e6074a711c58b0b2615da710c5b70a71387e0c0831301ad38760b48cb09b4f10a429982131b4d386e27f81f4807f00fc0304ca981be13fc6548db09c3306ec015818e9c2f107420984b09c0b01cc0e846458bb21912230c50d1c0a1182511c33b1445385616b827e8be712340e942d98be60b62709c03f00c509fe01c844504fd37762078ddc9c2310e460b4e0f88621e52706c2b904e1382e20e833281e303c431e47dd85e60be43e847c78f8e0bfc3ee4c9d859e09c2287cc9d0a1d341e0518d0681db31c40764e098cae18d2703c251196732cc3154e058cee19fa688c48b054d33d62d4854519e90af615e8d109c072c0459d82b9166d331e0258cc69c0316f42a044639a5a118a6ffc537036a11926fec44b051937ee2ba8df69bf314c41c54df7891a12c26fac48d095937ce24582aa9be3125c1564d9b8882366a6f7c44108c937b624e89b881e317ac0784deb802e0262690c1691a4137a60b485b31a41185e24584b08beb185c2fa4de785b601d41cb82a89bcb005c00780949bc7004c04a4dbb805236ea533c43314cd014601a810900a11dde107821b0eed3786299850c9b3700dc6cd4ddf8882376e26a84629b831a042314d9b85ae09fa53ac44108c50a76320829c8d0729d412382490d0606f46434915922a08544b84c8398c209ba561c43309d212b255dc02104de318402a4a6789d211d2341cdcd14ea2a6455d8a83150237043418a67158606c46414d3389fe34ca649c2150436228a641c021150e373c0848a6094cf091c12481a70016299a561cd9b1475299e1238249192606a2341cd9b0d06008451d46839b82377c6ed81b10bb218f4137868315860d5c53346838bb22a043418c830a662a826efc2470492103c0c681a89bbb105c2584ddb848e09240d38dbd8016063a56fc245048e09240e78dbd03992aee6ed8abb08622b7a6edc42b1505366e0dd8d9a9bb3105c2544dd7881e375620b84ac9ba7122c6254dd18cee143264fc357193d373e01b805683ab125c03f81d49b9b10f46024dcb890a0a726e4c7d31b8b37144974dc7882e0aaa6e2c20d042a25ea602c03318091ac606f8db1193a1ac26d8c4291b61370e08580569b6313fc6d8470d8e1a26ac17b87129b83091c1248dbf88ae012c0d74dbd882e004c0d74dbb80c2004c0494db99a3e04ba6dbc11100ad36d6220827a9b670e5c61f4db18a620d3c28648e991d208543bc4dab821236aa6d7c48b095124764c88215123936b618880d89b57091412482430f321de40e387649b5309141248da09b4f04246444da5806609d2456c8bd041a22b22f4c4ff01be31d40fa86150c2217a434980f10436143263ac20f041a368a109c4ff01be084c0fa86150c2217a43498c7501e1) (q (ReplayFast.packedGroup 6 0x13ee7198f04847f1d2c26f8e670152133c6c88ceb0136388c1e682351ab238cc76284c91c9e06042c58d63016e08bc7128e5b037a06c40c68b2909f6141479183651d861f3411f87eb0f56258c250896e847f2e3457a8b37003e08fa3d5c42b0fd61eac75e8aff15e22b9c5798c4101be32a40138c748f572e6c3d58b7e8fd72e8475e8afc8f9b2ef45c38b9517521eae15b8e708e97162c2ca853d0e951e7615882c3171d1d2e11a858b1ac6137c098874b09be399c02e85930b1616542bb83cd18ee0c3c76d8e330f551d2e2c585950a7a08d43ce87cd062a137c2c58d630f9a1e74170822f05e2164c2ca85770e96020c7358f048e970eac40983d103b220ec61c862d12963c2c3a547478e8e3bd23e6c79d05e2162c6b184df0b2a0604733830f19023b6c1e68ee31c623aac7598eee8f573aac4e2479d8b1631dc6b184df0263388c11783ab10260f440984799915a1d92098c13103b11e0617f896c8efb16cc6598cbe8ef327dc46f808b0ef11d2e3a588388c07208c400882d0ffa180c4064779946225743b8c5af022634823a5c803108e203c30187fe8e7b062c00d4623842a246230fc8ad1ce61dca296c115022625221d8c73d0e95076611a8ef5045e07641d88d4511790ec6296838912f623d44c4881f07622512296c7a70ef21eac3cc83b10e8107664c38943103625dc47988bb022a152404581c70c3d04c641d862b0d0a189c302862d0c4617bc3128747096a04c461c81d905fe14b432ece6f11b114b6296838913e6255465a89068a5b1f343ce8cb50ef9076648683890ee21e843c08cb50fd504c630d823b1086258409885b30cba25440ec84d711ba22d429683e71d452546045895082633874098811512b1197651788d711ba22d42a48e1d057e1972517c4a112a327bc4a88cd312092586516895d11be334c484490d945e23944b08a31196a243277acf071de93c8e2ce859b1e07038c19646038942180a39ec21b0e793c060e38d06938b3c0478189bb06f62712759c5951db63aac7808ec31d663c0c4d08901105e128466b4bed97da274241dc747107616bc1294e759cea1d9a404c16f02d21d0a08cc24d0c5a18942f781190c3616bc4048d211c3a04544a445058b2616542824f218b66094278fc2f913291e36107821b0f193ad6588853316293ac675887c09d0716cc26d48898db20e2436a44df89be3a0c27183db09c2398426184c10b2a22247258eb51d7f3b3c7824eb59d06138473084e309be0f6c261808f11121304725805f0b2a2fe2444c17909c6130c26085951da2035406c8889012201145fc44df9d06138473084e30986130478f8e4b1e423ad476784de9d6b3c8474184c31e3e129c6ce84e11cc2138c2438c4b1d8a1d4c2ba8eb51d7e2c8275aceb5174a2e445d682b51aca267275acd0b1d693c866c78e829e3f3a0c2708e6109c6130c76880d50316026400988891c66060426fc4df164124ee49d820d0fdd3a0e243895f831a12b2485ce830fdd23862d984d683b3242c470895f038e076267ec5b309ae21163178cbc9087203c42187ff19a6200a069c15302ba034a41dc7471a3632f451848139aca342c3df4809905220344008cd30ff91d1e783816f02d21d1a097c547022604bc2b1474b901208343a541198c4617bc67e883f102620ec08c884499fb256c098462199fe188467e49138f4608344894f1d8b16304420083cd091f123c16e82a699170f442bb417582ea021c1dd8c8a807300e40cc4cc187863302378c16f02ca1bc278dc3cd0aed3c66386870a9d4300e47504f178052018278ac3d919f53bb62708eec9e270d7c788c36306420f72685cd651a160e1c4db4ee18b2a0dbc6498ee09d6b3ad43df473d8e82083c39e47878f32083c3c34f0f841a24a2786c18101560c3c06b4f0b8bde387249ec49d18691ebe05582e88f271e4c10787ae923b24f448e4f0992de275c10d87c09e0f05dc0b581710e813c161ba8b209e070e1c1c089b29e031ee43dd83790f853bfe6a08b209dfb320418a4289889e0a22735c1531cd5134620784d096572cac0e14efb809638ca77cc7bf0436274a77bc21b135d2fe66ba8b2197f22c826bacc931ae93b460a98ed09deb1eb40b2881a9de70e244b64ef18b5e16cc4eb4eef92d225c41bc89669ddb10cc76444d1882213424adc1150226256a338c42f0ce13b962ce85930b36162c7724eeb891e0aaa774c0ab062922262ce859b0dfb01c403781628df7222437e82f30df50116022828c9dcf01ec0b14ee5991a06ba771c44708a2070a695c1511a55342e68589d286c3305c1b04d9387ae364a767c1531d9d3b861918752892312440e74edf898a3b1a76ec38511893b6e20c841d09a13b660a983729daf0f4461e4ed598b2063c01580d49da7081c10280ff03553b460ae80d89d9f057406b4ecd82b2019a765c0550c2b175c30a44ab890e12aa764c44708e93b1e24384ac9c4f132c7134ec58022006404c48af841a22ba761c8cf0ece0e1c4624ec18336081275fc5930b2a0c8c2824ebd804208fa080c32306e60dbc080828c99270994130836e915b324c4564ebb86fe231a75cc02900c53ade0458e1c9d570dd4755836e921f01dc0e845f18712243a1d8c1c701160ec2097c5f1025d3ad63da82f30f6d38c67258289051a002c0228e311cee0342668c8cb1186) (ReplayFast.packedGroup 6 0x2c4628c8517084528c61eb83fc8a73146c29c4a2f82ba0bb24f9c30d0986170c27b49898b6e15da4aac9550622130c2dc8a2509ed255618880ab1cad016e1b58049051d016628d83748003016c000805892a302a470f40ef896e03ba3f4ccc703de133c14447cd8b7e10023c8c17304a51e2620c8044898313045c98bbb06ae2cfa0a1c54702851bc62078dd885fb0bf46cb46ad89260a9a30ec5930b0e13c22cdc5930b0e13d2111c46d08ce31320a1c1c70b6612e40a181e1028a05246a741438c16182430e86250446050c65e424f88d211bc62640f58b7e3042077c5b30d5a093a001c0f5000603ba293c21704161e4227dcb9516220ae45d44051803e014225ac1771969113e2dd84fa87ab05b4378437d8a9e3a9216cc521040d065e2908ec08253008470641198a9e0f52081c5270205029e1f582d8802b029c5128014805b0df43c487e8802b262405381970b2a358400a802d00c601046ba84bf12aa34a200ac4bf131208cc0cb858b096a00546c781811cce08d463b8f1d05e2113c3e687ab08ba079c4dd4015832e029c00a8d61097e26242ce85930b36162c2ca89f30232031c4098b21046a324c2bb822f07a204a40b1802b096504664f980a7023212fc2ce85951d9e38fc1f98b2112a20dd24f9c197014e12fc2ca815316420dd44d6c0411ae50f6e01480cb07b52626053819712b122d627088b487b70f6c04c480197122df41688b068eaf20043ab4987930e262416182cb162d262658d82d11789261e5e88bcb058a2c72201c181080525ee29a8537177d258606584f2802b003c00a806292b300ac48647898f120df64db89bb06fa26ca4aace671641079e0f3834b069a2d124a8c0411c65252621984ac887310e46ce494382b20e9248dc3c70cc3198431b49198862009c1ab8ca30a21243621d818e85930b241678b90898313045a28351166d13061aa83531731046605381970052018c064859d0b363a4a053c1970b2a046405388e11c42363c1198e6b0982082434b8907970e2bcc5aa81b70e9513062ca8e21098a13047438eff08a1238627280d491bf08643f848ad83020c3c631486781520342228c45103511df64338f208d1f246c10887ac888f16c434784da85c30d646d2413190d6221410d8754814f04640cb8233026239841708181088e165473580d1040e029c05486970efa1e565798b87036e2d52223c235032e08cc08c84b501aa0bc422742e18f2a065c0988e610466388c08c83ab0b2a035473582f1040e1a5c63d82e08263111c098488d916e1a944654855909e1d3c10d88548f2b1e542c58575190216540cb88b51c4221b61b1881290cf18bc470483b907632f2421cf1f133d20ee3178e82907301b46e5479588723b1a3abc757111a086c436434381c20d0c3ca478f804239323bec45103551dc65e083571685180e161867089a3001c3ca41e797320d3c59b41d9801e37aa08cc19718b2076408c81e709ca11b4768859509a2364c78244d183ce04642368d8f102507660ec81e6899b26e44d282f9136d13263df87670f4a1e6c3bd8cb50f79079e0f3811885c31efc35287a483cf111c0cb8131886e11da08cc5951c42162c2c988670aee065c0418233026213cc17883130986131411a822f098220ec1e883ab0ee21654769885b023231ec3d241199872046441541d98986241a098c23510ce04c417081971ab2076426484cd099e0c541178e251cb606b473385951c4235044e241d990ce04c417882330106065c25a84d1045e113c2c9858b096a15dc1d5883b07a222b40ec86031872079c3be845d13a513460988197061e134462c444f8f1e237a098c197026205e44218c58826304c42278ed1032e356462c81970b2a103c20884d1045e38941038e9c889f3b44695859d07e605e43d78075191d04c62ce844f107205e40988d591c6504c6119859d089e20e40bc8867099e0604730813085c30b84483ce33046a356246fc86b110633543fb48b5888e10cc23b48ad8b2a3882433c197195d210e7688d2b0b3a03641f980a909a120ee2ca8e21102520e67688d2b01b20fcc022480d93820dec3df4801934208644b1411982d2046410c820b12511dc6442886b0fee1dc443347ff97da26723c7c879110612844284779898e30fc3d742f385e626b23a5c88511020e243aa44fb87ae100a26fc20f0f1d12fe2c585950a7908fe01b803516b1065e0cb8d8f047e130c260859509f6392c3a584bf09ca3afa25fc74b09be065c26184c109f6392c02f8d8f098a08fc25f84f3018e165411784911642204c1ba8d6d02b20a9c0408d748e97137c0cb84c3098213ec7258d8f047e032c279846f16423b8440944fb832e363c262823f098613ec06a8e6b09ca16540e182071df63b940c5801317f113ee27d819709ca363c262823f046a35640e18ee50a0b307c59044fb832e130c6c7823f1da2165411a8d5909f508fe2398e6083cf1de442341978b16165429e823f0e96133c2668e4b09be065c73385951642324c1b78323031a2ca20cbc4df047e1d2c2678505062a032c0678f1d138a017c26784cd1c9602a40ef81b10b2a0d941ba8d7502b202040f38ec3032e1eac25087eb932e1ed41c389a08f573ac44eb41979742065c5ae45058b1631dc409423f8b16165429e823f0e9602a426785951cfa364418a8d591da2)))) (q (q (ReplayFast.packedGroup 6 0x57c0be8aa307d20bc42c583fd18ee0f341e589e713ca130c39582a38a56141c34a830314510a1e1a48cb504bb0e5c22f425186960d2419d8ab9072e2ada0afc3eb07ca26ac0be842515460f8c1f282f102be09943868321064e26dc713822306d20a142a884230542301c0b080ab0b3e1c4c12889d106062672128c3e307ca1a6c2de89d50a0e274a111ce2705ce0bb4150815d163a108a0afc3e907ca27040be82f10446057c2ca859305c636241b9415f85e2088c142826102fa10942a8817d05e209440ae8c07054603f4111828704c20b1c2128aa302be2b541a0825d0ba218e419682c715462af4218826f003a006a0afc2f1044609441b683e302be167c0be815d180e0a141308c19084a2a8c1f287bf124a2674196835908ea274463285c10f0227546d7820d06450d662de85b913a62754283835f136d0cb61f2899d0f7e09cc60b8d9d07a6034c4158713010e291c0858a3684a30bc4111828504c205f421283730b22147c1288c0705cb0a84211425182b60b941d4417d87ce0f940be89c884470dc41b7815d0b2a0bb20bec7111052088c163842515460bc4128833507be0a941ac8285068211d468c85c302fa0cb2152c0f50a363b62128c82905e21014111858107d60f9c0a3857d0a460dcc0a983ff01ea30441d585c3054a25fc3ec8a17143228544f0821b093a33cc12842a58a460bc4111837302a630442e1858b01ea0574649836f10520b1c2128aa307ce0a146038bf708ea2b5412e85d10c7236bc56e8725054a12cc00e883d182e3674456483d858e319c55e4725987e3c32291c2f1080a16242ca851b07fa31dc6658c11075605542918c070e49148e11182f10b1230440a9837104c231dc291851f0b2a10941f38423091613d45fb472587d60f9c0a581470afa25fc41e872513c21f6450b821b1353365468f825090530bc4111867f0b7630440a9871106e6146c6a2471187ce0fa44df467f8b7628c21efc3eb07ce0f7c0a9815506ea01642ca82ed140a285c1c387d887bf03d460885890b1616ec1ba8a2f1ae90c8e24e8aae8447088c6718ce904ca0b1c21283eb07ce0fa417883df0b1616fc2e185bb17ee26fc4d489cb139e266c19182eb05da127414284750846122c56e43df99c60bc420283fd18ee332c1d583e7029615f44b5899b10521c440438d208447338c55183e705e219fc6658223065b0f7c1fe422387ce0bc45518ce319d20cb45fb867f1822055c13283eb07c60fa44df89a91a8a146c6a784c30446167a6a2c3e7136a27341c387bc97ef272c6a2899a865b0f8c63b81810b16163c2df85bb07fe038c6ba83df065a0cc417582ed083a0dac5fb81628cff16fc2dd867e99d30bc40aa8c110b8633a26bac3eb07ce0d645024ce987d60f9c67489a9133602ac6a2c3030e2133a61f389ca99c70f9c1f289c898770d2c55e4341866a0d02565c12719c527961f583e913c9288656482af15791cae39583031441279e4f589ed0a0e279a1acc3eb07ce0d62553c2b1157d26c6157835714d515564d78507136115462a8855508452a9605582ec93cb280c50785071421278e2188c3a8e1b0fa41f289c08d2b1ccc28387308cff26d44e785071399195e224851f084514364f2850713c50d6650b850714310d0656a827306822af2163c2c715460d6422fc34f067629ba1accaa30a622a9c26a84291a8a196432b867f0d2a117c205850c858f2a9c26a82c70936116c178870c858f2a9c5518ce9058e2b2c32b8a650d2a36c455242c7954e0b2c16384251aea296c1ac82729aeb109460b4ce9885233a2669c349157130162df83fc954f2a9c2128c04996b0d3c5384aa7950a2a9c551842914e6009c65a4aa79546109466982c5055e293c6b9834b08522a9c27f85311a8a143432b86949ae7122c25684b1005e325c03a8c4b12aa0252669caa30852334a6b6c3eb07ce01b4242829e98830a646208c8e8c9319443244d4f8b7a14e2212c43d084935161f483e51bf11c361f583e50e19328e1e78e3495970fa41f2853107160d3c5324425950a2a8c2128ca3159610ec6a282c119a535162128adb19d30b0c6694cb587d20f941a58531196a09ba565cca31546109456582c519a52b2e551842515960d0461d825d004e174431c8269058610ec5394acb88762a8c65183ab082233a416182af159533a62128cd387d20f941a5853104d232d6704838a99670e5c4cd429b87d60f9c14d4ca98c7219641c64c8f87ce0f946474c3b868209bc61d825c95972b6c52f8acb1b662b5a12ec3e707d213f412e4ca3886e2a6a345c075003512061f383e9068213f4240868a991f15741e344819876097214cc3eb07ce120414c438d82160e3263ac3eb07d236d214dc06b0535310631f865e9827170c1fe470d933e26544ce84918b8613ba13ec03704f90a062d88280807f00ac01f42fb9e321c344ce82fb1329075624881d5180d2546123851d0b3d150e2e18c5d062625442a18c01013638e41ed8df697db01fc6f84bd1862202a46098b3f80962cfa5e2cd8d07fd2eee236846708452d465a881ae973702246744b3f88ae0a3258ec52306e9194e2628c130ca607aa58dc417082211e2056c013015a06b4609450398122c6c15545018a0614042cf4b1b815a07b2329c0ad03a518de3da870b009e21e2185c30b0ca618da58bc5bd0a85) (ReplayFast.packedGroup 6 0x1b1e36786c710521b9a363c3870d7113762d984dc8d6b127436d447d84be0984131826511590d9e23e89250d960f2c19a8d8f05ce1b4c36186cd0d6a0a54043836688fb235c36c85bf124a0cd41eb83cb05ca1b2c36986db0dae1b0c24e88e5052a1b343e38bf50d8e11f435a436784c2098c1328b2506ce2c9a360c6e30dc10e0e1c186c092eb20a4361c6c30d9d0de61bc86ce924b249435c48e584c2098c13288e4924b0dec36748e597ca0d9c5f148d787021ae235dc6e30d7522b65ec836717ad0ede18183b6907f36e43c8483d8da220d61bf86b88d870f6436148298d721e641c386d88fc3147410247dd802a32e23edc1bd03591f662f08e428f9f16442c3853c8073111401c42e784c2098c261830d05cd150e26285428f97097c132835a8f030f3c3c047c7899e098413180b505dd1e6628d8c928f03048469e46e387120dfc3c086e30a361b7a3c0c37f19261b7a399c0b518151cc65ff8d3a8adf087410c87b283df34ec71981ee873f167c1cf83308ad315bc2b4859e86631404198472f8b8631ca395c31109e51ca62b58ddc8e4f02ac18880d68e4b0ef40b58c348e47060407a4487890e12242cf47119652108c24681ec8e1b121c2468cb88def022c0ea465d8cba235a36ec18101ad1ade69d8c088d5709a422184628d2b0b14012826c8be712342f9468b8862327a32ac2f7111d029605580a5055507de27f81f68c3f10ac2218e488c1716242ca84f68be717cc0e7807703dd17e62df85388bef02a40f74061805601822e8c0ab09860c4460345c98a360dca2c0c4a105fe0eec2234555891a3892291c5b9194d066627f8198809f2144380804f0ecd14365e08b1503ae2db2283c557045113f62218dfe898f00d40d98db688e30b446e68b7288bf2e6c38044518546216a03cc07905be0aa2212c419082611d21cdc39b0d5910160cd81ee876f059c0438d0483ab0edc33940af839a02bc0ea43ff86a232720cac611030a13fc06f85f70b92065470d43fd87e23432175c08b1a410ab61b182ad06bd038627e80e11b45051603a813505d5030648e87f2817b02f40a280c087c70f8c3f787cf05ea1f6a1f1c7dd0f8d0f7e2d48115076e348217ec0a105f90f4e15b8654875332fc0898d50874f18143054175860205d21ccc08b094607721b7c451190e13da1acc1cd00ee3b9a1a4c46b08e2108a143c2870f310d06217842b08622f9a19dc2191d350cb63f9821713210c8e6b888e5094628d2172c41f082a12a2171c4171a610a960f389968547147410342a185b6397a143c24b0c3d07d61348ca11bc1066622181fb036a119433d85f90c22066400381f4850b13a42574277882209da140c2ff050109763a984f684a300a434542238aa2108c15083a682fb24ec4c5415f89960a14176414b85e22a8c212817d02be09441518c1102a6055412e814b050e301c17485950996131c1308373064e108a0a5c25d02be0bc41518c1102ae05540a9817d07fa0f2c63b8251084a0f8c152814b0dba088a152c6b70447088c15285951c4e0c9c1b942a58aa2167c603851f05c9052e12e815f05e20a8c0be83fd07960f341d58ccb060620944de8581029615f46ca85ef0d56158c24d8c15137109760af817d05e20a8c1fe83cb07d626940af82f1054630440a9817d07fa0f341d58ccb18ee09442028aa307d609746a0805905c614341528a1f070e1f82152c3eb0296051c2be8507130220fc3ef8935041a26a212ec323154610940be815f05e20a8c1fe83cd04a20fac130832d0aaa057c17882a31822055c0be83fd0796094421283e30a360a946a7839904e6306c12e432d9822055c1fe83cd07d60f8c286851b054a0e6419387530b3d0c8e0af82f1054630440ab817d07fa0f2c1e68c7704a2109455183eb07c60c8c28d82a50732167c2558273132a0976551817d02be0bc415183fd04ba0cb2191c2e30a1a0c0c50e850714350b8e39485070e4d0a8e178817d02be09442c482e3054616ec2df8aa307d615544d242e38796351c0a983fe854709440af817d084a0a8c13982c787960c841ae42a384a2057c0be82a3079639fa151c2f1084a05f412885891926088c0af85c30b7e11d4151422388320a1411142a3884a057c2e1817d0b760b8c6d782f115460b1c128858b0b7e0a8c56e89bd1bda265a171c2f115461094163817d04a2162c0af85bf0b860a8c5e282e707960a1413984751442265a151c335050e0b9c142827308ea30ea128c15f02fa109455183eb07d20bc415182510b1616fc2e185bb141e28ac51389eb06061274398818105d60ffc1cb8daf0796288c56b425187d60fa44d3815f02fa0bc41fe83cb07d226cc0af82f1182205540be83fd07960f346658405084a2a8c171827304a2301c26384c309520c8c196c9b1154e2aca191c14b028e0fa44ba88350f96390468f8cc085c7057c178817d07fa0f341f489c68547057c0be8aa307d60fa417882e30646141c15183fd18220f340aa8a11050e301a151caa30646141c171815f02fa0fac1f485c30b7628444f682a3050e0baa191c2f102be05f41f583e90646280c1e583fd07fe170c0c08a0d0e460c0c4ef432382be05f421283e905e20c8c1e5867f07fa38d41ff8d370b8606046d7899907d20cb418189c2865b0fa4399872f0dee12741e28ada86470fa44d942e38a56)) (q (ReplayFast.packedGroup 6 0x2c0c57247e5923e085448b436181c60d822f9c9830fca083449c4525887637d2290c5250a42108a082c16307fa04120f5c5f303d5283e2468422941b005c0824a038492074c259822502c516362c6896c93db15ac2b8859e93d735e470249e788761c34258436d802a12aa024c04906d927960ab816101b1273e1f684b091db17f436080808b3b23b410687828b1f163c2ce84f08a1f143c079492793ae1f0410a89268a771b3429d49c98116022437949c7810a205a0ccc533033127061f68569096126fe21d8d8a936701d41558099082e31544d8c1910d06058c2ff883c835b0e044b8413d835a1b3c2ff8162827304f409c81628c871b3432145098a620d2c284812888c710ac2318694920323c43bd821b12011b9e2de86e6935710cc6ea847493531f2c0d749a78dfa02524c8c6130aed26062b5880c923b055c0b080d6874315441d047938b12165427a40c1923a1e4c06049359302083449a497f8cb20e2a4bac015046d254643e888106fe1d5219bc245066e167a497c1250246006a1b6c36d1a4924962198dae923f083410d892e905320a46ac42b396122e441598b8e920f063425848e598921e763ce8bab055e2e5a46bc3111829011e2dd8ce68087011c0218162833310a40cc469d88621a7218fc357063e31c471e407b80f6058a456ce5d09273a3c744448785560aa424983a487db0fb4243439f87da0e7a198c3ed066115a61f6856886b30fb41ac488987da3c0a37ec3ed0df914061f68500907b0fb45a8483587da2542414c3ed1c5120361f68e3681c70fb407147db87da30c234dc3ed0d351f2e1f68c8c8c870fb432147c787da306a3ccc3ed186d167e1f6859e82c70fb40b146e587da1b94146479180fe330a3c0c10b0d15165e4068377070a1eea2c6c96906fe1e921f8c9b713660dfc3dc43ed8b2e163429e83ec83f713fc0fd8e45181e37821f6c3ed07e22c8236acc610da903c660e86330c22037c27f8e45086230740788639042a37423bcc44d0fb51d7e226847681e3307401380f08da7002c6f146bd875a0a020cbc3cd080503ee0cd81970316063407d86bd0da503be17a80ee8ea70ee435245cf9aba1a5a070c10901c1142631c86350cee173c284460f88e614fa2bdc1c7013e183c31681e10af61e4239ec1e10afe33b2388c2d3172d1ba628d853c86e30c841b846e79cc213da372c0491c5d1b8e0438c428dc30ee414046df8d9e050203fc07f092e074236dc4b7094220ea36cc01507051a362d484a30d191b5e1908d4707a23b32026c44d0896013400d458182d6160236ac01f1b85004600887108da7004469f434980220d22128c01104a1088e00882228aa300442a846578022195a12ec01104b91b460088d148d9f0044689424f8022093a366c01116211b2e0088ce48d93004439e46c58022345a361c0111c4d1b060088d808d7f00446bb46bd80222ca235dc01119351ae600887528d6b00443af4673802231b2321c01118c918ee0088c528c27004462645ff8022300a259c011096517f60088bfc8037004400d44238022108a2c9c59309ed043e10c810e89bb12e426e4145861e051228fc54f1915040628f8100880b131420243ff88620ffa2fdc14b14d9175e0a58a908af3052c55a456782962b422b2c14b159d14560a58aa88977052c55644a9829629f223ec14b14b111160a58ad28843052c562441f82962b3220dc011193110560e18906881b1de455243b184960ec2080c4190201100628b8d82870702ac603433d8606022425085e283c7346c62881e28673170c6194297877a30e213fc3ab0e5d095e17f81f3877630e20c2c1810d41045e08b8339067a2d1a08bcb49069a2f1a087c45d06cd041e2b385790ac9029e0e384b918d6135a01cc4ff088a10c40108257006a06140fd80390bfe17f42fd86430bae18ec309840d04fe373c02a826d1c3607cc25d829705ee02840878107022e029a1bcc0270862084a1b3c17705f20bae25b82ea868f02ac6d640ed804e03b413743378022154c2ab8bba863b2c2c5c782d117550bae2d98e0685cf10cc25442e58a3a082214acbb907a62e9a132c01509e9045608a83b505d5098600a84f084bf130c278417b8b8a05ea00cc5c3062613d2008c25f04ca0044130801906b61aea00cc26100321e641c1426184c2099400c837102a60044649858908021e6412f86bf0dd20e1c1ad86c084c70d1c5a6833d17b500660088421082a107c20d883d00321af437282630a2a1f2c37383870dbd098e008825f04ca0d6c00c86c5083e106c20a84210d7a004412f82650dbe03ac049c347169a0cdc5a5401980221f2c49240118d721b4441a86d506ce0a546c782e70d721b4400c8011012604ac3c086d30d961b0c13186cc852b1b2c35c86d1063a0de41eb82e5066a00641b380110d6a024c23e808307561b5c36d86c3093a239433982950d9239e436646b584be09941ec88750d9d11f618e86b90da21b4c1e5837986f21b6218ec6cb0d721b441b38019002216fc18e83d707960f640498bf50d9a1b4c172847d0dad19ce0b485b30ce511f614a86b511c90c7635c89250da1098e1318265063a0a5423e834d169d1ae6370812b12ea1e6444486b88dc33b141b34383870a0e0a1b3c36704be099448f88750d751b1e18a831b01560bba1b3c91f0daa0d9c36387990da1) (q (ReplayFast.packedGroup 6 0x1cc4f5840f0822074c04c8ca7192a047c5f5813c84133574127816103a2361c18983111cd60f84104424f82c20c44604801118de1a5c122cb1904732bcc59a810b0f6907460b08011086e2c6c62f8c5b0fce11e40068e6b192a11240e8819f040e173a114c69710d621e444387531101058618983110022033c512802b1b0e0584015818f1846056478241618b1e1f6c0314141834600e2082c43d182d010e1fc87c30f16083c3d24039894a129c3098a22803315ac24484b08023183c00840179b0e3802008c017002231740b0802f007239dc00c89e51da213cc414843b0282241c6ee841d1656162412e4019802e00bc0088c5d02c200e473b8313018a0334021843b09d6138c0e180191bba28a404789b0808700e430e81051b0e163c008801702c203341898311005e39dc0e18b3f008608a40478bf88453048c2c9410584c200e600b802f02c200442378d5d007234ac4f28ed1020a08a427384e11c2228a4122859f0dfa15d42528657030215ca114c59b01ca08a42c94105827e33ec21a84c11cda286a01cc017086a004427284ed02c200bc23784e90622031406681bd0f8e00e40828313138104166ae8d590b26091409140399cee11a423781b1049e08d46ac81d9192e0a3424c8423020a08e43418a3b15022a0c5438aa1007229fa132c99b11ee26744b184b5128d00660c886830032204a0b0c017002201740658a2509e6161c70881230282164c09f8cfb10d903962dc8264802f005c06a831101ca13a40e18b3f062637342698ddd08760584728801118ba28a40bc8eff107900662ba856b0f961aec6e6850106b5005e6c78a2501ca00640a08e3f123a10ec02f8011120e3774514841d091605e412e85d111da1b942c4801717f105062dc801509ed0066072843b00be0174008831109d6138c06780c70a5237741b08e4b0b261b1436880190b322fe200cc907091600640a045298872134e2ba886c87f30fe448a44c983221a0c0d787291351118615982c5055e2c2a1fcc20d043624a21eecb651612075c5cb43719b8200021b4c42b044b109c5cb40e5844a361c00880e51cd635740cf89fb040e143429989711e1e1f0a112c0e501aa0c4c188801118ba11bc23484e5037a13b46ae819f02c239447358203031614346e6822507f2167c1148b2110260dc41b4835e86e32c8440982270a6a0dc43c187a30f621fc425a87ec844b14d41ee40e58022134c0d8805d144a06ec6ae872b1b0e27ec0cf850d044a14cc2148dcd040a062c07284ff03ce1182112c43f088611041468b58833f2d8c5c481d7160d006602f805d0d8a020431d4011844a00646a68543099212340cf8011120d067e11280191a9a32542a184c9033e13145338e590ce513266a680a900e6123402f80c914062c82112c019044a03541888313087637346048dfb057a11c63da899d07122682112c22500ba006467c822f06c1101677b87b683972dfc7328b808033357400c80a9192a101423883ef0022072a238c019044b06ec64a40199aba0062072cb0508e22dea00cc01909e603940398e051b42258406680c5082e08940e1802f1361039600c8d8709e60c4c03f85d109a6039473581c307c32cfc78240e59b9a01fc0d881bb01c9062e6e4818b0f1a1e9a072c0e5160e2d545be8b3516322e1c011861e81cb25ec1ee8dc90fa627e408180e487bb380c08687c283171f946e24019837a289403f81b1031616e400a822f046a00646d087471b9a079c409851f07ba2d5463d8b7d163209ac57943dd8992089e086811115cd062e0de8a2500fe089c0c580d51cd639440b088e1062613b41018dcd07c2079c1ee82bd06c6265a1f0c17913010f76234846f07c20f745188ce10a51062e0c58798922f122c60346539422245a2c8c229046d02b60e98653089a02b2122c46f08d216441278245046d260611683588aaf10cc58d8479130212c22a9c2290aa6155a536c35f10ea1ee252cc07505dd14a621185290d3609142c94a318a020d7a517c51b1b091f1e10182050bfe1644290807509311e660398e991b4109262258b1c848b09142cf8799049119ce2748d2b13ca3b4441484e708de28bc2aa8593197219cc25289a90a421f1a517c22f1bee28a2515c5530451270673688128ab316442ac43619bba10ec6fb836102451b462588df7091602020a0c1790d8a058c6ee805f087605042588df71382107424580810bfe14a20a0c6c50281125604786d0844f1254113455989321482092c5591d15048e114812502461b2237ec6fd013128360098a0c844f089c0e742618b7209820b0c15702c20342514c5931bba0d8411445939aba08da2c3c5870b2515ce1b1802c8adb15b42b9490f95be05544874a27819a03140b1490f921e105c41e4a238a42167a510c51d1c41287e2db883490cb08344324a1d86a6024a1b0c4890493154c21140118b72329c21d848d098a09242b5859f0d9a15d411781c317f6067c008850107fa0d744e241cb838607940ce8ca70b86162427984c517a2072c11b83611025072e0c581cb17f10d861248e4702f2024471c813f1c4a006c208836094371ee44dd8389136d28663d28967070e25c250bc36306be0f741908b208aaf155c2114a15822204345754a11960604345704983805e395249cc50101c60cba2b9c5730b3d247e00f8da6922f) (ReplayFast.packedGroup 6 0x1f6c09b8d5884cb0994460452989aa2ee217cc30b10c20be429444d3827604dc0b1433f8b2a1562131c00b095d024e131809306aa0cfa1f9cb85059e134a156c35f06c60ab41cb8e0a86770cec584871117250cee19d82cd059e2c4a19dcbb905a22c3a18ec33b06390ca619485c8835306a44ce4373918e1d9c1c088ce80c7373403142e5877620c2136c87d110a0e043aa40a5890a2712031c06504da029406783f3188a0dcc01580631c2600f417288008a7315fc67b437386e60fcc276853e87e73584032826d0056018c02083f3100204c412a8d630b122fe21f9c37308f6019405282f11ac209b4257823307e637cc18784e50262274c4b88b7d160e0b3c35243f382620d12104c2db1b8e392a052cd6100ca09b416582b31be602944d68aa5116a3982052c26d06220194767891d1ac20acc1658df31c7e0fcc0bf837308760acc24580a50dba24746d7869704ee082429082ff0a722c341648bac8417085c105879686770cec6878b1286770adc19d45438e62354a29cc0150ad10cee15f8b0883a7074c114432d94c229fc078c35701e10ac66238c850e65084628e86be802f084400b427785621d7413b887285630cec196426d9b9a09b41588d5f00c90ac6136825500ca358c2c4802b05610de65a98b57165e0de45af4499882e104423b42e585ca216a136ca2512b214fc3ab8b89160e2df4012842f04da00ac31980631c26172c0208b5516fe30ac4d083810f69084624c88a304221d92175c16f05d50e86421899c864b0c941d045298eb22174106886e8a0331fc5c544ed886611dc20b894889cb25ec5c3853117150cce20c833289a721e44d0845d133d09de10d889e826309dc098426197062df45aa8b7f16c609845c044898a421b2a242c36306be0f2c199434597022c1c15c8b7c81c30d14070446d85ea1b6a233c3b30d1907960f2890e86db002c1b6437986ae0de20cbc5bb032d11860b3883e83eb10c40fa4459801639f21fec00b1b210eb637d888a86e7002c03242b388c20acc5d282b91619086610c885486c325f41de8818841308241b9433f867e28745ee42cb85962c4c6488b0c85970b2c5c882d117610b2e16582c5172d08761b08b828413082410b821d13190dce438889d04361d6a1b7c9db0f8a086c4b9436197120b0c5be435b8a020dca1a3c20d126d0cc615b8bcc86272a741688a4c8563018c02082b086232e0c122cb7d058a2c1a114c3110f65074e432876083a3038c19841cd87720eec41041a984521ed20d3c4a70b721aec30983fc8017002c1b041939bfa397c66d401183a2040a005c00b08e60042005c00b0dce0c4c2de8192828316e40c8868302810046008800b10a1064e29c831e81cb06a40e981a6802300441b040ad811e024400d401181ca0054008851d048e039434d80ad08ce11b432140e5815a00442de800b0326235c0e68313048a2cfc0724245839a0044189800b02060c7a0e6c0ad08da06c476a419388da14742de8247139d02b6056801081cb350418f40ad8a3a3802008c3610b7a00440058d63116d00461b081cd0496002c6c780ad05e2004418f851b0dae0eb2056cd8f039a06c400580ad192a064c18f8d4f08da119c00a80e5094a09146688346848b16e4122842302ae152c1fe4193839a25546c7800b032507366c78489039a0c4c005845905e20d1e1258484839b363c0d88347015b16f41b78c5d098a2c5c3868cad180207340564347992a092c005831f1a9e11b42de800b06b6174430b8c14848b1c9c6168245068d126610b820b0ec511666c784590913002c6784459845a16f400588cb049605dc468845911620bc41fb8cd10a8e33dc24d8c14890b0f8446587fd11820eec44643ad87c2232c46088c9075a223222cc3e1119623443a988c0883b1dd41dc876887c322dc10b876686c3002c6c78cf086b722dc0c9c8a1114a232c0c988c2863f1d9c75d88ca855f148422c4219843222f410b87728433086410e876483571b3c1574017909e1d3c106884c80231d9c76e88ca8017004400b843b1daa13ac274831318de002c252853b09a5002e00b843b00222564637890d001632bc00c8e6b1aba394400e89e71bba37dc0d58591040604ac42d8b3516fa2e2c18f8b7084ef09dc3d282190f8502060ac80810bfd0cde1d683bb0ff10c4643b821112410c2e3ad8871041a217a0f1c897076a1fea0c9c19303c507363668336802f005c0e684f28613038c1af42d78d2a0b1418542b19ac22fe2157c92f046d07360088c5b03990a76158829c81c3007c070429d85ae0c24324883884ef087410b897083c7028c25e81e284c30abc242806d05ae0a7470a424f8c7a3072122c0411d7108a61bf89988413237c3d641cd802e033651280d4802f033400b80cd039a14740088c5b144a39ac10341cd839a03342de801118b608220e6c1cd002e0332104ce6109e1073600881cd1aba216c0cf41cd862200441f78c95144a31bc60481cd0456216c12241d3881e36f20e6c1cf039a1044006818e83a32cfc6a04161839e09dc0e6413d933a268c41183bd133a30e44b140cd802207446c380cd18ba04f462c840f1aba3b4c0668c5d002204f462c840f03520744130816106260bc434b8795045104f606681d11b0e00440b08d5d1cd6081c34b819e819b07442c780110412316401780cd018a))))) (q (q (q (ReplayFast.packedGroup 6 0xea62a483a8855f3ba40684039894e1294157803888bf10ac134441d883a1dba164c2c905dd11363758740881f137c3d442d987ca0fa41f58a0a8443057416c412f878a04ba05dc173044202ea123c5270d1d00e612380388653103c49a40fd81fa0ca20f2c15b03c900e62dc8038883719dc1fb440f8436188a201c59d11e90ec642388030d5e203a1d1c0870e050e862ac81f0873b1adc03f41038336040a1bcc521040d0d860b38303010e178a174cc0705d2132c14743379056209c1bf874286631ad40f4815b14550cbe2dd8402856716ec64040b59b7e311c15940b18fd202c405a828a862f1ad466c831685670acc59f840f1d3d0c5e20d81e885130a245f7830305fe1c4a188cb1d16410bce69d85f706310b7e6238bed0e650b2605981ae85831ffc1d082ff05e507360e683608567311c59f86b50f1207a2156c2ad194a2eb2156c2c916120b0458641ed883607b2154c4b90b090a265f8899e83c70cdc0f1425f9dfa0c62121c39d05bd08fe2248568842b04841d1407b80f613ca091c8c512ce265c38789bd065e269203dc25f062d01de03b807a803b007459140e18a6610a40704101842a2442027cb7d160e0b3c5c2400f801e0cc200ec9c908bd003e00e804f001e11cc23481010246095421984e109d2170c0218e71048e00e430b82b28247013c274801d0b86002c0808ccb062208fa080c4e90b86002c6658096809f0ec4027844d0202010c08189c48203048c400800b005e025408080750415048e02787ea8203002c731404f8202007422685c302ae013c1218c33061a0cec18e83cb07ae302415486ad0026048a121c04f003a11342e1800b1ce230cc11fcb23160d013e00e85c30016013a080c485089a055c23782ad003a170c3c984f5182a1ae4165810104860a245be8af317120de411f8670855b007478a82ac890b06c40ab444d84aa007216fc2df02c5108e4e38706882b1dd445788be87f325f4498820d0fa90fce45c820d114d0f863b788bb041a22aa1d8c47302ad01be0378a58875b2c240eb8b6486b72d0c59881d716010cc60e1815685d73be44b642d78e2e086c377426b8762201c3a08215103d09263a1882b071220ba040c205040614840ae848b0101048e0918236848708140c5420b84160b5c166833084172f2c5e982b5179d054e10583ac803b054c12181c30039090e239801c82a70d6c590810304d600740e1846909ce10cc27084e91642002c67882eb0486356c0bd81a702a605541f78249122e0f82175c2eb1d4d09ae20a801d03620d6c2748813066a002c5be8af316aa2e0c1f786ef0f7e0c0413543f193b60e244ea435b82ae070c23983f11d4e2c840818813066a06c4175835a87e3055c0e1847302f62c8440982331e250f863a1850b010a1bba1adcb7d15e62e245aa8b35085e162413780350da90bae1fc878b041e1f0a16bcbc905762f0a124c2490846195c1ad42298b2e0fc2105c6fb0caa1bfa0abc00f09d9013e6198096801f007412a800f02ae0074114820b009e0c3c178825508b6003c3b388b7119a0bac461420b84160072027c01d08f609540078723009e0b5c5794229803a002c105c255001e013c579815787c22142007c1570a7e31bc00e81571b06145c28d8c5f07de079c00784850f71074e114820b03a50b5e42d851d1b0508e611c808b01121bd211cc833010a1c620abcc6f05ae055c11c8caf003a09540988b8715e62c1c5be844d184a0fca226cb7d160e002c1868637068a022c04482cf1a221bcc1e78b8485af055c11c8caf003a09541fa8c6f01aa04c45c38af3160e2df45c180b908561be438b845d05ad055e11c801d08f6170c2748c1102ae155a11ccc6f089a007412a8131100208e2226c01d04aa144463784e50899144600e847b0b86002c7404477856a2eaa226c1310a022e2c5b88b7d0f1e2bca197c0a119dd0bee00582fa80b3002c18b401d80b214fc00e8cf080b3007418f8cf10a3614f42de8059065e316c21b847708962c74735804f15e5016600e8cf1063e113460f805886f331f45c1432f8a36040c29e85c1002d07c626781f0855b002c04b41f1816a07c200ec01d00160ab419783790e962bcc27288628a171bbc3a187bf0f6e35243e243ef844e31ea197c2ad164231bc156801d065e307c1f7432f8206079c19782270d2e05ec11987b91e2229b2197cc7b0a150ab600e85bd0a7e14f428b851b18de317c62d800d001e0cbc15681a9056613a418e432f865e21d41f8401d803a13b628883798a7e139411387c285cf1cfc357873a84271484102401d89da14441738c6f18be00742c981e706f206cc57f88e315ce084c5784593886e1d7a029c02100a5163e215842f17a91626010802715d1144663d8c6f0a172cd45be8b8b0d162dc227cc4f90fa112667488978880f18e4298897e87ef1444203850a85cf1d2c29f875507ee22042c4849912a2146c6c2888705ce127c50a45898eba0dfc3e784bf1b3e225428d859f0b82307c43043f78a7e116c440875502e22544441851b0b62361429e88870b820fdc4354587895e2e221fbcbe90c561a143138679093e161c3be83f71a5d13e624f87d480b32ffc27c80588b0f127c26c4573893e38aa2b5c4a103a915665f68c0c83ab022c0ed40c98b460752031c063048e090c42d8a8080c7018c03280c91d72) (ReplayFast.packedGroup 6 0xb02073c0e711b5056e16f805882ab10ec25840e7877a1a9206ec51b1a8d030e21685e880ab06c4031805480db06644d3405580aa1e540dc81b316b501565768afb036a1e52022c48f05ba0f3402c401f847207b43fe400984820aa2002c0b7018a02a405580c3005e1b040228055000a307c1484005816e031405480ab018600bc360804500aa05740aa82070362057405b80c5015202ac061802f0d82011402a80f5054607e40ad8005003e002457d844115ed007e5d784411739002605b8009177e2d045cf8b79003e391401b8eca8013002c2208ba116fe2e8c59c84d5021214cc3f9400581ea002423f806d031210245ba8b7916ee0014578406d81ce01b457e8af915ee2bfc57883411ace0964699406d81ba2ec45ce8b8317662cf41a0806c81cf2ef45df85ad16822e7c5bc83411c8a09642fa40dd81ba0d042148bc081bb00145d08b7f167213540848370800b00145c48bc1168601b60848533084d001626a8ddb14ea19ec00f8611168a001459940099c0a03740044055833203d406e815d02aa056c07281e5107a36fc0d88417087e0026073800915fa2bec57c8af715fe2bc45778341090609646b381891a6500260048baf17622e745c18b7717662dbc5b383410906096469985c880130024112806d031e015459b8b43030e2ce20c7cbc117462e640c3c0370c05015600f805506ae1e042e08b7080ab2df45c6853300a901b65df8b4116f21e045ca400998960b840c78ba916822e7c5b4806d003e061c004418f831e13545f9852917122f045a18ba106aa247a0c7c193031e2d8c5bf829d1701064e5e08b43174210a42d5418f8682376c1b8867b0212172c59d8d9b167103d60de8c5a81c32bf45de8bc1176a03845a14045818601140c68156808b00bc061818f0386011406280c3001611d46af845b015602a40aa800b07de03d43d283e30f821efc2ab877a808b373405484171c0a030c017818f038611ac02280ab018a312c20b815d04c2084c12a8310808b030c05580c502aa064c02281c31af9083e194840f0fbd059e0b383d5089906666e68aa11502083c341819914fd083e54c8a8314c2009c10782c5149a36a453f8a7915422894540843106ae17a46d58a3a858b2a0c04182c506262a3c27485ce841f083c54145cf95060b3c15c8a95151615d4492432d806a008421584430659150640685408b9314cc0dc8dee8b83042470740b9962602e45d845bd8c6613122d8c42b0d5516b65df84ff16f1015601b80548b57007c53a43a79a0e0e9c0ed431f863e33c22bdc0890fb215ea2cec1bb00c50a0e141840b0d4d134609580968077032c01d40538216014a265c4cb001635ba20cc5890a7d0c9620c8324892b16ec2ce442f80161492133c26711c9104e0bc8494864b104c1924053869a10bc26880528b3b153c78d4175829205d22cdc61d1851084e109804282cf05940b381690dd913de2c484f6860b1efc37783050f8116662cc85ad0b5e25b22ccc9d30b6a25c2030c061038512ae21b84aa8b2f32dc00e4595987a088a293c4b31d190b960178437086a149c0c7402980523a5a164c2c9078a0ee441542c985ca275211fcddd1c2e12c4507848b016a311c164403d88663bb423a823f0de100ee78b8dbb007600f409c455f9b9a15d41b14559857a062a07fc0ff040511de166847681e7009c0798c7104e114be0058d6b0ecd135e0548558814f1abc0a5849f0b5612e42a384d70a5e029a26bc5470b56366434386a309ae14cc2af41238aea0974666830d05e2002c12a81e70245164e3878997134a0bdc091425d8aea170c12e40c992e625ac064881684bb385c2c4843b04b916262a68555801601922a6cdcd0a4d152e20d8638898b0d5c34e44ab837a1d7a0dfc1bf00c50e8e01a86028693151c392404d82b6046c02643398416265a18bc577062e15342a5834886631984138431798f215da0f6c3a311a507ae45d89770116206a015c43b00563b7c0f54033970a2cd45838b7d16e2199c5c5402b887607b40158033045e003c4df833083db10ec18b848d121a08bc4834095812a07b41178554812b00bc21d83391c7212bc00580948673131425541ed805e10ec3ee8de51dbe07b218ac05906720c6202cc0590629143e27f80df0a1d161650f854b0a9a0d2451044ef861a13ba2b4c06302ad156603180d889bb211426e455789ba18bc68d417d801605f218fc51b063d152600588ac8a7b086c45f4135826a17da032c06502ad149e0de81c1001d139e38b8085105d06b63d281ad12d1126624c84a309cd148673580d101520d6228bc771172d015602a86811bdd113e0c0844e8a23285c409450b80161f0417f87be89f301cc69344f5905e25c44e683df13b513b64b7882d13960f7c4ec44e78942264a270c7910249137e1918a01093e27f2265c00b1ad2002c27c4473905e209c1c0874288cb002c1604427803e3222004c259006e00221a0c42d084e2efa196ce6908c903be4dc8967068203bc4cb42ab863a265a107ca81065a2a82087c9671246083c4dd40ef81de2692025c967136e26ec4dc810f1349006e025801a80fb01f4155446f887612b222ac4b719a90d064cb88c5094226e2112c341044a2f842168bde80a7014c0108c82840f080c1038455195511a600582f118c60b02157c00b055e035221ec43d1b39)) (q (ReplayFast.packedGroup 6 0xfc01d806b148629c400c803b15b6175c5518027025a2b1c03a8209158201bc56c81bf14ee08542e585bc80d70064551806b004e01b45228119144a2b7208ccaa3004e056a035c01914e62a8c21882cd0232198c31c8268807f2a8c024803b0bae009400c8a5f14b628dc1668351191e197c2e5863f026a295c01f8a49042a295403582a114b904de6698aa280db10c40364119859a323a036c2cd0662323a024c03b0bae0fac1f284c106c601b44db403b950a00ec0248119026e28e4551834b07d20f9426286390cb20e2c29a8a3e826f175c55180210252051c31989e30b9604dc5348a6b1bce29ba08ccaa30696006451e8021028e04b4539403b8bae00ec024c0251546294c523802706ae012452e8119028f0d5c1f483e5195204a2096c1350c8e39ea012c1471546006422280250aca17ec1aa855d025a008c216850f0a2900960a38aa300321114216814b0af20094168834b04e218e432c834b07d20f941c585350975052e0a582e1083d052e0a58dcd0af1052e0128216828f2a8c1098281004a0b442408a9304fa0a045518213085a0b440a3814b029a29ac1f38cb2829b009421682d104e218e433181e914e1052e551821304fa0a04012842d05a209c431c866303d2196414c8aa3042609f4140828d085a0b440a38a8d0296160c1f3814d07ca0e5c0ce89e913de0f64186830f106e27c438e864f11a90a36012842d05a209c431c866303d219641f383e5051a0a641cb89e913ea0f5c4f7429987d20f940358ad9144a0e34521428d804a10b41688271028e18e433b83f70a6a2aaa140cdcd150909f6551833506960d3c6d28a64842f0b44240421587d60fa4750421380322a7a0f4c2d3191d06761f583e707d2277c4f0832113b906661a58aa282b70d2c0244119944a28da035c3e907ca14c41c58e0908bd006655180191b9a01ac08c8a6502b6291a0bbc4e31d8d056e218834b028d046608c8a6b00d7373408c8019154601ac527802302b62acc1ab804987d20f94024415b9546006408c8dcd149e01ac2148177150901ae0cc83e907ca0d3c0358a5714ba10cc2748ac31bea0b8c525852b1ada2944325810d0cb20e3a035c34f00d62acc56484e9050a156c0ad8c25158d01ae0358431028d01ae0358abd09d20fac1f382851586156c23f82e3053e14ac20d864a833311f42108579086205de1ab8146823304642eb415b87ce0f941ff82cf06a2246a08cc48b15862a8c21d84ad153613ac298853b0231051e15c829b0c8e377a09dc4311c7a308431a840b0cf904661f583e5135e0c344e9406f9c7a309c63a4049880e38f201ec5bf0dd1006601e8019091611ba01ece11150a2a34024803d01962a8c0ad8a3d14f635b431f8633025101b618789a4807b38442108579154600f41ab85fa807b056c2548d6d0c96198c33b8aa3003212bc2ad806d0aca0fdc295803d0ace14cc25d406d87ce0f9415a83c6809300642578097196e051c08c802f1d2d00660ad800b0bae29ec04b86d3003232dc1868f171bba374c51e828d151a2a246b68641026d00662eb8aa30016025c1f583e707ca398c54b8a6306aa00646e982d91426281c19082148033002c04b813b1bca1b4c27584e3087632bc01780190d9201b40f2804900dd056e2178982828f160c1f38147029a15f41f289ef11ba1cd419e8a2c826f0fac1f4827c826b0adc14c40cd819a035207ec3d102b503be2e184f081c326544b189a30e1602842d48cdc81370eac159404b8136012c43d40cd895e02a600280d88097002c4dc819901520384066804a81c305dc0b787e280971ee400581991e4218ac34280a9118a092c47d89b701c2133402589a5096e0d9c11485c708b6146c71089bc81c326dc790862d0cde133c07089bd132e0a0435e83ab077626d46858229104a048407e869100ce146c2db821281c31b844cb40a98332026c47d80a9019b085c3dc40a981de0c3c0c084d6813723ec0cc824b033a026c05480cd01c203ec19440e181c234ec2328b8281c306ec06a40a9833223ec070819d013602a40cd8135001604dc2668b82826f0c4c3dc41358106092c0058c471a7207142178135062217cc09b8d1b045e189c302857303b504d66068031043a265a054c0a91af607a204dc19d013606ec09a419d81c2092c00582f1033a0c3c15582b101f617cc09b84a1067205bc106846d12650ce63a284550fad0ac63e4820d01f624aa155c19d061e03be125800b01dd0676409853f097e17dc0cd819d0ef104de454820d0ed5038611680a901c207a4322842f190a391c69482aa81c3067411681790152002c0dd8e47011e04fc15480ad19d604dc05880e30562121c22c8cb7095e03d419c84af115a0382194c53f021d0c4e106892286230d1c3f14309893e20ea17dc49f088d06664b38c2f11f500ee0cc803a85bf06642a042dd83323aba01ec199007901de0cc8076858b066429042438332090a09cc19902710b060cc830885530664209429d8332134a0e8c19903a1069e0cc81a6852306644f64261833215b212cc1990df908e60cc8a26844b06641f6421383320e7a103c19906b107e60cc888883db066441e40e38332038a0f2c1990b3d058e0cc8162836b066449c41b39a8e0c844a14193877a05ac67f8c4f1961063e27388ce83132334042882c805706ec015418785f6) (q (ReplayFast.packedGroup 6 0x12e02d81c31b9a02540cd81df030209540f3804b0a7e010c35080818a922e2203bc2f71a39016e512853f019e002c02d8cf11d860dcc12a830f0d4200442578549050e2e2202dc08b0136032c02d825b144a002c23884a100ee0204257408b944a032c02d84e504b602bc067800b04aa0c3c0638011138a39c4350808b0646350a063c2550196016c021825a815f016c06580af018e1ff4124847304aa0c3c008826b04b5031e05780cb144a002c11a80c7095e15243f58d2900ee2002063c0af018e33c411a805b01962894005825b09ca137c2578076818f018c02e805f01960f6413c40af944a14fa040c5750466018c6e6805b00be032c005859d0876257c24580810ab101de5e08bbd0b3a37345ae8b430a2e07ec5bd405b9b9a289429f805b0a9201dc12a82310a2101de6e68077144a14fc21780cb015e2e2203bc59d0739016e21e800b039e01fc00a80cf018e032c031805f085e05840e886c7040e0b041e8835f0bfa01dc02d836b0665081e18e82a483a316ec24a83d704ea074418e8875132d073e0058015039d0586217822f190a005406580cf00160acc3638161039f16741794161845e32140b08207039e2c7c20b84c1132e016c1ae41f1841a202a0f2c2a111cd078e0058287094203020eac125046d06862f5834d000506461a98002829f0a5423b814e82ef0adc7204153944a2f045df8a250a7e09542728153053e0c6c119809b19e2127c4ed415389aa275a09dc4330b29049e4eb821b12dd03e625c883a8137002c742406d878a1b8a033c067046a01b41df888680db21ec0338231110e0ee444088870766019c0368cbb013622641638e94813712742c38cbb026101b613f80678fee019c1e2888680cf08cc3fb82cf01360eac0f183c11122019c37f8087012e01b404b854f0276129c07c8127001a054c19286c31a6904ee2a78c28824f153c14f80f9894a129c2dc817709d2079436682db110901b642988710dfe021c44d84a10b660bf41db8b13111e01b442b406784661d6c0b2800b113621c44298cbf094211b43148627111e186430281d5038a019c0938869038e215c00a81f1032203e4442813b06b903e62a785b7056a20d444981a101f2217a033c0670642254209dc3210702224a04dc09b0fee0f0443d83ab0fee0f041da887f059e04ec33f831904da0a0c350829102a2146421d8594827721ec43f854f0b76011c0a88ed704da04ec6c24291852222d471042cf87761fda136c881059e09b215bc65b198905d62d381750bbd052e5808b1506ae2c2209dc51902950416144829e81e7002c04b82e5027600bc0058e97020a05ec0958b7d17022e2459a8b710b1e0adc06f850101e504ee65781b1020a0b940bd8b7d170e2cd401385011716139409d42df972a2cdc5cc8b5703f62dca155c2f1055501261788048836f06dc196411d8a320b7a026c159023a013216dceb5160d0b661de882285a714e441d42d1877224f2167c2c710fd0aee0b583bd093e0bec2bf8724815302a406a42b9812e2c4a15ac51b0dad0ac618d829e84bb0974609402588560092123c00b048d0ab62ba832e84870b2c121831c85572a9423241bf8c12186c0df400d891612c4256857100190a9e21d8d72850b08d4411425b832a37340194195960e067c2ba8285170e2d8c21d806909622cd423f848b00462e0412d843b166a2e2c2148b711b621ac43498af3032a38645aa42a187121dd2097c5a5093a04ba121cc09092e090a14fcbb31b9a2e4459e8b83021a1a2c5bb41e1826a18340f0402589fa34b4012429b8a7e010a14cc50b0f69026604c8a0d04b10a3620b841104290a0e2db851e850330e43bf84dd0fdd09f64b282f70e0d09e60bc86de84e3170c277426989ba07a2123c235095d085623c854d08e904060808214847f154c11b42239b420b12109c43b047d05ee109817b083239d2109c58912f6084a10bcbc10a662ef2109c2130832307c590800b0ad216240bd8419045a084c07d89f31ce224044d7894f12e21c5c17b857a82031e1c10d8100842b244c4a24213883205ec02142098ade1d8410d88768343091c18540ff834203fa0f4c4030eee23a20dfc113038e1cf20cec54d0abe166a0ccc54d09e5057624f8cf682b711ec5de414f972e0f4c5c7414d801612fc21b8ec882971aec2bb40758a9a002c03a8060828f0bb40ae8374826f15441d28327044502be18e8e70803334e405740098032002209ac019029d04b600c85cc8233006433a407d96860d4c5dc40758082070a037c5b7062d01b62928c4680d716244d5404981ae02ac232402b8056256201fc48b02a900ee27288d8801b122c253857509ee130c35c82a71dd601f46258ed7001a09e41568279006f13044cb4029853a08da012c42b04dd00660128a4f020a2a8c01d801919a6066400cc03b006e00a40108aa3028e00645518a7100da29ca01bc0490076009400c8aa307ce0f945298abf1572157401b865f007d00de0128a531546006455f803b1572157402483e707ca00dc01fc4d1079100de33286991546172c2eb8019157e00ec55c806f1566157401483eb07ce0f94532803715620b6c1b18a07140a1254504403787d60fa401b82828053012401d802500322a8c01f8a53157e2ae4520806b00de00a4559406f85763102035c03f007604da01fcaa30696) (ReplayFast.packedGroup 6 0x28bc033804700961d1c17880730b1a0cdc12686a50c5a252c2f78eb70351014e004855b1b9a016c03880530a562e2c5798b7d02520d2c2a5405380e206c4004855b1b9a016c00580b717162bcc5be8509170e26ac02940718012005402380710b0a1412038c009002a32e4025806908b60a6a034c067008e012c3a3800905e201a45178ea704d2026a034c067008e012c3a3800905e2002c590858d066e361403483ab176e126c0d4807103e624ea039ccf1063e3612038c84509b101a602382f1001630e4140817d041a1374475405397122bcc5be80531669012e11980088047012c5c44009809a019c005807102fe358c622822b0b4201cc03c88cd0ffa079433688b305e233fc33586790bda19a430d866f077a05ac02d80b7047a0d2431081930a8e044c42c81ff010601a42b0802301be0344046809d0bb604b430086110392386c0fe800880f301cc038805b02fe08ac6178223188a019c03c807d0e9a2014045881480fb05fc6228c2f045601f404a809311de12e42c08956812b1e1425c85810f69024e2f8808b838e016c577811116c501f60058a3507121fd203cc2f1001601e4045874900fa1e82045c2f1001605c404588110a8e333c411408b80b60bc4005807d0116128c2578a150b0d01f603e83488117002c4a9407d99fe19ac2f683bd1d52075c310407985e20aec173817100f215fc168882280f30bc402381710712212417d4073801601c402d817f045630bc111807900fa011c045895d093e161c2578072811701c40bf8c45185e01e403e804711fa011c178800b0d5e242a03ec04713a901ce033804705e2002c1d8805b15fa2dac023807302221e7a039c00b038e24243bf890502ca01ca03cc047119501ce084812e80e3019c023874700f201c400588cd1466211c4c58d030c4e1814023800b073227da038c04700ce01e4039874705e201c403e881b1176263c0f589770b4a0f1404584db0d1218140ee408b8b4a15fc25c856311e61aa46238607038a076a03ec04705e220ec2bf899d11962754164815c80f3019c039807900fa022c02382f104ae04f2045c2f100ce011c3a3807300f201f4045800b095e024c07c880481271d3407d81f11711022e045882307720b4a045c3bd05a501f6023874705e20734223857f186a25ca03cc00b119a019c1788079103a264c67f866b12f218141cc407985e201e461c83bd0772208a03cc00b012501ce03382f1001601e403988cd00fa022c049c84b03e627fa045c00b119a0bc425182d9187101f6005849880e701e403382f100fa1ff40398297116d01f624f807380f201cc178852f120625cc1c4855713b6116c29f4079808e002c06d407381f6019c6e6804705e2002c29780db00f223343fe809900e501e6005804701b614bc6e682f1093201f410680790946127c496407d8d4a2df4166813c80f3002c24c820d012901ce5be809301ce22e2033c08b046a011c118826300ce01cc048808f00f2029403e841d177101f60458231046a098c03380730122023c052823504c601f2052c00b119a08d4023852f0132084432e8d71093a14f204cc099082901e60478091018a002c4668235027212cc2ff841500f214bc04cc49d07e501e602383e1046a098c0958dcd00b601f43b68afd172e2d0c1bb807880fb016c50a4067811608d40bc812b1b9a016c033822d058a2b8c1ad850d021201f45cb851700f101f626583ad0342093a03cc1a10c7a002c05b80030d3e17945de85d300a212ac5ae4067811601e40958dcd00b602dc04c8afd172e04fc5a18a1500fa2ee43da81a10322019c31e85e50d3e174c5de8051037a2d7204cc23500b6089c297409587f2128449f4093893a0b3435288be811708d41238b890a5e016c63d407980b61212039c179008e016c1574071808e0162035cbbd15fa2d740db8b9680972ef40dc8afc808f0bc412a806b008e23dc1878995097a028c025800b133e258c46088ad196e208c65f8625037e08bc4a3404b8016267c4b187b502de20ea023c047001612bc2ba82b2808f09540258181061e016c6e6807107fa3944735831d00f2090c1cd83cf008e1642038cdcd00960cea035c04b0302016c433404b8096013602d81568097002c025814d00d6013407a82f280d7012c0c0800b095e01ac2ba87cc809b0954039808b183e01340c280430101013602d8071005e06040258e3b00e60854045804d04b20564146844b08920c3c6258e0500161094049837d1d55024e005842504aa0754755404d80b6023c02684b30471022e025805b00e238ec039830f001610940178dcd04aa022c0ec80a481170a346258083001632dc0478489138a0f64116808b050e07a4080820f0316078c0e383a68117082c4608493171101ce038802f009605346e680c503020c3c2df803d1cee08e43f08a0d013232ec09f81b5090e024c0a7899680e303d4025c05b1b9a06c4062818104aa0c3c05b81c3167e00bc02589b3031a025403881a3034a01cc04c85f900862df42c7808a80e706040058cb7015a22b40718b89177a2e5c50a8b43176a0da41a14071838600bc0c080711cee07b2038c1c3005e06044d9818d015e1afc039808f00e2154c11b897504c216ec4c840af805e1e6419f40958302002c25782471bae12b42dd8d5904b2089410081ae81172bcc5be81cb1711)))) (q (q (ReplayFast.packedGroup 6 0x150c17c401780560024768800b016e070c02a820303a631bc00b88610ea2127c03540358056012c62d80f5086a06c403080510862017c01a8ae715fa01a4578405f965e2d740348b52806b02dc01a805f0a2e2aea028c02b016e2dcc57a8b57166e037c0fb861500a101860158bc115fe2d7c5cc805f809602dc1d1404780be011c21a8b3516fa2e2c0158b710f022bca02fc02b166a2e2c5b88af30d622e1a02ec00d005600240bf80a8801b002c257805d001210ec1b6800d070501760048575065e013e0c3804a809300ac06a4047808e00ae512853f00120a7c0248009001600ac15684ae8057012412a805d087a0024015844f032e013c62b879d0fd500ae02482550056020202ec063015601240c0800900ba035a027c02b009210f4004844f009e1faa02ec04904aa00ac05582d503020fd421e8a250012002c05b814516fa2e1c2fe83db08562cd40718027022e09bc31a8651060e12bc10e404f8012013c2ba898680930124031805f00120a7c232805d046a002464b86d880bb0024031829f08ca02ac02e8b2102be167469d8a25170e10f45be8b550886012411981b11c7e0914583846309aa2e242ba843b045e04dc132405d809208cc015404980c6012c02482ab0b16002423287af087a289402e805f01560b546b1802b16fa2c845bf8b8708560d94220827b0b9618cc34a8b070552325a024c5050096018423280ab02fe2894024805d0012358c2c5838304a2038c0d8843d00161674153815310ea019416f892717e613fc0338bbd168201a616180f080cf07d429982ff13a501965be8b8716aa2e2410e84d50b610186512805d00be06c40258465015610f4004802b16fa2c845c3815f0b3a2d540f7844300c238fc7678b0705ba118c26a818d046e2e24217855280c302ac004815f09f20aa40c681ab047d01260bf82550091016e5bd8b0503ae2d8202cc00f09e5010e00784ae8067156c12588cd00861c5400487c10e4622b44cf816500661bda021c12b0ab602dc0c484af115a0ae2019c0330b4609544b8403384aa25ca015c033008604c44808e75007e12e402c805b06de08d403080650056202429b84dc80cb1e9440b81651282044c0e38c1f01fe25a407b806512ca019c04f8707001200545528cc7051e114c102406784820782032c24101463c04306813480c3016c117836e80b700cc73a80590086016c3d28c1f070225a202dc03f093e00cc02c8901014e00ac10d8cd70f3608b43a14059920200fc25c89710f8600ac0b7805906120dba02cc971005600fc4808235105e335c2508e70807f00447844033826203ec021402d8a9a329a008c011035a0044590800b05ae05cc0158e71008604c407d89010a9a003c13884051cea003c0448d010bba1934684829301e6373418e40119ce2003c098854d002209c42cc804302062404005802d05ae00ac66f800b005a0b5c0448e7480230044021402d80860044098854d001e09c4753402b805a0bac09882f10066086c01f802b0e6d00fe0058738806700b414c802d02620bc40158304805b00cc10d82f1026200b401587c0805b00b4019803f04361bbc1818e70807f086c3e281310086002c07d87c1120212e401f879b183e1eec297851300b208b440440598b5e086c11d825319fa18943138533023219e40838545075613843de403f8436002c3e08043026203ec48081431ce900ce098802d05e2010c4ed80330e2e002c07d89d7120239c417a89af007e253c0a188ce807f02ac00589d7093a010c09880fb0f8605bc60f80ff05d201fc6aa8125139900ce3e181311ce20bc418182f7024e26bc007854d092100b609882f1005a348c16b402d805a00ca01dc9cb0073045446640339ce20c0c784402d85e200ae0078198803b003c2a685228027259413e839518d201da007c589001e0bc43058e01002600b426189f3028e2c82009c013030e003a009c00f05e20972007c00f053e004c20c830d0abe204a009c569007e0a7c00784c3005a0bbc05984e90016018401f8013053e003c261802d061a3bfc1094013801e130c01682ef01661ccc14f84eb09d2002c7008c79023a14740d7806100c9003e14f803b0026003c4ac81bb01e610e42718589005a14fc00e802b0abe00e4260810f006500762c4853f002610ec00780f308721cbc0bd804f003900ae2c4853f001600ac729805309ca352c0ea84f480a714fc272818e802715d400780130077095402c401382aa122c21d8df701e610e42c4803b0a7e004c738403b81e616240ca853f068a00ea00ec17b046a19746fb825a801f373414f80f30876002c007805904aa014c079843b0aea004e02c825509d2002c258848b068a13ec0918537062a0f2c00e853f09e9003e14f815701e610ec00784eb09c6016c15e848b0a0637cc25880130282132202dc05904aa002c029c8c100a603846fb801d02f6096a029c4e90016165c20c82db1341010604f80a111f100b600580650082331c0164041983e01d422b8cc7167e02d426181a7091a0552016c589038601041478419051627cc6ee855f005901361f887c48097002414f404781aa0026026804b00ce011c02981c5001233c4753809b049232fc31386050ad611c2004c05b00a610bc004806f0a7e116c51780150b0a011c03480b101fa08a202dc053085e002403783ab045e) (q (ReplayFast.packedGroup 5 0x164178860f0026092c00880170d4a0eac00d819d1ac9006e30780130a9a003c30e8d8700b20bc400b824b00221a941d5804d10262c841d781b30f7a0e244e640178c1e274c2a684e48027004c00b801d102e002c3838963010e25cc1e2801b0c1e25c400788b7012e128c0ba80c9165a25b41e58a18803b005c00e860f1d4d007600b800b0e0e006c2a6800f0b8609c401689650082258c478827d116e022405f85dd0c123c041168940803705b43d240178c62002c2a685c5001e01ea009c2330c1e25c43d28ef300161c1c3d2816d003a1534007827112c622dc0058cb708461c1c478800f002612544b540098f82005c00d8009137200f41bd89c2803700243d540178f82274400483851371002600b8031002e0024006c289056100264cf800d002e25bc004882d13a216d401d4009809600ac004801713a200344e58179030e11a42068091011e2334014811b023e006c4a683a1096a23fa014c017005100c60188d5f013500c600b8105002e0c6a011c0090635005e4cf801704aa25bc778800d1396008c01c882c8047267c12a896f0f8205bc00689cb196e276400b803f08ce233200bc00d139632ec416801507560f5c4cf89d9002e00cc4b7401782d20f7c0bb82bf19e900566e68362801b00341e5801713b2153c2dd801513121f3433f81510a7e097c08e813a802b00343e082c7002a270a00bc00d058e270c00b8cbb002a1f0200bc7c10046005c4b740238306003600689d11c5a02dc158400d8e2a0024018896f001a27642278022806308cc0bf802b00120332006c7150f82012c004800d0242328c014c1790f82012c01589d1030e11a416e8091011e149a011c7c113a2026c1bf82b51385005e416800d02de16a4129862d00961c54036899e801b05bc2d4855b0496094c31685ef105a0bc400684ed004626e400b89d107120ef46bf89d706fe04cc658814913860434085894d01ba0c841af80bb15961c54015803101a5008e1e18cc8802f0034125855b09da0bc416383cb1386301400ac38113ad003604182f1105a267c04380490e29001604b800180020034015800901aa34ac7688235005e00140b18181002a325c1c1804e800300ac00480d5001a01740238005005600247688029043e0a7401a80d9030234ac05b8017004606c40c6800100a20de46bd850680032d0c57e8b7b1782285406f81f70c2a0002028c21f0096002c1a0853f050e03045f984d5093e2d043598bbe804700ac0048ed118de014401184510096002c13b821909aa127c5a08bbf172a082448c405180560024768800b110601441518219110a085c24f820880a3012c004800b01ca) (ReplayFast.packedGroup 4 0x8d400282bd0916003201ccdcd0aea130400a8996804f009c0218002805f373419d400b80160102004c00b001100ae00589b88053002c0604027801622b2012c00b0925008e005802a8043002c0114007801627f2000c00b0001000e0038b4315fa2e240848dcd00061ed2003c43d16862e5c1a68b43004e018c5c481bb03822d740128bbc8007002c5a1810b172e0d34010800900020fd401c8003000e09bc31e86390bb2196402b8391036214ac22e815a800f2e5c1a6810b000e03b40958087000a2c4a001c00b06d22ef45c48b971686042c1a68021005e0024255800100522d7469d8255098e1dec3d285d5013e12e42d985e706c2000a017c00b053e02e41338303060200bc64b89b91aae1fba005c00b0aa901162d9846080830bc44dc8cbf0c5a178400f80bc801f0f741ad83570a190036007846e80030004006401f8002007a01fc00102cd00ee0008e6280730004377403580021c02019c0010e5900c60008720805b000438d402b80021c7a014c00106310076000870480370004384401780021c72009c4a1132d004607582848017153400b85c30c1e004c12580110016006c61980f300a62c1a00dcdcd03ce006c007854d002e09c4009824b0016164a00dc54d00b2005c6e6800f01de002c7338e231cc6011410340178a9a))) (q (ReplayFast.packedGroup 3 0xbc01b400f9b4a00266e68eac800f32dc01f8823132e258c003803d11820024011802d003a005c65e865b0725002604280090a5a37a2003c997000e1ed2006c29f0006002446083030069001e41180eb12c60e1c003803112b60112001c003001a010a001c003004a00360068015001a0f5c010800e801b00340018011002600aa008cda503cd003e007800d046a001401c87b5046a001401c8823053e061c001823312c608bc00c805b033e0d6c28680e90022030a007c00d046a0f5c1e680050072265c11a88231b4a0014006800f029607140428233045e008c00d801d0752005a01ccdcd059500362ba80391b9a) (q (ReplayFast.packedGroup 2 0x36941e68007001621d4002400b983e07e4110832a800f002400182331b4a0f341d5800510ea14042ba822f0a2e001c005803d08020caa005c02909420a1a002c009000608cc0068cb70076007c3dc86531606289429f82db108200cc005898480070014004843b04e6000c26088c4800b003c0048cb7000a) (ReplayFast.packedGroup 0 0x1004e0034004800307f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18945 : (runProg 6 (evenMask 217) (s18945,get4 s18945 0) p18945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h44 h76 h82 h86 h88 h90 h94 h100 h102 h108 h122
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u94 (R u90 (R u82 Z1319 82) 90) 94)
  have u92 := (R u94 (R u90 (R u82 Z1325 82) 90) 94)
  have u74 := (R u94 (R u90 (R u82 Z1331 82) 90) 94)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s18945 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5092 u36 36) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1387,(R Z5816 u102 102),Z1387,Z1387⟩,(R Z2503 u108 108),Z3517⟩,⟨⟨Z244,(R (R Z5273 u36 36) u100 100),Z244,Z244⟩,⟨(R Z1789 u36 36),(R (R (R Z6354 u24 24) u88 88) u92 92),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u49 Z2706 49),Z3799⟩,⟨⟨(R u79 Z556 79),(R (R Z5471 u36 36) u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z2045,(R (R (R Z6887 u24 24) u74 74) u88 88),Z2045,Z2045⟩,(R u113 Z2952 113),(R (R (R Z4789 u36 36) u86 86) u100 100)⟩,⟨⟨(R u79 Z793 79),Z5730,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u44 Z2252 44),(R (R (R Z7504 u24 24) u88 88) u92 92),(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R u63 Z3239 63),(R Z4963 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5147,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1470 u30 30),Z5840,(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R u113 Z2537 113),Z3596⟩,⟨⟨(R u15 Z309 15),(R (R (R Z5317 u36 36) u86 86) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1911,(R (R (R Z6398 u24 24) u88 88) u122 122),Z1911,Z1911⟩,Z2769,Z3868⟩,⟨⟨(R u79 Z648 79),Z5607,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2110,Z6997,Z2110,Z2110⟩,(R u127 Z3057 127),(R Z4874 u102 102)⟩,⟨⟨Z951,(R (R (R Z5759 u36 36) u100 100) u102 102),Z951,Z951⟩,⟨Z2342,(R (R Z7537 u24 24) u88 88),Z2342,Z2342⟩,Z3264,(R Z4999 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5176,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5991,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u49 Z2597 49),Z3644⟩,⟨⟨(R Z379 u24 24),(R (R (R (R Z5373 u36 36) u86 86) u100 100) u102 102),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1935,Z6587,Z1935,Z1935⟩,(R u127 Z2837 127),(R Z4116 u76 76)⟩,⟨⟨(R Z719 u74 74),(R (R Z5653 u36 36) u100 100),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z2144,(R (R (R Z7092 u24 24) u74 74) u88 88),Z2144,Z2144⟩,(R (R Z3122 u92 92) u108 108),(R Z4910 u76 76)⟩,⟨⟨(R u82 Z1012 82),(R (R Z5775 u36 36) u100 100),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2366,(R (R (R Z7566 u24 24) u88 88) u122 122),Z2366,Z2366⟩,(R u127 Z3297 127),(R (R (R Z5018 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z5244,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z6114 u24 24) u74 74) u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2669,Z3745⟩,⟨⟨(R u1 Z415 1),(R Z5413 u86 86),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z2009,(R Z6713 u74 74),Z2009,Z2009⟩,Z2886,Z4660⟩,⟨⟨(R u79 Z754 79),Z5705,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z2187 u74 74) u122 122),(R (R (R Z7398 u24 24) u88 88) u89 89),(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,(R Z3200 u30 30),(R Z4936 u76 76)⟩,⟨⟨(R Z1153 u24 24),(R Z5791 u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2400 u102 102),(R Z7767 u122 122),(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3397,(R Z5035 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5125,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1392 u92 92),Z5822,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u49 Z2513 49),Z3536⟩,⟨⟨Z263,(R Z5277 u102 102),Z263,Z263⟩,⟨(R Z1812 u100 100),(R (R Z6367 u24 24) u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u113 Z2731 113),Z3827⟩,⟨⟨Z579,Z5503,Z579,Z579⟩,⟨(R Z2053 u36 36),(R (R Z6949 u24 24) u88 88),(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2986,(R Z4850 u102 102)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5745,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u44 Z2261 44),(R (R (R Z7510 u24 24) u88 88) u92 92),(R u44 Z2261 44),(R u44 Z2261 44)⟩,(R u127 Z3249 127),(R Z4980 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5152 u36 36) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1499 u89 89),Z5861,(R Z1499 u89 89),(R Z1499 u89 89)⟩,(R u49 Z2543 49),Z3616⟩,⟨⟨(R u79 Z334 79),(R Z5345 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1919 u102 102),(R Z6423 u89 89),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R Z2800 u102 102),Z3877⟩,⟨⟨Z669,(R (R Z5615 u36 36) u100 100),Z669,Z669⟩,⟨Z2122,Z7012,Z2122,Z2122⟩,Z3068,Z4882⟩,⟨⟨(R Z965 u81 81),(R (R Z5763 u36 36) u100 100),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2347,(R (R Z7543 u24 24) u88 88),Z2347,Z2347⟩,(R u63 Z3268 63),(R Z5004 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5188,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6039,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u113 Z2622 113),Z3663⟩,⟨⟨Z390,(R (R (R Z5377 u36 36) u86 86) u100 100),Z390,Z390⟩,⟨Z1939,Z6619,Z1939,Z1939⟩,(R u127 Z2847 127),(R (R Z4516 u36 36) u100 100)⟩,⟨⟨(R u15 Z732 15),(R (R Z5667 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u44 Z2148 44),(R (R Z7112 u74 74) u92 92),(R u44 Z2148 44),(R u44 Z2148 44)⟩,(R u63 Z3140 63),(R Z4918 u76 76)⟩,⟨⟨Z1046,(R (R Z5779 u36 36) u100 100),Z1046,Z1046⟩,⟨Z2371,(R Z7648 u92 92),Z2371,Z2371⟩,Z3317,(R (R Z5022 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5254,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1733 u36 36),(R Z6135 u74 74),(R Z1733 u36 36),(R Z1733 u36 36)⟩,Z2680,Z3758⟩,⟨⟨Z470,Z5432,Z470,Z470⟩,⟨Z2025,(R (R Z6736 u74 74) u92 92),Z2025,Z2025⟩,Z2897,Z4716⟩,⟨⟨(R u15 Z761 15),(R (R Z5711 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2229,(R (R Z7408 u24 24) u88 88),Z2229,Z2229⟩,Z3211,(R (R (R Z4943 u76 76) u86 86) u102 102)⟩,⟨⟨(R Z1176 u88 88),(R Z5797 u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u63 (R u15 Z2420 15) 63),Z3418,(R Z5045 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5135,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1402,Z5827,Z1402,Z1402⟩,(R u113 Z2526 113),Z3553⟩,⟨⟨Z284,Z5294,Z284,Z284⟩,⟨Z1817,(R (R Z6375 u24 24) u88 88),Z1817,Z1817⟩,(R u113 Z2739 113),Z3832⟩,⟨⟨(R u44 Z585 44),Z5587,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z2066,(R (R Z6956 u24 24) u88 88),Z2066,Z2066⟩,(R Z2991 u26 26),(R (R Z4863 u36 36) u100 100)⟩,⟨⟨Z917,Z5750,Z917,Z917⟩,⟨(R u44 (R Z2268 u36 36) 44),(R (R Z7524 u24 24) u88 88),(R u44 (R Z2268 u36 36) 44),(R u44 (R Z2268 u36 36) 44)⟩,(R u127 Z3253 127),(R Z4987 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5156 u36 36) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u94 (R u90 Z1538 90) 94),Z5869,(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,(R u49 Z2549 49),Z3620⟩,⟨⟨(R u79 Z343 79),(R (R (R Z5353 u36 36) u86 86) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1927,Z6535,Z1927,Z1927⟩,(R (R Z2804 u86 86) u102 102),Z3881⟩,⟨⟨(R Z695 u30 30),(R Z5624 u102 102),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2134,(R (R (R Z7068 u24 24) u74 74) u88 88),Z2134,Z2134⟩,(R u44 Z3085 44),Z4892⟩,⟨⟨Z970,(R (R Z5767 u36 36) u100 100),Z970,Z970⟩,⟨Z2352,(R (R Z7550 u24 24) u88 88),Z2352,Z2352⟩,(R u63 Z3272 63),(R Z5010 u76 76)⟩⟩,⟨⟨⟨Z162,(R (R (R Z5198 u36 36) u86 86) u100 100),Z162,Z162⟩,⟨(R Z1629 u30 30),(R Z6055 u92 92),(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R u113 Z2633 113),Z3690⟩,⟨⟨(R Z400 u88 88),(R (R (R Z5381 u36 36) u86 86) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1943,Z6643,Z1943,Z1943⟩,Z2855,(R (R Z4568 u36 36) u100 100)⟩,⟨⟨(R u79 Z742 79),(R Z5676 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2153,(R Z7159 u74 74),Z2153,Z2153⟩,(R u127 Z3162 127),(R Z4924 u76 76)⟩,⟨⟨(R (R Z1072 u81 81) u86 86),(R (R Z5783 u36 36) u100 100),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2380,(R Z7671 u92 92),Z2380,Z2380⟩,Z3324,(R (R Z5026 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5264,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1737,(R Z6155 u74 74),Z1737,Z1737⟩,Z2688,Z3763⟩,⟨⟨(R Z483 u26 26),(R (R Z5454 u36 36) u100 100),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z2030,(R (R (R Z6793 u24 24) u88 88) u89 89),Z2030,Z2030⟩,(R Z2907 u88 88),Z4757⟩,⟨⟨(R u15 Z765 15),(R (R Z5715 u36 36) u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2237 u108 108),(R (R (R (R Z7489 u24 24) u88 88) u89 89) u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u94 Z3218 94),(R (R Z4949 u76 76) u86 86)⟩,⟨⟨Z1181,(R Z5808 u102 102),Z1181,Z1181⟩,(R u127 (R u79 Z2446 79) 127),Z3458,(R Z5052 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5139 u102 102),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1412,Z5831,Z1412,Z1412⟩,(R u113 Z2531 113),Z3575⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z5304,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1892,(R (R Z6390 u24 24) u88 88),Z1892,Z1892⟩,Z2750,Z3848⟩,⟨⟨(R u15 Z634 15),Z5600,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z6974 u92 92),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R u127 Z3049 127),(R Z4869 u102 102)⟩,⟨⟨Z941,(R (R (R Z5755 u36 36) u100 100) u102 102),Z941,Z941⟩,⟨Z2327,(R (R (R Z7530 u24 24) u88 88) u122 122),Z2327,Z2327⟩,(R u127 Z3259 127),(R Z4991 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5161 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1553,(R Z5959 u74 74),Z1553,Z1553⟩,(R u113 Z2573 113),Z3637⟩,⟨⟨Z366,(R (R Z5364 u86 86) u102 102),Z366,Z366⟩,⟨Z1931,Z6555,Z1931,Z1931⟩,(R u63 Z2815 63),(R (R (R Z4084 u36 36) u76 76) u100 100)⟩,⟨⟨Z706,Z5635,Z706,Z706⟩,⟨(R u44 Z2138 44),(R (R (R Z7086 u24 24) u74 74) u88 88),(R u44 Z2138 44),(R u44 Z2138 44)⟩,(R (R Z3118 u108 108) u122 122),Z4901⟩,⟨⟨Z990,(R (R Z5771 u36 36) u100 100),Z990,Z990⟩,⟨Z2362,(R (R Z7562 u24 24) u88 88),Z2362,Z2362⟩,(R u127 Z3292 127),(R (R (R Z5014 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R Z166 u36 36),Z5236,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6075,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2645,Z3729⟩,⟨⟨(R Z404 u88 88),(R (R Z5388 u86 86) u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z2001,Z6691,Z2001,Z2001⟩,(R Z2882 u24 24),(R (R Z4584 u36 36) u100 100)⟩,⟨⟨(R u79 Z747 79),Z5698,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2167,(R (R Z7311 u24 24) u88 88),Z2167,Z2167⟩,(R u127 Z3166 127),(R Z4929 u76 76)⟩,⟨⟨(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R Z5787 u36 36) u100 100),(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R (R Z1098 u18 18) u24 24) u30 30)⟩,⟨Z2387,Z7742,Z2387,Z2387⟩,Z3359,(R Z5031 u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z5268 u36 36) u100 100) u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1763 u102 102),(R (R Z6294 u24 24) u88 88),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R Z2697 u100 100),Z3774⟩,⟨⟨(R u15 Z531 15),(R (R Z5465 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z2038,(R (R Z6799 u24 24) u88 88),Z2038,Z2038⟩,(R Z2911 u88 88),(R (R Z4774 u36 36) u100 100)⟩,⟨⟨(R u79 Z786 79),(R Z5722 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u44 Z2245 44),(R (R (R Z7498 u24 24) u88 88) u89 89),(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u63 Z3232 63),(R Z4955 u76 76)⟩,⟨⟨Z1341,(R Z5812 u102 102),Z1341,Z1341⟩,Z2478,Z3498,Z5068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5098,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1388 u89 89) u92 92),Z5817,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,Z2504,Z3527⟩,⟨⟨Z247,(R (R Z5274 u36 36) u100 100),Z247,Z247⟩,⟨Z1791,(R (R Z6362 u24 24) u88 88),Z1791,Z1791⟩,(R u49 Z2707 49),Z3800⟩,⟨⟨(R u79 Z557 79),(R (R Z5472 u36 36) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z2046,(R (R Z6889 u74 74) u92 92),Z2046,Z2046⟩,(R u113 Z2955 113),(R Z4792 u86 86)⟩,⟨⟨(R u79 Z794 79),Z5735,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u44 Z2254 44),(R (R (R Z7505 u24 24) u88 88) u92 92),(R u44 Z2254 44),(R u44 Z2254 44)⟩,(R u63 Z3244 63),(R Z4964 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5148 u36 36) u100 100) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1471 u30 30),Z5841,(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R u113 (R Z2540 u81 81) 113),Z3613⟩,⟨⟨(R u15 Z320 15),(R Z5341 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1912,(R (R (R Z6399 u24 24) u88 88) u122 122),Z1912,Z1912⟩,Z2773,Z3873⟩,⟨⟨(R u79 Z656 79),(R (R Z5610 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z2112,Z6999,Z2112,Z2112⟩,(R u127 Z3061 127),Z4877⟩,⟨⟨Z952,(R (R (R Z5760 u36 36) u100 100) u102 102),Z952,Z952⟩,⟨Z2343,(R (R (R Z7538 u24 24) u88 88) u122 122),Z2343,Z2343⟩,(R u63 Z3265 63),(R Z5000 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5183,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6015,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u49 Z2598 49),Z3649⟩,⟨⟨Z380,(R (R (R Z5374 u36 36) u86 86) u100 100),Z380,Z380⟩,⟨Z1936,(R Z6598 u122 122),Z1936,Z1936⟩,(R u127 Z2840 127),(R (R Z4152 u36 36) u100 100)⟩,⟨⟨(R u15 Z726 15),Z5659,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2145,(R (R (R Z7093 u24 24) u74 74) u88 88),Z2145,Z2145⟩,(R (R (R Z3123 u92 92) u108 108) u122 122),(R (R (R Z4911 u36 36) u76 76) u100 100)⟩,⟨⟨(R (R Z1021 u88 88) u92 92),(R (R Z5776 u36 36) u100 100),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2367,(R Z7644 u92 92),Z2367,Z2367⟩,(R u127 Z3298 127),(R (R (R Z5019 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z5245,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z6115 u24 24) u74 74) u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2670 u36 36),Z3746⟩,⟨⟨(R u65 Z447 65),(R Z5414 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z2015,(R (R Z6717 u24 24) u88 88),Z2015,Z2015⟩,Z2888,Z4668⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5708 u36 36) u100 100) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R (R Z2188 u74 74) u108 108) u122 122),(R (R (R Z7399 u24 24) u88 88) u92 92),(R (R (R Z2188 u74 74) u108 108) u122 122),(R (R (R Z2188 u74 74) u108 108) u122 122)⟩,(R Z3201 u30 30),(R (R Z4939 u76 76) u86 86)⟩,⟨⟨(R Z1154 u24 24),(R Z5794 u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2401,Z7774,Z2401,Z2401⟩,Z3399,(R Z5038 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5126,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1399,Z5824,Z1399,Z1399⟩,(R u49 Z2515 49),Z3538⟩,⟨⟨Z267,(R Z5281 u102 102),Z267,Z267⟩,⟨(R Z1813 u100 100),(R (R Z6370 u24 24) u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u113 Z2732 113),Z3829⟩,⟨⟨(R u44 Z580 44),Z5504,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z2056 u36 36),(R (R Z6951 u24 24) u88 88),(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R Z2988 u26 26),(R (R (R Z4859 u36 36) u100 100) u102 102)⟩,⟨⟨(R u90 (R u82 Z904 82) 90),Z5747,(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨(R u44 (R Z2263 u36 36) 44),(R (R (R (R Z7511 u24 24) u88 88) u92 92) u122 122),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,(R u127 Z3250 127),(R (R (R Z4981 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z5153 u36 36) u100 100),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5862,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,(R u49 Z2544 49),Z3617⟩,⟨⟨(R u79 Z335 79),(R Z5348 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1920 u102 102),(R Z6463 u92 92),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R Z2801 u86 86),Z3878⟩,⟨⟨Z671,(R Z5618 u102 102),Z671,Z671⟩,⟨Z2130,Z7014,Z2130,Z2130⟩,Z3071,Z4883⟩,⟨⟨(R Z966 u81 81),(R (R Z5764 u36 36) u100 100),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2348,(R (R Z7544 u24 24) u88 88),Z2348,Z2348⟩,(R u63 Z3269 63),(R Z5007 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5191,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1606,Z6043,Z1606,Z1606⟩,(R u113 Z2623 113),Z3666⟩,⟨⟨Z392,(R (R (R Z5378 u36 36) u86 86) u100 100),Z392,Z392⟩,⟨Z1940,Z6623,Z1940,Z1940⟩,(R u127 Z2849 127),(R (R (R Z4556 u36 36) u100 100) u102 102)⟩,⟨⟨(R u15 Z734 15),(R (R Z5668 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u44 Z2150 44),(R Z7131 u74 74),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R u127 Z3151 127),(R Z4919 u76 76)⟩,⟨⟨Z1063,(R (R Z5780 u36 36) u100 100),Z1063,Z1063⟩,⟨Z2375,(R Z7650 u92 92),Z2375,Z2375⟩,Z3318,(R (R Z5023 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5258 u36 36) u100 100),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1734 u36 36),(R Z6139 u74 74),(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2682,Z3759⟩,⟨⟨Z472,Z5439,Z472,Z472⟩,⟨Z2027,(R Z6746 u74 74),Z2027,Z2027⟩,Z2899,(R Z4733 u76 76)⟩,⟨⟨(R u15 Z762 15),(R (R Z5712 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2230,(R (R Z7409 u24 24) u88 88),Z2230,Z2230⟩,(R u94 Z3212 94),(R (R Z4945 u76 76) u86 86)⟩,⟨⟨(R Z1177 u88 88),(R Z5805 u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u63 (R u15 Z2421 15) 63),Z3420,(R Z5048 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5136,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1403,Z5828,Z1403,Z1403⟩,(R u113 Z2527 113),Z3559⟩,⟨⟨(R Z295 u102 102),Z5299,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1871,(R (R Z6379 u24 24) u88 88),Z1871,Z1871⟩,(R u113 Z2743 113),Z3842⟩,⟨⟨(R u15 Z621 15),Z5596,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2076,(R (R Z6957 u24 24) u88 88),Z2076,Z2076⟩,(R u63 Z3024 63),(R (R Z4864 u36 36) u100 100)⟩,⟨⟨Z922,Z5751,Z922,Z922⟩,⟨Z2318,(R (R Z7527 u24 24) u88 88),Z2318,Z2318⟩,(R u127 Z3254 127),(R Z4988 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z5158 u102 102),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u94 (R u90 Z1539 90) 94),Z5870,(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,(R u113 Z2568 113),Z3632⟩,⟨⟨(R u79 Z344 79),(R (R Z5354 u86 86) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1928,Z6539,Z1928,Z1928⟩,(R (R Z2805 u86 86) u102 102),Z3885⟩,⟨⟨(R Z696 u30 30),Z5625,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z2135,(R (R (R (R Z7082 u24 24) u74 74) u88 88) u89 89),Z2135,Z2135⟩,Z3086,Z4893⟩,⟨⟨Z978,(R (R Z5768 u36 36) u100 100),Z978,Z978⟩,⟨Z2356,(R (R (R Z7551 u24 24) u88 88) u122 122),Z2356,Z2356⟩,(R u63 Z3273 63),(R Z5011 u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z5204 u86 86),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1630 u24 24) u30 30),Z6063,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,(R u113 Z2634 113),Z3691⟩,⟨⟨Z401,(R (R Z5383 u86 86) u102 102),Z401,Z401⟩,⟨Z1944,Z6647,Z1944,Z1944⟩,Z2859,(R (R Z4572 u36 36) u100 100)⟩,⟨⟨(R u79 Z743 79),(R Z5677 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2154,(R (R (R Z7307 u24 24) u88 88) u89 89),Z2154,Z2154⟩,(R u127 Z3163 127),(R Z4926 u76 76)⟩,⟨⟨(R (R Z1074 u81 81) u86 86),(R (R Z5784 u36 36) u100 100),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2381,(R Z7683 u92 92),Z2381,Z2381⟩,Z3352,(R (R Z5027 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5265,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z6163 u74 74),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,Z2691,Z3764⟩,⟨⟨(R Z484 u26 26),Z5460,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z2032,(R (R (R Z6794 u24 24) u88 88) u92 92),Z2032,Z2032⟩,(R Z2908 u88 88),(R (R Z4758 u36 36) u100 100)⟩,⟨⟨(R u15 Z766 15),(R (R Z5716 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2238 u108 108),(R (R (R Z7491 u24 24) u88 88) u89 89),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u94 Z3219 94),(R (R Z4950 u76 76) u86 86)⟩,⟨⟨(R Z1257 u26 26),(R Z5809 u102 102),(R Z1257 u26 26),(R Z1257 u26 26)⟩,(R u127 (R u79 Z2447 79) 127),Z3460,(R Z5054 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z5144,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1413,Z5835,Z1413,Z1413⟩,(R u113 Z2532 113),Z3589⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z5307,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1893,(R (R Z6391 u24 24) u88 88),Z1893,Z1893⟩,Z2753,Z3854⟩,⟨⟨(R u79 Z645 79),Z5604,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z6975 u92 92),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,(R u127 Z3050 127),(R Z4870 u102 102)⟩,⟨⟨Z948,(R (R (R Z5756 u36 36) u100 100) u102 102),Z948,Z948⟩,⟨Z2329,(R (R Z7531 u24 24) u88 88),Z2329,Z2329⟩,(R u127 Z3260 127),(R (R (R Z4992 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5163 u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5974 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 (R u82 Z2574 82) 113),Z3639⟩,⟨⟨(R Z374 u24 24),(R Z5369 u86 86),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1932,Z6558,Z1932,Z1932⟩,(R u63 Z2820 63),(R Z4096 u76 76)⟩,⟨⟨(R u94 Z711 94),Z5647,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u44 Z2139 44),(R (R (R Z7087 u24 24) u74 74) u88 88),(R u44 Z2139 44),(R u44 Z2139 44)⟩,(R (R Z3119 u92 92) u122 122),(R Z4906 u76 76)⟩,⟨⟨(R u82 Z999 82),(R (R Z5772 u36 36) u100 100),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2363,(R (R (R Z7563 u24 24) u88 88) u122 122),Z2363,Z2363⟩,(R u127 Z3293 127),(R (R (R Z5015 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R (R Z5237 u36 36) u100 100),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6087,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2647,Z3735⟩,⟨⟨(R Z405 u88 88),(R (R Z5389 u86 86) u102 102),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z2004,Z6695,Z2004,Z2004⟩,(R Z2883 u24 24),(R (R Z4588 u36 36) u100 100)⟩,⟨⟨(R u79 Z748 79),Z5700,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z7317 u24 24) u88 88),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,Z3177,(R Z4933 u76 76)⟩,⟨⟨(R (R Z1100 u24 24) u30 30),(R (R Z5788 u36 36) u100 100),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2390,Z7755,Z2390,Z2390⟩,Z3372,(R Z5032 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5270 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1786 u36 36),(R (R Z6295 u24 24) u88 88),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R Z2698 u100 100),Z3793⟩,⟨⟨(R u79 Z550 79),(R (R Z5466 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z2039,(R (R Z6803 u24 24) u88 88),Z2039,Z2039⟩,Z2912,(R Z4775 u102 102)⟩,⟨⟨(R u79 Z787 79),(R Z5723 u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u44 Z2246 44),(R (R (R Z7499 u24 24) u88 88) u89 89),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u63 Z3234 63),(R (R (R Z4956 u36 36) u76 76) u100 100)⟩,⟨⟨Z1343,(R Z5813 u102 102),Z1343,Z1343⟩,Z2495,Z3500,Z5069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5101,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1389 u89 89) u92 92),Z5818,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,(R Z2505 u108 108),Z3528⟩,⟨⟨Z261,(R (R Z5275 u36 36) u100 100),Z261,Z261⟩,⟨Z1808,(R (R Z6363 u24 24) u88 88),Z1808,Z1808⟩,(R u49 Z2719 49),Z3823⟩,⟨⟨(R Z562 u76 76),(R Z5477 u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z2050,(R (R (R Z6946 u24 24) u88 88) u89 89),Z2050,Z2050⟩,(R (R Z2961 u89 89) u122 122),(R Z4840 u102 102)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5736,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u44 Z2255 44),(R (R (R Z7508 u24 24) u88 88) u92 92),(R u44 Z2255 44),(R u44 Z2255 44)⟩,(R u63 Z3247 63),(R Z4965 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5150 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u94 Z1481 94),Z5858,(R u94 Z1481 94),(R u94 Z1481 94)⟩,Z2541,Z3614⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5342 u36 36) u86 86) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1913,(R Z6411 u89 89),Z1913,Z1913⟩,Z2781,Z3874⟩,⟨⟨(R u79 Z658 79),(R (R Z5613 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2115,Z7001,Z2115,Z2115⟩,(R u127 Z3062 127),Z4878⟩,⟨⟨Z953,(R (R Z5761 u36 36) u100 100),Z953,Z953⟩,⟨Z2344,(R (R Z7539 u24 24) u88 88),Z2344,Z2344⟩,(R u63 Z3266 63),(R (R (R Z5002 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5185,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6023,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u49 Z2610 49),Z3651⟩,⟨⟨Z383,(R (R (R Z5375 u36 36) u86 86) u100 100),Z383,Z383⟩,⟨Z1937,Z6603,Z1937,Z1937⟩,(R u127 Z2841 127),Z4168⟩,⟨⟨(R u15 Z728 15),Z5661,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2146,(R (R (R (R Z7094 u24 24) u74 74) u88 88) u122 122),Z2146,Z2146⟩,(R u63 Z3127 63),(R Z4914 u76 76)⟩,⟨⟨Z1023,(R (R Z5777 u36 36) u100 100),Z1023,Z1023⟩,⟨Z2368,(R Z7645 u92 92),Z2368,Z2368⟩,(R u127 Z3299 127),(R (R (R Z5020 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z5246,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6131 u74 74),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2671 u36 36),Z3747⟩,⟨⟨(R u65 Z450 65),(R Z5415 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z2016,(R Z6719 u92 92),Z2016,Z2016⟩,Z2891,Z4680⟩,⟨⟨(R u15 Z759 15),(R (R Z5709 u36 36) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2189,(R (R Z7401 u24 24) u88 88),Z2189,Z2189⟩,(R Z3202 u30 30),(R (R Z4941 u76 76) u86 86)⟩,⟨⟨Z1167,(R Z5795 u102 102),Z1167,Z1167⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7806,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3413,(R Z5039 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5128 u36 36) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1400,Z5825,Z1400,Z1400⟩,(R u49 Z2524 49),Z3540⟩,⟨⟨Z270,(R Z5283 u102 102),Z270,Z270⟩,⟨(R Z1814 u100 100),(R (R Z6371 u24 24) u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u113 Z2733 113),Z3830⟩,⟨⟨(R u44 Z581 44),Z5506,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z2064,(R (R Z6952 u24 24) u88 88),Z2064,Z2064⟩,(R Z2989 u26 26),(R (R Z4860 u36 36) u100 100)⟩,⟨⟨(R u90 (R u82 Z905 82) 90),Z5748,(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨(R u44 (R Z2264 u36 36) 44),(R (R Z7522 u24 24) u88 88),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,(R u127 Z3251 127),(R (R Z4982 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5154 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u94 (R u90 Z1532 90) 94),Z5863,(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,(R u49 Z2546 49),Z3618⟩,⟨⟨(R u79 Z340 79),(R Z5350 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1922 u102 102),(R Z6467 u92 92),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R (R Z2802 u86 86) u102 102),Z3879⟩,⟨⟨Z689,(R Z5622 u102 102),Z689,Z689⟩,⟨Z2131,Z7032,Z2131,Z2131⟩,(R u44 Z3079 44),Z4887⟩,⟨⟨(R Z967 u81 81),(R (R Z5765 u36 36) u100 100),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2350,(R (R Z7548 u24 24) u88 88),Z2350,Z2350⟩,(R u63 Z3270 63),(R Z5008 u76 76)⟩⟩,⟨⟨⟨Z139,(R Z5195 u86 86),Z139,Z139⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z6046 u24 24) u88 88),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,(R u113 Z2624 113),Z3680⟩,⟨⟨Z394,(R (R (R Z5379 u36 36) u86 86) u100 100),Z394,Z394⟩,⟨Z1941,Z6631,Z1941,Z1941⟩,(R u127 Z2850 127),(R (R Z4560 u36 36) u100 100)⟩,⟨⟨(R u15 Z739 15),(R (R Z5669 u36 36) u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u44 Z2151 44),(R Z7133 u74 74),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R u127 Z3152 127),(R Z4920 u76 76)⟩,⟨⟨(R (R Z1070 u81 81) u86 86),(R (R Z5781 u36 36) u100 100),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2377,(R Z7663 u92 92),Z2377,Z2377⟩,Z3319,(R (R Z5024 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5259 u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1735 u36 36),(R Z6143 u74 74),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2684,Z3761⟩,⟨⟨Z481,Z5441,Z481,Z481⟩,⟨Z2028,(R (R Z6765 u24 24) u88 88),Z2028,Z2028⟩,Z2902,(R Z4740 u76 76)⟩,⟨⟨(R u15 Z763 15),(R (R Z5713 u36 36) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2235,(R (R (R Z7410 u24 24) u88 88) u122 122),Z2235,Z2235⟩,(R u94 Z3213 94),(R (R Z4946 u76 76) u86 86)⟩,⟨⟨(R Z1179 u88 88),(R Z5806 u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,(R u127 (R u79 Z2437 79) 127),Z3452,(R Z5049 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5137,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1404,Z5829,Z1404,Z1404⟩,(R u113 Z2528 113),Z3560⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z5300,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1873,(R (R Z6386 u24 24) u88 88),Z1873,Z1873⟩,(R u113 Z2744 113),Z3843⟩,⟨⟨(R u15 Z622 15),(R (R Z5598 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R (R Z6958 u24 24) u88 88) u122 122),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,(R u63 Z3037 63),(R (R Z4865 u36 36) u100 100)⟩,⟨⟨Z937,(R (R (R Z5753 u36 36) u100 100) u102 102),Z937,Z937⟩,⟨Z2319,(R (R Z7528 u24 24) u88 88),Z2319,Z2319⟩,(R u127 Z3257 127),(R Z4989 u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5159 u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u94 (R u90 Z1545 90) 94),Z5872,(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,(R u113 Z2570 113),Z3633⟩,⟨⟨(R u79 Z346 79),(R Z5359 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1929,Z6543,Z1929,Z1929⟩,Z2806,(R (R Z4012 u36 36) u100 100)⟩,⟨⟨(R Z697 u30 30),Z5630,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z2136,(R (R (R (R Z7083 u24 24) u74 74) u88 88) u92 92),Z2136,Z2136⟩,(R u44 Z3087 44),Z4894⟩,⟨⟨Z979,(R (R Z5769 u36 36) u100 100),Z979,Z979⟩,⟨Z2357,(R (R Z7555 u24 24) u88 88),Z2357,Z2357⟩,(R u63 Z3274 63),(R (R (R (R Z5012 u36 36) u76 76) u100 100) u102 102)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5206 u86 86),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R (R Z1657 u88 88) u92 92),Z6067,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,(R u113 Z2635 113),Z3703⟩,⟨⟨(R Z402 u88 88),(R (R Z5385 u86 86) u102 102),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1977,Z6663,Z1977,Z1977⟩,Z2871,(R (R Z4576 u36 36) u100 100)⟩,⟨⟨(R u79 Z744 79),(R Z5678 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2155,(R (R (R Z7308 u24 24) u88 88) u92 92),Z2155,Z2155⟩,(R u127 Z3164 127),(R (R (R Z4927 u36 36) u76 76) u100 100)⟩,⟨⟨(R Z1075 u81 81),(R (R Z5785 u36 36) u100 100),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2384,(R Z7685 u92 92),Z2384,Z2384⟩,Z3355,(R (R Z5028 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5266,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z6238 u24 24) u88 88),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R Z2694 u100 100),Z3765⟩,⟨⟨(R Z485 u26 26),Z5462,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z2033,(R (R Z6796 u24 24) u88 88),Z2033,Z2033⟩,(R Z2909 u88 88),Z4761⟩,⟨⟨(R u15 Z767 15),(R Z5719 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2240 u108 108),(R (R (R Z7492 u24 24) u88 88) u89 89),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u94 Z3223 94),(R (R Z4951 u76 76) u86 86)⟩,⟨⟨(R Z1259 u26 26),(R Z5810 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,Z2454,Z3464,(R Z5055 u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5145,Z35,Z35⟩,⟨Z1414,Z5836,Z1414,Z1414⟩,(R u113 Z2534 113),Z3591⟩,⟨⟨Z300,Z5308,Z300,Z300⟩,⟨Z1894,(R (R Z6394 u24 24) u88 88),Z1894,Z1894⟩,Z2767,Z3861⟩,⟨⟨(R u79 Z646 79),Z5605,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2084,(R Z6980 u92 92),Z2084,Z2084⟩,(R u127 Z3051 127),(R Z4871 u102 102)⟩,⟨⟨Z949,(R (R (R Z5757 u36 36) u100 100) u102 102),Z949,Z949⟩,⟨Z2330,(R (R Z7532 u24 24) u88 88),Z2330,Z2330⟩,(R u127 Z3261 127),(R (R Z4993 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5167,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5975 u24 24) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 (R u82 Z2577 82) 113),Z3641⟩,⟨⟨(R Z376 u24 24),(R Z5371 u86 86),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1933,Z6559,Z1933,Z1933⟩,(R u63 Z2826 63),(R Z4100 u76 76)⟩,⟨⟨Z712,Z5650,Z712,Z712⟩,⟨(R u44 Z2140 44),(R (R (R Z7088 u24 24) u74 74) u88 88),(R u44 Z2140 44),(R u44 Z2140 44)⟩,(R (R (R Z3120 u92 92) u108 108) u122 122),(R Z4908 u76 76)⟩,⟨⟨(R u82 Z1000 82),(R (R Z5773 u36 36) u100 100),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2364,(R (R Z7564 u24 24) u88 88),Z2364,Z2364⟩,(R u127 Z3295 127),(R (R (R Z5016 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨Z173,Z5239,Z173,Z173⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6091,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2665,Z3739⟩,⟨⟨Z406,(R Z5408 u86 86),Z406,Z406⟩,⟨Z2006,Z6703,Z2006,Z2006⟩,(R Z2884 u24 24),(R Z4596 u102 102)⟩,⟨⟨(R u79 Z751 79),Z5702,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z2185 u74 74) u108 108) u122 122),(R (R Z7318 u24 24) u88 88),(R (R (R Z2185 u74 74) u108 108) u122 122),(R (R (R Z2185 u74 74) u108 108) u122 122)⟩,Z3194,(R Z4934 u76 76)⟩,⟨⟨(R (R (R Z1102 u18 18) u24 24) u30 30),(R Z5789 u102 102),(R (R (R Z1102 u18 18) u24 24) u30 30),(R (R (R Z1102 u18 18) u24 24) u30 30)⟩,⟨(R Z2398 u102 102),(R Z7758 u122 122),(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3392,(R Z5033 u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5271 u36 36) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1787 u36 36),Z6323,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R Z2699 u100 100),Z3794⟩,⟨⟨(R u79 Z551 79),(R (R Z5469 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z2040,(R (R Z6804 u24 24) u88 88),Z2040,Z2040⟩,(R u49 Z2920 49),Z4776⟩,⟨⟨(R u79 Z788 79),(R Z5724 u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u44 Z2248 44),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u44 Z2248 44),(R u44 Z2248 44)⟩,(R u63 Z3235 63),(R (R Z4957 u76 76) u102 102)⟩,⟨⟨Z1357,(R Z5814 u102 102),Z1357,Z1357⟩,(R Z2501 u108 108),Z3503,(R (R (R Z5078 u36 36) u86 86) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5116,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1390 u89 89) u92 92),Z5819,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,(R u49 Z2511 49),Z3531⟩,⟨⟨Z262,(R (R Z5276 u36 36) u100 100),Z262,Z262⟩,⟨Z1809,(R (R Z6366 u24 24) u88 88),Z1809,Z1809⟩,(R u113 Z2727 113),Z3826⟩,⟨⟨Z573,(R Z5479 u102 102),Z573,Z573⟩,⟨(R Z2052 u36 36),(R (R (R Z6947 u24 24) u88 88) u92 92),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2977,(R (R Z4849 u36 36) u100 100)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5743,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u44 Z2258 44),(R (R (R Z7509 u24 24) u88 88) u92 92),(R u44 Z2258 44),(R u44 Z2258 44)⟩,(R u127 Z3248 127),(R Z4979 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5151 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u94 Z1482 94),Z5860,(R u94 Z1482 94),(R u94 Z1482 94)⟩,(R u49 Z2542 49),Z3615⟩,⟨⟨(R u79 Z331 79),(R (R Z5343 u86 86) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1918 u102 102),(R Z6419 u89 89),(R Z1918 u102 102),(R Z1918 u102 102)⟩,Z2790,Z3875⟩,⟨⟨(R u79 Z660 79),(R (R Z5614 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2121,Z7010,Z2121,Z2121⟩,(R u127 Z3063 127),Z4881⟩,⟨⟨(R Z964 u81 81),(R (R Z5762 u36 36) u100 100),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2345,(R (R Z7542 u24 24) u88 88),Z2345,Z2345⟩,(R u63 Z3267 63),(R (R Z5003 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5187,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6031 u74 74),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2621 113),Z3661⟩,⟨⟨Z386,(R (R (R Z5376 u36 36) u86 86) u100 100),Z386,Z386⟩,⟨Z1938,Z6615,Z1938,Z1938⟩,(R u127 Z2846 127),(R (R Z4332 u36 36) u100 100)⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5663 u36 36) u100 100) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u44 Z2147 44),(R (R Z7108 u74 74) u92 92),(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R u63 Z3128 63),(R Z4917 u76 76)⟩,⟨⟨Z1025,(R (R Z5778 u36 36) u100 100),Z1025,Z1025⟩,⟨Z2369,(R Z7646 u92 92),Z2369,Z2369⟩,(R u127 Z3300 127),(R (R Z5021 u76 76) u102 102)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z5248 u36 36) u100 100),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1712,(R Z6134 u74 74),Z1712,Z1712⟩,Z2678,Z3756⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R Z5417 u86 86),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨Z2024,(R (R (R Z6734 u24 24) u74 74) u88 88),Z2024,Z2024⟩,Z2896,Z4688⟩,⟨⟨(R u15 Z760 15),(R (R Z5710 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u44 Z2191 44),(R (R Z7404 u24 24) u88 88),(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R Z3203 u30 30),(R (R (R (R Z4942 u36 36) u76 76) u86 86) u100 100)⟩,⟨⟨Z1168,(R Z5796 u102 102),Z1168,Z1168⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7852 u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3417,(R Z5043 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5134,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1401,Z5826,Z1401,Z1401⟩,(R u113 Z2525 113),Z3542⟩,⟨⟨Z275,Z5288,Z275,Z275⟩,⟨(R Z1815 u100 100),(R (R Z6374 u24 24) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u113 Z2738 113),Z3831⟩,⟨⟨Z582,Z5508,Z582,Z582⟩,⟨Z2065,(R (R Z6955 u24 24) u88 88),Z2065,Z2065⟩,(R Z2990 u26 26),(R (R Z4861 u36 36) u100 100)⟩,⟨⟨(R (R u82 (R Z913 u81 81) 82) u86 86),Z5749,(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨(R u44 Z2265 44),(R (R Z7523 u24 24) u88 88),(R u44 Z2265 44),(R u44 Z2265 44)⟩,(R u127 Z3252 127),(R Z4983 u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z5155 u36 36) u100 100),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u94 (R u90 Z1533 90) 94),Z5866,(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,(R u49 Z2547 49),Z3619⟩,⟨⟨(R u79 Z341 79),(R Z5351 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1925,(R Z6487 u92 92),Z1925,Z1925⟩,(R (R Z2803 u86 86) u102 102),Z3880⟩,⟨⟨(R Z694 u30 30),(R Z5623 u102 102),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2133,(R (R (R Z7054 u24 24) u74 74) u88 88),Z2133,Z2133⟩,Z3080,Z4891⟩,⟨⟨(R Z969 u81 81),(R (R Z5766 u36 36) u100 100),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2351,(R (R Z7549 u24 24) u88 88),Z2351,Z2351⟩,(R u63 Z3271 63),(R Z5009 u76 76)⟩⟩,⟨⟨⟨Z158,(R Z5197 u86 86),Z158,Z158⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z6047 u24 24) u88 88),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,(R u113 Z2632 113),Z3688⟩,⟨⟨Z397,(R (R (R Z5380 u36 36) u86 86) u100 100),Z397,Z397⟩,⟨Z1942,Z6639,Z1942,Z1942⟩,(R u127 Z2852 127),(R (R Z4564 u36 36) u100 100)⟩,⟨⟨(R u15 Z741 15),(R (R Z5670 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u44 Z2152 44),(R Z7146 u74 74),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R u127 Z3153 127),(R (R Z4921 u76 76) u86 86)⟩,⟨⟨(R (R Z1071 u81 81) u86 86),(R (R Z5782 u36 36) u100 100),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2378,(R Z7665 u92 92),Z2378,Z2378⟩,Z3320,(R (R Z5025 u76 76) u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5260,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1736 u36 36),(R Z6147 u74 74),(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2686,Z3762⟩,⟨⟨(R Z482 u26 26),Z5453,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z2029,(R (R Z6779 u24 24) u88 88),Z2029,Z2029⟩,Z2906,(R (R (R Z4741 u36 36) u76 76) u100 100)⟩,⟨⟨(R u15 Z764 15),(R (R Z5714 u36 36) u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2236 u108 108),(R Z7416 u89 89),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3217,(R (R Z4948 u76 76) u86 86)⟩,⟨⟨(R Z1180 u88 88),(R Z5807 u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,(R u127 (R u79 Z2443 79) 127),Z3456,(R Z5051 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5138 u36 36) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1411,Z5830,Z1411,Z1411⟩,(R u113 Z2530 113),Z3561⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z5303,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1874,(R (R Z6387 u24 24) u88 88),Z1874,Z1874⟩,(R u113 Z2745 113),Z3847⟩,⟨⟨(R u15 Z630 15),(R Z5599 u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z6972 u92 92),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,(R u127 Z3045 127),(R (R Z4866 u36 36) u100 100)⟩,⟨⟨Z940,(R (R (R Z5754 u36 36) u100 100) u102 102),Z940,Z940⟩,⟨Z2326,(R (R Z7529 u24 24) u88 88),Z2326,Z2326⟩,(R u127 Z3258 127),(R Z4990 u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5160 u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z5955,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,(R u113 (R u82 Z2571 82) 113),Z3635⟩,⟨⟨Z353,(R (R (R Z5363 u36 36) u86 86) u100 100),Z353,Z353⟩,⟨Z1930,Z6547,Z1930,Z1930⟩,(R u63 Z2814 63),Z4024⟩,⟨⟨(R u94 Z705 94),Z5634,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u44 Z2137 44),(R (R (R Z7085 u24 24) u74 74) u88 88),(R u44 Z2137 44),(R u44 Z2137 44)⟩,(R u44 Z3091 44),Z4899⟩,⟨⟨Z980,(R (R Z5770 u36 36) u100 100),Z980,Z980⟩,⟨Z2358,(R (R (R Z7556 u24 24) u88 88) u122 122),Z2358,Z2358⟩,(R u127 Z3291 127),(R (R (R Z5013 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5218,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6071,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2636 113),Z3726⟩,⟨⟨(R Z403 u88 88),(R (R Z5386 u86 86) u102 102),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1978,Z6667,Z1978,Z1978⟩,(R Z2881 u24 24),(R (R Z4580 u36 36) u100 100)⟩,⟨⟨(R u79 Z745 79),(R Z5679 u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2156,(R (R Z7310 u24 24) u88 88),Z2156,Z2156⟩,(R u127 Z3165 127),(R (R Z4928 u76 76) u102 102)⟩,⟨⟨Z1086,(R (R Z5786 u36 36) u100 100),Z1086,Z1086⟩,⟨Z2386,Z7733,Z2386,Z2386⟩,Z3357,(R Z5029 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5267,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1761 u100 100) u102 102),Z6279,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R Z2696 u100 100),Z3767⟩,⟨⟨(R u15 Z519 15),(R (R (R Z5464 u36 36) u100 100) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z2034,(R (R Z6797 u24 24) u88 88),Z2034,Z2034⟩,(R Z2910 u88 88),Z4762⟩,⟨⟨(R u15 Z768 15),(R Z5721 u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u44 Z2243 44),(R (R (R Z7494 u24 24) u88 88) u89 89),(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R Z3224 u122 122),(R Z4953 u76 76)⟩,⟨⟨(R Z1260 u26 26),(R Z5811 u102 102),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u44 Z2465 44),Z3467,(R (R Z5063 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5146,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1447,Z5837,Z1447,Z1447⟩,(R u113 Z2535 113),Z3595⟩,⟨⟨(R u15 Z308 15),Z5310,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1897,(R (R Z6395 u24 24) u88 88),Z1897,Z1897⟩,Z2768,Z3866⟩,⟨⟨(R u79 Z647 79),Z5606,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2104,Z6993,Z2104,Z2104⟩,(R u127 Z3056 127),(R Z4873 u102 102)⟩,⟨⟨Z950,(R (R (R Z5758 u36 36) u100 100) u102 102),Z950,Z950⟩,⟨Z2338,(R (R Z7536 u24 24) u88 88),Z2338,Z2338⟩,(R u127 Z3263 127),(R Z4998 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5170,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5983 u92 92),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,Z2594,Z3642⟩,⟨⟨(R Z377 u24 24),(R Z5372 u86 86),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1934,Z6563,Z1934,Z1934⟩,(R u127 Z2834 127),(R Z4108 u76 76)⟩,⟨⟨(R u94 Z717 94),Z5651,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z2143,(R (R (R Z7091 u24 24) u74 74) u88 88),Z2143,Z2143⟩,(R (R (R Z3121 u92 92) u108 108) u122 122),(R Z4909 u76 76)⟩,⟨⟨Z1006,(R (R Z5774 u36 36) u100 100),Z1006,Z1006⟩,⟨Z2365,(R (R (R Z7565 u24 24) u88 88) u122 122),Z2365,Z2365⟩,(R u127 Z3296 127),(R (R (R Z5017 u36 36) u76 76) u100 100)⟩⟩,⟨⟨⟨Z179,Z5243,Z179,Z179⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6095,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2668 u36 36),Z3742⟩,⟨⟨(R u1 Z414 1),(R Z5412 u86 86),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z2007,(R Z6706 u122 122),Z2007,Z2007⟩,(R Z2885 u24 24),Z4652⟩,⟨⟨(R u79 Z752 79),Z5703,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R (R Z2186 u74 74) u108 108) u122 122),(R (R (R Z7319 u24 24) u88 88) u122 122),(R (R (R Z2186 u74 74) u108 108) u122 122),(R (R (R Z2186 u74 74) u108 108) u122 122)⟩,(R Z3199 u30 30),(R Z4935 u76 76)⟩,⟨⟨Z1129,(R Z5790 u102 102),Z1129,Z1129⟩,⟨(R Z2399 u102 102),Z7766,(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3395,(R Z5034 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5272 u36 36) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1788 u36 36),(R (R (R Z6350 u24 24) u88 88) u89 89),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2700,Z3797⟩,⟨⟨(R u79 Z555 79),(R (R Z5470 u36 36) u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z2044,(R (R (R Z6805 u24 24) u88 88) u122 122),Z2044,Z2044⟩,(R u49 Z2921 49),Z4780⟩,⟨⟨(R u79 Z792 79),Z5727,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u44 Z2249 44),(R (R (R Z7503 u24 24) u88 88) u92 92),(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u63 Z3238 63),(R Z4962 u76 76)⟩,⟨⟨Z1366,(R Z5815 u102 102),Z1366,Z1366⟩,(R Z2502 u108 108),Z3505,(R Z5084 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18945 ok18945)
