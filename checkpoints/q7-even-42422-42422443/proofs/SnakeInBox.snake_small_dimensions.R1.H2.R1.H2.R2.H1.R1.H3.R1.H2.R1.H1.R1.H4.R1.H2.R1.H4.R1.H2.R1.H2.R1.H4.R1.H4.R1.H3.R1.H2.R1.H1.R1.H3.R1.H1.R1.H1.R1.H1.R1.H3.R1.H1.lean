import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s30292 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 8855220874082240544808) (lf 155655) (lf 155655)) (node (lf 57727649128485) (lf 1062954527366152242) (lf 57727649128485) (lf 57727649128485)) (node (lf 51132995624981) (lf 8117414150532183326740) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880247) (lf 9003002007648207601732) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624500363) (lf 123159530176596) (lf 13624500363) (lf 13624500363)) (node (lf 3288719401) (lf 1099005865245966440) (lf 3288719401) (lf 3288719401)) (node (lf 68725987057755) (lf 1044936275599491108) (lf 68725987057755) (lf 68725987057755)) (lf 141304224522429)) (node (node (lf 117108525670533) (lf 1004393985764278284) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120639543) (lf 7305793433487435923464) (lf 8120639543) (lf 8120639543)) (node (lf 6912794663) (lf 9002857878166480322602) (lf 6912794663) (lf 6912794663)) (lf 3490079)) (node (node (lf 8117414157133615939732) (lf 14965932068) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1035945575865442438) (lf 7231970430594467725324) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16040943823) (lf 6936804531906789441586) (lf 16040943823) (lf 16040943823)) (lf 3506553))) (node (node (node (lf 4630618117) (lf 136350717116456) (lf 4630618117) (lf 4630618117)) (node (lf 127554691580040) (lf 882810542942093372) (lf 127554691580040) (lf 127554691580040)) (node (lf 16443482325) (lf 9002956945263654748180) (lf 16443482325) (lf 16443482325)) (node (lf 136905775554745) (lf 9003074085033454960744) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5301985295) (lf 131955220676686) (lf 5301985295) (lf 5301985295)) (node (lf 133053390700723) (lf 6936642379230459625480) (lf 133053390700723) (lf 133053390700723)) (node (lf 123709890928797) (lf 1062957271447273508) (lf 123709890928797) (lf 123709890928797)) (lf 2105591)) (node (node (lf 963870385950048390) (lf 1062972117002059788) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 103916399583387) (lf 6567707499954620760076) (lf 103916399583387) (lf 103916399583387)) (node (lf 132506789404841) (lf 1098976173398310960) (lf 132506789404841) (lf 132506789404841)) (lf 3547567)) (node (node (lf 1564827) (lf 1004410480183771174) (lf 1564827) (lf 1564827)) (node (lf 1486246157188947978) (lf 9003056020057410568204) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 1153054011731837160) (lf 8117414170323392626744) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 8855193839290336739344))) (node (node (node (lf 11208302727) (lf 138550143057966) (lf 11208302727) (lf 11208302727)) (node (lf 7315267627) (lf 1062957277017636932) (lf 7315267627) (lf 7315267627)) (node (lf 14430134471) (lf 846770192460890148) (lf 14430134471) (lf 14430134471)) (lf 8389615675)) (node (node (lf 44533509398537) (lf 8265105228598277226574) (lf 44533509398537) (lf 44533509398537)) (node (lf 7852236857) (lf 1098953083654012936) (lf 7852236857) (lf 7852236857)) (node (lf 1827023) (lf 1062977062656868388) (lf 1827023) (lf 1827023)) (lf 8658067577)) (node (node (lf 14698111123) (lf 882810540257738772) (lf 14698111123) (lf 14698111123)) (node (lf 8389107771) (lf 1044912086343516172) (lf 8389107771) (lf 8389107771)) (node (lf 7181262891) (lf 990895278289027120) (lf 7181262891) (lf 7181262891)) (lf 3359063)) (node (node (lf 15100813469) (lf 1004423674591936554) (lf 15100813469) (lf 15100813469)) (node (lf 999912930287337614) (lf 765693303735009300) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16309182643) (lf 8707908139066776682552) (lf 16309182643) (lf 16309182643)) (lf 123154966773776))) (node (node (node (lf 79174032212100) (lf 131953878499386) (lf 79174032212100) (lf 79174032212100)) (node (lf 7315365901) (lf 1099000918181838922) (lf 7315365901) (lf 7315365901)) (node (lf 16644751572) (lf 120952453464100) (lf 16644751572) (lf 16644751572)) (lf 68727329235005)) (node (node (lf 5570453523) (lf 860288693024784392) (lf 5570453523) (lf 5570453523)) (node (lf 101717107859607) (lf 990866690986606600) (lf 101717107859607) (lf 101717107859607)) (node (lf 133056612319460) (lf 846770192460939306) (lf 133056612319460) (lf 133056612319460)) (lf 3350935)) (node (node (lf 121506572230805) (lf 122606686879780) (lf 121506572230805) (lf 121506572230805)) (node (lf 1564847) (lf 882782497342357516) (lf 1564847) (lf 1564847)) (node (lf 139104396091627) (lf 111056043720752) (lf 139104396091627) (lf 139104396091627)) (lf 3441003)) (node (node (lf 1035923583082487942) (lf 129755190755376) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12470512451469814947858) (lf 6936777493816350752788) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 9298276040563618513108) (lf 1062952873400860732) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 113260167282716)))) (node (node (node (node (lf 1138821) (lf 113260972589096) (lf 1138821) (lf 1138821)) (node (lf 31339370061833) (lf 1004406083345154104) (lf 31339370061833) (lf 31339370061833)) (node (lf 64327672045637) (lf 882786896194338836) (lf 64327672045637) (lf 64327672045637)) (node (lf 2039929) (lf 1062958370958999622) (lf 2039929) (lf 2039929))) (node (node (lf 9887580933094851559428) (lf 136353804124246) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 62125695688745) (lf 630578717038575624) (lf 62125695688745) (lf 62125695688745)) (node (lf 68725987057749) (lf 891816085010481188) (lf 68725987057749) (lf 68725987057749)) (lf 139104127525053)) (node (node (lf 116558232961156) (lf 860285394758287372) (lf 116558232961156) (lf 116558232961156)) (node (lf 136901614297257) (lf 891787498379329544) (lf 136901614297257) (lf 136901614297257)) (node (lf 15638257831) (lf 891806190077001770) (lf 15638257831) (lf 15638257831)) (lf 3424553)) (node (node (lf 270359) (lf 122610311200804) (lf 270359) (lf 270359)) (node (lf 7047094343) (lf 8117414146134136815628) (lf 7047094343) (lf 7047094343)) (node (lf 16040714415) (lf 8117414167024857743410) (lf 16040714415) (lf 16040714415)) (lf 3375485))) (node (node (node (lf 9463472261) (lf 8855419032465845207080) (lf 9463472261) (lf 9463472261)) (node (lf 3959808043) (lf 1004423675799896124) (lf 3959808043) (lf 3959808043)) (node (lf 16443416725) (lf 9003056024455457079316) (lf 16443416725) (lf 16443416725)) (lf 141303956283625)) (node (node (lf 13892722831) (lf 131955623329876) (lf 13892722831) (lf 13892722831)) (node (lf 4094107699) (lf 765686706262540296) (lf 4094107699) (lf 4094107699)) (node (lf 1008927827197329564) (lf 1062958370958917668) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 2056439)) (node (node (lf 1261038683465875464) (lf 122605478903828) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 138001260109995) (lf 8707529812508821061644) (lf 138001260109995) (lf 138001260109995)) (node (lf 136904835899561) (lf 909828284765110320) (lf 136904835899561) (lf 136904835899561)) (lf 3342661)) (node (node (lf 1826967) (lf 1098983323579875366) (lf 1826967) (lf 1826967)) (node (lf 119860593516682) (lf 801722100888141844) (lf 119860593516682) (lf 119860593516682)) (node (lf 140753663525096) (lf 7305793459875714990136) (lf 140753663525096) (lf 140753663525096)) (lf 9150404794865009737744))) (node (node (node (lf 11208417415) (lf 1490998) (lf 11208417415) (lf 11208417415)) (node (lf 4093992973) (lf 122608834707526) (lf 4093992973) (lf 4093992973)) (node (lf 14430036119) (lf 93463857414180) (lf 14430036119) (lf 14430036119)) (lf 16980599003)) (node (node (lf 82209907429036952849055752) (lf 14965792804) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4093943829) (lf 765686706665242632) (lf 4093943829) (lf 4093943829)) (node (lf 17248821469) (lf 91264834207782) (lf 17248821469) (lf 17248821469)) (lf 8658034785)) (node (node (lf 1286173) (lf 909832138022010900) (lf 1286173) (lf 1286173)) (node (lf 139100906021021) (lf 8560036924712169029644) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906726091) (lf 891820483057057840) (lf 15906726091) (lf 15906726091)) (lf 3539287)) (node (node (lf 1368103) (lf 1099000916034355242) (lf 1368103) (lf 1368103)) (node (lf 6510223439) (lf 801722100888240148) (lf 6510223439) (lf 6510223439)) (node (lf 68727597867093) (lf 882808886426894396) (lf 68727597867093) (lf 68727597867093)) (lf 92369446043676))) (node (node (node (lf 92368641532036) (lf 8043735281518988918842) (lf 92368641532036) (lf 92368641532036)) (node (lf 61026184060967) (lf 127558314950736) (lf 61026184060967) (lf 61026184060967)) (node (lf 67626206978131) (lf 828760191729549348) (lf 67626206978131) (lf 67626206978131)) (lf 114852675792886373586534460)) (node (node (lf 14161191059) (lf 891817738707189768) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418983) (lf 6789203534629336137736) (lf 135801968418983) (lf 135801968418983)) (node (lf 7047258149) (lf 990885382684278826) (lf 7047258149) (lf 7047258149)) (lf 3440913)) (node (node (lf 88521223348365) (lf 105015306240036) (lf 88521223348365) (lf 88521223348365)) (node (lf 14228693124) (lf 1044912086343614476) (lf 14228693124) (lf 14228693124)) (node (lf 131957302051044) (lf 129749620490288) (lf 131957302051044) (lf 131957302051044)) (lf 3441009)) (node (node (lf 26940786663461) (lf 1004406082942500914) (lf 26940786663461) (lf 26940786663461)) (node (lf 118211795902611) (lf 8560090972305744085012) (lf 118211795902611) (lf 118211795902611)) (node (lf 1135041812513980628) (lf 9003056046445689634876) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 123155772080156)))) (node (node (node (node (lf 1204363) (lf 131952670539816) (lf 1204363) (lf 1204363)) (node (lf 89464347826474012186542088) (lf 1004411580903374904) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 12544308438262509879316) (lf 891794095449096212) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13872528070710259515496) (lf 1062964968028782672) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 702640716170477700) (lf 131956428636256) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7583703057) (lf 6936606350433440595976) (lf 7583703057) (lf 7583703057)) (node (lf 12839492372788973043740) (lf 1044938474622779428) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 9445872513899808129212)) (node (node (lf 712727) (lf 882810539720867852) (lf 712727) (lf 712727)) (node (lf 136351858475176) (lf 1044909887320621064) (lf 136351858475176) (lf 136351858475176)) (node (lf 16577781927) (lf 1062942977796210730) (lf 16577781927) (lf 16577781927)) (lf 3359023)) (node (node (lf 86441664369572614215221262) (lf 129757338239012) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 5436383241) (lf 882782498147827724) (lf 5436383241) (lf 5436383241)) (node (lf 62129722695729) (lf 9002902918560800620594) (lf 62129722695729) (lf 62129722695729)) (lf 3359103))) (node (node (node (lf 13221601413) (lf 1425454) (lf 13221601413) (lf 13221601413)) (node (lf 102266259726474) (lf 891820491177246788) (lf 102266259726474) (lf 102266259726474)) (node (lf 134704470204565) (lf 828753594659684388) (lf 134704470204565) (lf 134704470204565)) (lf 136905641238713)) (node (node (lf 13892706439) (lf 123159932829786) (lf 13892706439) (lf 13892706439)) (node (lf 4094058533) (lf 846751500763168776) (lf 4094058533) (lf 4094058533)) (node (lf 1826911) (lf 120952453726244) (lf 1826911) (lf 1826911)) (lf 2023663)) (node (node (lf 3959660571) (lf 1004396185324437524) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029082) (lf 76969035464716) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1080992019110461608) (lf 1044936275599491120) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3440975)) (node (node (lf 1318945) (lf 860288695306485802) (lf 1318945) (lf 1318945)) (node (lf 1695823) (lf 891794094777729044) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 9002893914660080746552) (lf 16577896691) (lf 16577896691)) (lf 123154966773776))) (node (node (node (lf 1122313) (lf 119858981978166) (lf 1122313) (lf 1122313)) (node (lf 3288637453) (lf 1004423676470984774) (lf 3288637453) (lf 3288637453)) (node (lf 9076798001593970114710) (lf 97859890708516) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16846250203)) (node (node (lf 720655664502898824) (lf 1004384089891045384) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1499191) (lf 765686708812726280) (lf 1499191) (lf 1499191)) (node (lf 942187) (lf 7305739406784581795878) (lf 942187) (lf 942187)) (lf 17249050849)) (node (node (lf 51131384569877) (lf 1004418175557320724) (lf 51131384569877) (lf 51131384569877)) (node (lf 138551150198940) (lf 7231889365801174908940) (lf 138551150198940) (lf 138551150198940)) (node (lf 16846250187) (lf 1044942872669356080) (lf 16846250187) (lf 16846250187)) (lf 3408225)) (node (node (lf 127005338443943) (lf 107764957872176) (lf 127005338443943) (lf 127005338443943)) (node (lf 53331750412305) (lf 891794094777827348) (lf 53331750412305) (lf 53331750412305)) (node (lf 112434676557187077582389332) (lf 9002893916859104002108) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 102265050841116))) (node (node (node (lf 9597722763) (lf 1785946) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971431) (lf 1062972121699680338) (lf 131403384971431) (lf 131403384971431)) (node (lf 120410684874907) (lf 97861903990820) (lf 120410684874907) (lf 120410684874907)) (lf 139105067180253)) (node (node (lf 14161240211) (lf 1044957718224109576) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 828737103596027912) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443580645) (lf 6936804527508742930474) (lf 16443580645) (lf 16443580645)) (lf 3408153)) (node (node (lf 121506840682637) (lf 105015977410596) (lf 121506840682637) (lf 121506840682637)) (node (lf 1630279) (lf 9002812825677532119052) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 1062964968028782640) (lf 1957999) (lf 1957999)) (lf 3539313)) (node (node (lf 31339370061863) (lf 1004411580500721714) (lf 31339370061863) (lf 31339370061863)) (node (lf 1089990970954121427) (lf 7231952420594004721684) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 8121147479) (lf 8707755023276515573828) (lf 8121147479) (lf 8121147479)) (lf 8043708243428550230044)))) (node (node (node (node (lf 1409359877) (lf 116559507521576) (lf 1409359877) (lf 1409359877)) (node (lf 128104447402121) (lf 1062954527768805432) (lf 128104447402121) (lf 128104447402121)) (node (lf 16443416787) (lf 1044916484390387732) (lf 16443416787) (lf 16443416787)) (node (lf 13872528070710259417144) (lf 1099005860212703312) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 85771571798148) (lf 138555109113976) (lf 85771571798148) (lf 85771571798148)) (node (lf 102816619585683) (lf 666607514057605128) (lf 102816619585683) (lf 102816619585683)) (node (lf 139103053766869) (lf 107757508788260) (lf 139103053766869) (lf 139103053766869)) (lf 1007735)) (node (node (lf 14429642899) (lf 122604942393356) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550600218) (lf 9003074032256896827400) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8121098345) (lf 846774590507466800) (lf 8121098345) (lf 8121098345)) (lf 3359035)) (node (node (lf 1564833) (lf 1004400584578973734) (lf 1564833) (lf 1564833)) (node (lf 1663051) (lf 990868890010124300) (lf 1663051) (lf 1663051)) (node (lf 111225898279995991730552880) (lf 9003074055346641010738) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 85771570872336))) (node (node (node (lf 2617319431) (lf 136351119769646) (lf 2617319431) (lf 2617319431)) (node (lf 1053944579064422538) (lf 1004418178778546244) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 12618104422856248672326) (lf 1044926379994693668) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 17249018041)) (node (node (lf 44531361898509) (lf 136354475212896) (lf 44531361898509) (lf 44531361898509)) (node (lf 7852154917) (lf 945830694041714696) (lf 7852154917) (lf 7852154917)) (node (lf 778319) (lf 990907372917112868) (lf 778319) (lf 778319)) (lf 1958079)) (node (node (lf 10537361547) (lf 1004400583371014164) (lf 10537361547) (lf 10537361547)) (node (lf 499771) (lf 882782497342259212) (lf 499771) (lf 499771)) (node (lf 1925227) (lf 891816085010481200) (lf 1925227) (lf 1925227)) (lf 3227987)) (node (node (lf 270353) (lf 882810541734133802) (lf 270353) (lf 270353)) (node (lf 113813078204559) (lf 1044916484390027284) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 1044936275599687736) (lf 16577880275) (lf 16577880275)) (lf 113259361976336))) (node (node (node (lf 335881) (lf 138550679928886) (lf 335881) (lf 335881)) (node (lf 7315267597) (lf 1099000917913403462) (lf 7315267597) (lf 7315267597)) (node (lf 16711950549) (lf 108856349163556) (lf 16711950549) (lf 16711950549)) (lf 2072701)) (node (node (lf 87970662154376) (lf 860280996443275272) (lf 87970662154376) (lf 87970662154376)) (node (lf 93696104730989123407757334) (lf 846751500763267080) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990885) (lf 8560181054193896308774) (lf 1990885) (lf 1990885)) (lf 1157563659344281824)) (node (node (lf 85837127663781805736280076) (lf 1062972117538930708) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516151) (lf 8707628891700623392780) (lf 516151) (lf 516151)) (node (lf 1941613) (lf 990900775847247920) (lf 1941613) (lf 1941613)) (lf 3514795)) (node (node (lf 100617059360903) (lf 122609640030256) (lf 100617059360903) (lf 100617059360903)) (node (lf 7583965201) (lf 990873288056373268) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028069) (lf 8707755018878469062716) (lf 139104933028069) (lf 139104933028069)) (lf 123155772080156))) (node (node (node (lf 11476787339) (lf 2064508) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260774) (lf 1062972122370768988) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956933029609626) (lf 846777889042399268) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 141304224719069)) (node (node (lf 237589) (lf 860268902083624972) (lf 237589) (lf 237589)) (node (lf 1515577) (lf 7305757404690416893960) (lf 1515577) (lf 1515577)) (node (lf 16443547845) (lf 7305757423382114566186) (lf 16443547845) (lf 16443547845)) (lf 3391773)) (node (node (lf 121508719730837) (lf 108864469516324) (lf 121508719730837) (lf 121508719730837)) (node (lf 126458200178887) (lf 828739302619283468) (lf 126458200178887) (lf 126458200178887)) (node (lf 16175194347) (lf 1098999263142838320) (lf 16175194347) (lf 16175194347)) (lf 3408249)) (node (node (lf 57728185999399) (lf 1004418177570586674) (lf 57728185999399) (lf 57728185999399)) (node (lf 1089990970954113170) (lf 9002839851673342902292) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 16712130791) (lf 1098986069003206724) (lf 16712130791) (lf 16712130791)) (lf 8043744272225569259548))))) (node (node (node (node (node (lf 155659) (lf 100066832859176) (lf 155659) (lf 155659)) (node (lf 31338833158153) (lf 1098983324385181746) (lf 31338833158153) (lf 31338833158153)) (node (lf 64327135158341) (lf 8560136008302017871892) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781975) (lf 8707908145663846449220) (lf 16577781975) (lf 16577781975))) (node (node (lf 7453250302387237781643) (lf 131955623329876) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288719377) (lf 1099005867393450088) (lf 3288719377) (lf 3288719377)) (node (lf 53332555816989) (lf 1062950674377408548) (lf 53332555816989) (lf 53332555816989)) (lf 139104664527069)) (node (node (lf 85771907383428) (lf 860280996711710732) (lf 85771907383428) (lf 85771907383428)) (node (lf 466985) (lf 882780299124572168) (lf 466985) (lf 466985)) (node (lf 16040927463) (lf 7305793452179133595690) (lf 16040927463) (lf 16040927463)) (lf 3162407)) (node (node (lf 8117414157133615939724) (lf 115461539381284) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 5436399685) (lf 7305757406889440149516) (lf 5436399685) (lf 5436399685)) (node (lf 16040943791) (lf 828760193340211250) (lf 16040943791) (lf 16040943791)) (lf 3539321))) (node (node (node (lf 2483200005) (lf 138549740404776) (lf 2483200005) (lf 2483200005)) (node (lf 1044936279962468488) (lf 1004411581171810364) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 14832803989) (lf 8707854076080038838292) (lf 14832803989) (lf 14832803989)) (lf 16712130793)) (node (node (lf 9731956875) (lf 138552290541646) (lf 9731956875) (lf 9731956875)) (node (lf 133053122240658) (lf 8707529810309797806088) (lf 133053122240658) (lf 133053122240658)) (node (lf 139103322218653) (lf 1098986069003108388) (lf 139103322218653) (lf 139103322218653)) (lf 2105583)) (node (node (lf 3825377289) (lf 1098983321835044876) (lf 3825377289) (lf 3825377289)) (node (lf 138001394393259) (lf 6789068428839538032652) (lf 138001394393259) (lf 138001394393259)) (node (lf 136904835915945) (lf 846777889042399280) (lf 136904835915945) (lf 136904835915945)) (lf 3178821)) (node (node (lf 1826971) (lf 1004411579695415334) (lf 1826971) (lf 1826971)) (node (lf 129207314800843) (lf 9003074034455920082956) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507124990184) (lf 8560136028093227171896) (lf 132507124990184) (lf 132507124990184)) (lf 9150341744470226436112))) (node (node (node (lf 13355786375) (lf 7822347324439237607470) (lf 13355786375) (lf 13355786375)) (node (lf 4093992997) (lf 1098986074036666436) (lf 4093992997) (lf 4093992997)) (node (lf 16577650899) (lf 882798990016725028) (lf 16577650899) (lf 16577650899)) (lf 8255135803)) (node (node (lf 82209907356971112272592904) (lf 8265123246295321624660) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 3825508373) (lf 747672308155727880) (lf 3825508373) (lf 3825508373)) (node (lf 1843297) (lf 1099005860212703268) (lf 1843297) (lf 1843297)) (lf 8658067569)) (node (node (lf 12550627467) (lf 1004410478975811604) (lf 12550627467) (lf 12550627467)) (node (lf 499741) (lf 1062926485121433612) (lf 499741) (lf 499741)) (node (lf 109412288176133265261412394) (lf 1044938474622779440) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3424599)) (node (node (lf 15100813457) (lf 1044957720505810986) (lf 15100813457) (lf 15100813457)) (node (lf 1071978770998050958) (lf 6936741465019331723284) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 9224480056519836713138) (lf 9003056044246666379320) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 131951059927056))) (node (node (node (lf 756683911430455428) (lf 138550948364346) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11068316686594471133196) (lf 122609640030288) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 16644833494) (lf 127550328537124) (lf 16644833494) (lf 16644833494)) (lf 68726792364093)) (node (node (lf 10134659219) (lf 1004406080123928584) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669479) (lf 1044909887320358920) (lf 135802102669479) (lf 135802102669479)) (node (lf 1876069) (lf 882798990016774186) (lf 1876069) (lf 1876069)) (lf 3178765)) (node (node (lf 103914386186381) (lf 105014769303588) (lf 103914386186381) (lf 103914386186381)) (node (lf 1613893) (lf 891789696731316236) (lf 1613893) (lf 1613893)) (node (lf 139104396091621) (lf 115454224498736) (lf 139104396091621) (lf 139104396091621)) (lf 3244397)) (node (node (lf 1035927981128999046) (lf 134153237332016) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 12470512453668838203410) (lf 7231925398996240449556) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 1135043461982863588) (lf 1098981670956695612) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 116558702215196)))) (node (node (node (node (lf 1204357) (lf 116559507521576) (lf 1204357) (lf 1204357)) (node (lf 57728186064937) (lf 882810542673657912) (lf 57728186064937) (lf 57728186064937)) (node (lf 51132995510293) (lf 7748515297854340235284) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528440393833) (lf 1098987168514834502) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 86321394720907) (lf 123159932829786) (lf 86321394720907) (lf 86321394720907)) (node (lf 62125695688721) (lf 6272523563778688778248) (lf 62125695688721) (lf 62125695688721)) (node (lf 53332555767837) (lf 909830483788398628) (lf 53332555767837) (lf 53332555767837)) (lf 9445872513900345131228)) (node (node (lf 954848892909928580) (lf 1004400582834143244) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12416630952) (lf 8560181037701221892104) (lf 12416630952) (lf 12416630952)) (node (lf 16040911047) (lf 8560181056392919564330) (lf 16040911047) (lf 16040911047)) (lf 3457321)) (node (node (lf 270351) (lf 127556167467044) (lf 270351) (lf 270351)) (node (lf 5436399625) (lf 8560136003903971360780) (lf 5436399625) (lf 5436399625)) (node (lf 8855513644349823500462) (lf 8560136024794692288562) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3391869))) (node (node (node (lf 10000343173) (lf 8855446054063609479208) (lf 10000343173) (lf 10000343173)) (node (lf 102816082649227) (lf 1044957721713770556) (lf 102816082649227) (lf 102816082649227)) (node (lf 134705007206597) (lf 9003074038853966594068) (lf 134705007206597) (lf 134705007206597)) (lf 17249018101)) (node (node (lf 11745222795) (lf 138552693194836) (lf 11745222795) (lf 11745222795)) (node (lf 3825623077) (lf 74770012209160) (lf 3825623077) (lf 3825623077)) (node (lf 9298167940976811344028) (lf 1098987168514752548) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 2056431)) (node (node (lf 1261038684136980488) (lf 860278798225293332) (lf 1261038684136980488) (lf 1261038684136980488)) (node (lf 138001260109979) (lf 9002677717688710758412) (lf 138001260109979) (lf 138001260109979)) (node (lf 136905372803241) (lf 101160438923312) (lf 136905372803241) (lf 136905372803241)) (lf 3490121)) (node (node (lf 1564815) (lf 1099000915765919782) (lf 1564815) (lf 1564815)) (node (lf 128656686538890) (lf 828743699055018004) (lf 128656686538890) (lf 128656686538890)) (node (lf 7852679251) (lf 882806687403638840) (lf 7852679251) (lf 7852679251)) (lf 1179664))) (node (node (node (lf 13355901063) (lf 113261912113206) (lf 13355901063) (lf 13355901063)) (node (lf 7315365931) (lf 945864786217418822) (lf 7315365931) (lf 7315365931)) (node (lf 16577650839) (lf 1044928579017981988) (lf 16577650839) (lf 16577650839)) (lf 16980598971)) (node (node (lf 79724190736521) (lf 122609103093823) (lf 79724190736521) (lf 79724190736521)) (node (lf 7852236837) (lf 6936741458422261956616) (lf 7852236837) (lf 7852236837)) (node (lf 15101304993) (lf 1044926379994775590) (lf 15101304993) (lf 15101304993)) (lf 8657969249)) (node (node (lf 51129505521685) (lf 1004413777510744084) (lf 51129505521685) (lf 51129505521685)) (node (lf 12685099164) (lf 765688905688498188) (lf 12685099164) (lf 12685099164)) (node (lf 15906726059) (lf 107757508788272) (lf 15906726059) (lf 15906726059)) (lf 3244381)) (node (node (lf 10847144912192706764806) (lf 105015306240048) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 7583965263) (lf 828743699055116308) (lf 7583965263) (lf 7583965263)) (node (lf 8389599349) (lf 8117450201319434911804) (lf 8389599349) (lf 8389599349)) (lf 8855193845887406506012))) (node (node (node (lf 2885787659) (lf 1687630) (lf 2885787659) (lf 2885787659)) (node (lf 91277957943850287122169870) (lf 134153237332048) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 67626206978123) (lf 846774590507466788) (lf 67626206978123) (lf 67626206978123)) (lf 139105067245805)) (node (node (lf 12013723795) (lf 1004411577682149384) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418967) (lf 9002812823478508863496) (lf 135801968418967) (lf 135801968418967)) (node (lf 7852564549) (lf 1044928579018031146) (lf 7852564549) (lf 7852564549)) (lf 3457297)) (node (node (lf 103914654638229) (lf 122607492284452) (lf 103914654638229) (lf 103914654638229)) (node (lf 15302434948) (lf 1062926485121531916) (lf 15302434948) (lf 15302434948)) (node (lf 138554573168874) (lf 134148203872304) (lf 138554573168874) (lf 138554573168874)) (lf 3457393)) (node (node (lf 31338833174565) (lf 882810542271004722) (lf 31338833174565) (lf 31338833174565)) (node (lf 133605361361107) (lf 8707664924895688933396) (lf 133605361361107) (lf 133605361361107)) (node (lf 1135043461982748884) (lf 9003074060844199149628) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 131951865233436)))) (node (node (node (node (lf 80273610948740) (lf 136350717116456) (lf 80273610948740) (lf 80273610948740)) (node (lf 89464347826477860678582280) (lf 990896933730746424) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 12544308438262509764628) (lf 9002902902068126203924) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 113643749955258445950943288) (lf 1098993765584617552) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 79174300680324) (lf 136354475212896) (lf 79174300680324) (lf 79174300680324)) (node (lf 62125695639569) (lf 7748263089678137262088) (lf 62125695639569) (lf 62125695639569)) (node (lf 123709890978005) (lf 1062952873400696868) (lf 123709890978005) (lf 123709890978005)) (lf 9335178535360133824700)) (node (node (lf 5838659603) (lf 891817738975625228) (lf 5838659603) (lf 5838659603)) (node (lf 16644513960) (lf 1062924286098538504) (lf 16644513960) (lf 16644513960)) (node (lf 15503777959) (lf 8707908131370195288106) (lf 15503777959) (lf 15503777959)) (lf 3359031)) (node (node (lf 1319067) (lf 134153237332004) (lf 1319067) (lf 1319067)) (node (lf 7046995977) (lf 8707745985290935238668) (lf 7046995977) (lf 7046995977)) (node (lf 62129722499121) (lf 1062947375842721842) (lf 62129722499121) (lf 62129722499121)) (lf 3383707))) (node (node (node (lf 13221666949) (lf 116559910174766) (lf 13221666949) (lf 13221666949)) (node (lf 128655344124075) (lf 1004411581708681284) (lf 128655344124075) (lf 128655344124075)) (node (lf 9003002017000365523092) (lf 846767993437601828) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16712114361)) (node (node (lf 13892968591) (lf 131956025983066) (lf 13892968591) (lf 13892968591)) (node (lf 4094058517) (lf 882780298319003656) (lf 4094058517) (lf 4094058517)) (node (lf 794719) (lf 127550328799268) (lf 794719) (lf 794719)) (lf 2023647)) (node (node (lf 6107144219) (lf 105013292957716) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150619963546) (lf 801717702841630732) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1117020816129425576) (lf 1062950674377408560) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3457359)) (node (node (lf 270365) (lf 1004403883382341674) (lf 270365) (lf 270365)) (node (lf 44535523139655) (lf 81369229459476) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846332147) (lf 891813886658396216) (lf 16846332147) (lf 16846332147)) (lf 131951059927056))) (node (node (node (lf 73735) (lf 123157516910646) (lf 73735) (lf 73735)) (node (lf 7315267621) (lf 1044943978019749958) (lf 7315267621) (lf 7315267621)) (node (lf 15101255893) (lf 101158828245028) (lf 15101255893) (lf 15101255893)) (lf 16846250171)) (node (node (lf 79724123619464) (lf 105012487553032) (lf 79724123619464) (lf 79724123619464)) (node (lf 31339772796967) (lf 8560054936911655288840) (lf 31339772796967) (lf 31339772796967)) (node (lf 1594336947366314084) (lf 828753596270444582) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 17249018097)) (node (node (lf 51131384569869) (lf 1004423673115541524) (lf 51131384569869) (lf 51131384569869)) (node (lf 138551150198940) (lf 7305676342096147333132) (lf 138551150198940) (lf 138551150198940)) (node (lf 16846250155) (lf 1062957271447273520) (lf 16846250155) (lf 16846250155)) (lf 3440993)) (node (node (lf 100616656707719) (lf 108864469516336) (lf 100616656707719) (lf 100616656707719)) (node (lf 62127843434513) (lf 909808493555744788) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104933028083) (lf 891816085681651772) (lf 139104933028083) (lf 139104933028083)) (lf 1277980))) (node (node (node (lf 10403029131) (lf 1835104) (lf 10403029131) (lf 10403029131)) (node (lf 131403384971407) (lf 1099000918718709842) (lf 131403384971407) (lf 131403384971407)) (node (lf 9224371956933029675210) (lf 1044932977064558628) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 139105067180221)) (node (node (lf 14161436819) (lf 1062954524547579912) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925142) (lf 8560117987306438590472) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15638241477) (lf 8707691958588081111082) (lf 15638241477) (lf 15638241477)) (lf 3424537)) (node (node (lf 121508719763613) (lf 122608163455012) (lf 121508719763613) (lf 121508719763613)) (node (lf 5839118407) (lf 6936804511016068513804) (lf 5839118407) (lf 5839118407)) (node (lf 7584211023) (lf 1098993765584617520) (lf 7584211023) (lf 7584211023)) (lf 3277173)) (node (node (lf 26940786663433) (lf 909832140035276850) (lf 26940786663433) (lf 26940786663433)) (node (lf 981902380739747986) (lf 828743700665794580) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 8121147447) (lf 9002902928456405270596) (lf 8121147447) (lf 8121147447)) (lf 8265069172313467502620)))) (node (node (node (node (lf 2483101701) (lf 119858042454056) (lf 2483101701) (lf 2483101701)) (node (lf 128105521160329) (lf 1062972119954849848) (lf 128105521160329) (lf 128105521160329)) (node (lf 14295916693) (lf 1062930883168305172) (lf 14295916693) (lf 14295916693)) (node (lf 13872528070710125199416) (lf 1099008059235991632) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1171471) (lf 116562057658446) (lf 1171471) (lf 1171471)) (node (lf 133603213631667) (lf 6272559592575707807752) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733455517) (lf 945863679390810148) (lf 121510733455517) (lf 121510733455517)) (lf 974959)) (node (node (lf 12282159239) (lf 1004418175020449804) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648939) (lf 666609713080860684) (lf 103916399648939) (lf 103916399648939)) (node (lf 7584161833) (lf 882803388063301680) (lf 7584161833) (lf 7584161833)) (lf 3440955)) (node (node (lf 1826977) (lf 860288695038050342) (lf 1826977) (lf 1826977)) (node (lf 58829979639883) (lf 1044912086343876620) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192107241) (lf 7231970454783723536440) (lf 132507192107241) (lf 132507192107241)) (lf 92368640737296))) (node (node (node (lf 4765048839) (lf 138550143057966) (lf 4765048839) (lf 4765048839)) (node (lf 3288686629) (lf 1004423676336767044) (lf 3288686629) (lf 3288686629)) (node (lf 12617996332616565440534) (lf 1062940778772611108) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 16712016057)) (node (node (lf 26939175837705) (lf 138553498501216) (lf 26939175837705) (lf 26939175837705)) (node (lf 7852154901) (lf 990866690986508296) (lf 7852154901) (lf 7852154901)) (node (lf 1843423) (lf 1044950569250865188) (lf 1843423) (lf 1843423)) (lf 1827007)) (node (node (lf 12550643867) (lf 1004403881905946644) (lf 12550643867) (lf 12550643867)) (node (lf 4094124061) (lf 891789696731217932) (lf 4094124061) (lf 4094124061)) (node (lf 7315742795) (lf 909830483788398640) (lf 7315742795) (lf 7315742795)) (lf 3277139)) (node (node (lf 794657) (lf 1004410480452206634) (lf 794657) (lf 794657)) (node (lf 131405532717199) (lf 1062930883167944724) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880243) (lf 1062950674377605176) (lf 16577880243) (lf 16577880243)) (lf 116557896908816))) (node (node (node (lf 92918464454791) (lf 8043708257722201391158) (lf 92918464454791) (lf 92918464454791)) (node (lf 4093943821) (lf 122609103142986) (lf 4093943821) (lf 4093943821)) (node (lf 136354475983060) (lf 111055640854564) (lf 136354475983060) (lf 136354475983060)) (lf 70926889558109)) (node (node (lf 1204243) (lf 1004396184519131144) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 882780298319101960) (lf 101717107957927) (lf 101717107957927)) (node (lf 1925351) (lf 1044926379995037734) (lf 1925351) (lf 1925351)) (lf 3195139)) (node (node (lf 85837127663781805736230924) (lf 1098983322371915796) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516143) (lf 9002776796880513089548) (lf 516143) (lf 516143)) (node (lf 8389501035) (lf 1044943972181000240) (lf 8389501035) (lf 8389501035)) (lf 3162467)) (node (node (lf 127005875364007) (lf 122610311200816) (lf 127005875364007) (lf 127005875364007)) (node (lf 62128917192721) (lf 1044916484390125588) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104933028053) (lf 9002902924058358759484) (lf 139104933028053) (lf 139104933028053)) (lf 131951865233436))) (node (node (node (lf 13624270987) (lf 123159127523406) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260750) (lf 1098999268176199772) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956382669815962) (lf 882806686598234148) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 141304224719037)) (node (node (lf 5704491029) (lf 1004384090159480844) (lf 5704491029) (lf 5704491029)) (node (lf 466999) (lf 846751502105542664) (lf 466999) (lf 466999)) (node (lf 1099008067021611204) (lf 846770193803214890) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3440925)) (node (node (lf 121508719730829) (lf 122608834625572) (lf 121508719730829) (lf 121508719730829)) (node (lf 117661570228358) (lf 8117396131735627300876) (lf 117661570228358) (lf 117661570228358)) (node (lf 16175194343) (lf 1062977062656868400) (lf 16175194343) (lf 16175194343)) (lf 3424633)) (node (node (lf 57727112241161) (lf 990896933328093234) (lf 57727112241161) (lf 57727112241161)) (node (lf 1744981) (lf 7231970434992514236436) (lf 1744981) (lf 1744981)) (node (lf 16712130775) (lf 8117513256112264724548) (lf 16712130775) (lf 16712130775)) (lf 8855446047466539712540))))) (node (node (node (node (node (lf 1161938600137375748) (lf 8855256902879259574312) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 57728185999397) (lf 1099000916571226162) (lf 57728185999397) (lf 57728185999397)) (node (lf 46734814781461) (lf 8707709960891962720276) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781943) (lf 9003056050843736145988) (lf 16577781943) (lf 16577781943))) (node (node (lf 1155085) (lf 136353669906516) (lf 1155085) (lf 1155085)) (node (lf 7583703087) (lf 1099008064269221996) (lf 7583703087) (lf 7583703087)) (node (lf 51133398294557) (lf 1098979471933243428) (lf 51133398294557) (lf 51133398294557)) (lf 139104664527037)) (node (node (lf 954848892909928580) (lf 105012756086796) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 991289) (lf 8560172030501967134728) (lf 991289) (lf 991289)) (node (lf 16577798375) (lf 882798990822244394) (lf 16577798375) (lf 16577798375)) (lf 3211559)) (node (node (lf 8117414155484147122316) (lf 122609640030244) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7047012421) (lf 7453331359479384997900) (lf 7047012421) (lf 7047012421)) (node (lf 16040911055) (lf 9002839868166017318962) (lf 16040911055) (lf 16040911055)) (lf 3187075))) (node (node (node (lf 4630683653) (lf 8265069178910537269288) (lf 4630683653) (lf 4630683653)) (node (lf 127555698237576) (lf 1004413780195098684) (lf 127555698237576) (lf 127555698237576)) (node (lf 16443416773) (lf 9003001981259928535060) (lf 16443416773) (lf 16443416773)) (lf 136905775456441)) (node (node (lf 9731956871) (lf 119860995244116) (lf 9731956871) (lf 9731956871)) (node (lf 133053390676114) (lf 9002677715489687502856) (lf 133053390676114) (lf 133053390676114)) (node (lf 139103053717661) (lf 108857020432420) (lf 139103053717661) (lf 139103053717661)) (lf 2105567)) (node (node (lf 1261025489326342152) (lf 1099000914021089292) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 138001394393243) (lf 6936642381429482881036) (lf 138001394393243) (lf 138001394393243)) (node (lf 136905372803301) (lf 882806686598234160) (lf 136905372803301) (lf 136905372803301)) (lf 3227973)) (node (node (lf 1237135) (lf 1004413778718703654) (lf 1237135) (lf 1237135)) (node (lf 129206509461643) (lf 765693303332306964) (lf 129206509461643) (lf 129206509461643)) (node (lf 140753663541484) (lf 8707709980683172020280) (lf 140753663541484) (lf 140753663541484)) (lf 95667175669776))) (node (node (node (lf 11208351879) (lf 7896161322331974303790) (lf 11208351879) (lf 11208351879)) (node (lf 2885984269) (lf 1099000917779185732) (lf 2885984269) (lf 2885984269)) (node (lf 14430134423) (lf 891806189405683748) (lf 14430134423) (lf 14430134423)) (lf 16980599027)) (node (node (lf 82209907429028706310520840) (lf 122604942254092) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 7852204069) (lf 6789149491433807593480) (lf 7852204069) (lf 7852204069)) (node (lf 12987084341976450695200) (lf 1099008059235991588) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 8658067553)) (node (node (lf 14698111115) (lf 891817739512496148) (lf 14698111115) (lf 14698111115)) (node (lf 1024061) (lf 1098955282677268492) (lf 1024061) (lf 1024061)) (node (lf 16040960235) (lf 1062952873400696880) (lf 16040960235) (lf 16040960235)) (lf 3473751)) (node (node (lf 123156108116112) (lf 1062972119015325738) (lf 123156108116112) (lf 123156108116112)) (node (lf 1071978770998018190) (lf 8707628896098669903892) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2007157) (lf 9003074058645175894072) (lf 2007157) (lf 2007157)) (lf 138548129792016))) (node (node (node (lf 92368171745412) (lf 119859250413626) (lf 92368171745412) (lf 92368171745412)) (node (lf 26941189349415) (lf 122610311200848) (lf 26941189349415) (lf 26941189349415)) (node (lf 16644833492) (lf 129749620228132) (lf 16644833492) (lf 16644833492)) (lf 114852675792889672658288700)) (node (node (lf 10403094675) (lf 882810539452432392) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669463) (lf 1062924286098276360) (lf 135802102669463) (lf 135802102669463)) (node (lf 7852597349) (lf 891806189405732906) (lf 7852597349) (lf 7852597349)) (lf 3326221)) (node (node (lf 121506572230797) (lf 122606955348004) (lf 121506572230797) (lf 121506572230797)) (node (lf 1459221260487139332) (lf 76971183046668) (lf 1459221260487139332) (lf 1459221260487139332)) (node (lf 1135039063399416036) (lf 120952453726256) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3285391)) (node (node (lf 1035927981531652230) (lf 1004403883919212594) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410953392339) (lf 7305712375291212873748) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135043461982863572) (lf 9003002003250161090620) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 117658213859356)))) (node (node (node (node (lf 1138823) (lf 117659019165736) (lf 1138823) (lf 1138823)) (node (lf 57727649128457) (lf 1004410481391730744) (lf 57727649128457) (lf 57727649128457)) (node (lf 64327672045589) (lf 8117450179329202356244) (lf 64327672045589) (lf 64327672045589)) (node (lf 70926621122665) (lf 8707908146763358076998) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 86321394720901) (lf 131956025983066) (lf 86321394720901) (lf 86321394720901)) (node (lf 3288670225) (lf 630578717843881992) (lf 3288670225) (lf 3288670225)) (node (lf 68725987057693) (lf 103359462211620) (lf 68725987057693) (lf 68725987057693)) (lf 9445872513900345131196)) (node (node (lf 116558702747780) (lf 1004403881369075724) (lf 116558702747780) (lf 116558702747780)) (node (lf 136351858475176) (lf 8707754990291166740488) (lf 136351858475176) (lf 136351858475176)) (node (lf 16040911015) (lf 8707755008982864412714) (lf 16040911015) (lf 16040911015)) (lf 3506473)) (node (node (lf 221207) (lf 127558314950692) (lf 221207) (lf 221207)) (node (lf 7047012361) (lf 8707709956493916209164) (lf 7047012361) (lf 7047012361)) (node (lf 1974385) (lf 9002857882564526833714) (lf 1974385) (lf 1974385)) (lf 3416479))) (node (node (node (lf 13221568645) (lf 9150666016837537234984) (lf 13221568645) (lf 13221568645)) (node (lf 129205167055019) (lf 1062954528037240892) (lf 129205167055019) (lf 129205167055019)) (node (lf 121510330671253) (lf 765703198936973348) (lf 121510330671253) (lf 121510330671253)) (lf 141303956283577)) (node (node (lf 13892706443) (lf 119861129461846) (lf 13892706443) (lf 13892706443)) (node (lf 3825623061) (lf 801715503818375176) (lf 3825623061) (lf 3825623061)) (node (lf 1135030266232520860) (lf 1062960569982205988) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 2056415)) (node (node (lf 1261038684136964104) (lf 1004393986301149204) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 7010609527555859234970) (lf 747674506507878412) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1117024664621465828) (lf 945857082320945200) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3162443)) (node (node (lf 1826959) (lf 105014769352746) (lf 1826959) (lf 1826959)) (node (lf 128657491845258) (lf 846758097832935444) (lf 128657491845258) (lf 128657491845258)) (node (lf 7852679219) (lf 7748515317645549535288) (lf 7852679219) (lf 7852679219)) (lf 113259361976336))) (node (node (node (lf 13356032135) (lf 116560447045686) (lf 13356032135) (lf 13356032135)) (node (lf 7315218445) (lf 1004418178912763974) (lf 7315218445) (lf 7315218445)) (node (lf 135804116164807) (lf 1062942977795899428) (lf 135804116164807) (lf 135804116164807)) (lf 16846315739)) (node (node (lf 88520417976457) (lf 127558314950719) (lf 88520417976457) (lf 88520417976457)) (node (lf 7852236821) (lf 7231889363602151653384) (lf 7852236821) (lf 7852236821)) (node (lf 1153045214564941984) (lf 1098969576328527910) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 17249050873)) (node (node (lf 33537050976269) (lf 105013293219860) (lf 33537050976269) (lf 33537050976269)) (node (lf 16912982202) (lf 6789167508031340363788) (lf 16912982202) (lf 16912982202)) (node (lf 16040943819) (lf 945863679390810160) (lf 16040943819) (lf 16040943819)) (lf 3277149)) (node (node (lf 100617059377319) (lf 105015708942384) (lf 100617059377319) (lf 100617059377319)) (node (lf 5436465169) (lf 846758097833033748) (lf 5436465169) (lf 5436465169)) (node (lf 8121131093) (lf 8560172059089269456956) (lf 8121131093) (lf 8121131093)) (lf 95667980976156))) (node (node (node (lf 5033271307) (lf 1736788) (lf 5033271307) (lf 5033271307)) (node (lf 91277957943850287122137102) (lf 1044950575089516626) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 138003542139091) (lf 882803388063301668) (lf 138003542139091) (lf 138003542139091)) (lf 139105067245789)) (node (node (lf 14161207443) (lf 1004413776705437704) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 6936804508817045258248) (lf 135801968320663) (lf 135801968320663)) (node (lf 6778560549) (lf 1062942977795948586) (lf 6778560549) (lf 6778560549)) (lf 3522833)) (node (node (lf 121506840682645) (lf 105015708942372) (lf 121506840682645) (lf 121506840682645)) (node (lf 125358554259588) (lf 1098955282677366796) (lf 125358554259588) (lf 125358554259588)) (node (lf 138554371817700) (lf 990907372917112880) (lf 138554371817700) (lf 138554371817700)) (lf 3482023)) (node (node (lf 22542605918217) (lf 1004410480989077554) (lf 22542605918217) (lf 22542605918217)) (node (lf 133604958691475) (lf 9002812830075578630164) (lf 133604958691475) (lf 133604958691475)) (node (lf 2023543) (lf 891820483728162884) (lf 2023543) (lf 2023543)) (lf 138548935098396)))) (node (node (node (node (lf 1089541) (lf 138549740404776) (lf 1089541) (lf 1089541)) (node (lf 101716168335497) (lf 1044940129259290680) (lf 101716168335497) (lf 101716168335497)) (node (lf 14832804051) (lf 945837291111841812) (lf 14832804051) (lf 14832804051)) (node (lf 13872528070710259515448) (lf 1098999263142838352) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 85771571798154) (lf 138553498501216) (lf 85771571798154) (lf 85771571798154)) (node (lf 1466419) (lf 8117197971152999383048) (lf 1466419) (lf 1466419)) (node (lf 139103322218715) (lf 1098981670956531748) (lf 139103322218715) (lf 139103322218715)) (lf 9445872510601273245884)) (node (node (lf 5838921751) (lf 1004411577950584844) (lf 5838921751) (lf 5838921751)) (node (lf 67624059232299) (lf 8560280116893024223240) (lf 67624059232299) (lf 67624059232299)) (node (lf 9076870068535266164902) (lf 9003074050948594499626) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424567)) (node (node (lf 1319063) (lf 134155384815652) (lf 1319063) (lf 1319063)) (node (lf 7047094281) (lf 891789697402585100) (lf 7047094281) (lf 7047094281)) (node (lf 62129454063665) (lf 1098976173398556722) (lf 62129454063665) (lf 62129454063665)) (lf 3441023))) (node (node (node (lf 882786900221427845) (lf 123156980039726) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 128654538793098) (lf 1004413780731969604) (lf 128654538793098) (lf 128654538793098)) (node (lf 1761367) (lf 882796790993436708) (lf 1761367) (lf 1761367)) (lf 17249018089)) (node (node (lf 7600842263877932630150) (lf 138553095848026) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7852236851) (lf 891787497707962376) (lf 7852236851) (lf 7852236851)) (node (lf 778331) (lf 129749620490276) (lf 778331) (lf 778331)) (lf 2023615)) (node (node (lf 6107389979) (lf 122605479002132) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 828739301008506892) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1117024664621465768) (lf 1098979471933243440) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3490127)) (node (node (lf 2214830097) (lf 860290894329774122) (lf 2214830097) (lf 2214830097)) (node (lf 100949364644900102929432590) (lf 945837291111481364) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662547) (lf 8560181064089500958776) (lf 16443662547) (lf 16443662547)) (lf 136349106503696))) (node (node (node (lf 139273) (lf 131953610063926) (lf 139273) (lf 139273)) (node (lf 4094042125) (lf 1044957722384859206) (lf 4094042125) (lf 4094042125)) (node (lf 16711868629) (lf 103358119936036) (lf 16711868629) (lf 16711868629)) (lf 16846119099)) (node (node (lf 87970662170764) (lf 122604673597448) (lf 87970662170764) (lf 87970662170764)) (node (lf 93694038668630720082395158) (lf 8707628889501600137224) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1892581) (lf 8560118003799113007142) (lf 1892581) (lf 1892581)) (lf 17249018081)) (node (node (lf 85837127537679366701088780) (lf 1044957719029415956) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16912982172) (lf 765688907835981836) (lf 16912982172) (lf 16912982172)) (node (lf 15772246187) (lf 1098986069003108400) (lf 15772246187) (lf 15772246187)) (lf 3473761)) (node (node (lf 127005875314855) (lf 122608834625584) (lf 127005875314855) (lf 127005875314855)) (node (lf 7584096337) (lf 81369229557780) (lf 7584096337) (lf 7584096337)) (node (lf 136905641320661) (lf 8117459208518689669180) (lf 136905641320661) (lf 136905641320661)) (lf 116558702215196))) (node (node (node (lf 11476770955) (lf 1966192) (lf 11476770955) (lf 11476770955)) (node (lf 131403384938639) (lf 1044956072647655516) (lf 131403384938639) (lf 131403384938639)) (node (lf 8191345281055680184474) (lf 1062947375842476068) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 139105067049149)) (node (node (lf 7748434236364146507923) (lf 1098983321566609416) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 8707691939896383438856) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16443613413) (lf 9002839863767970807850) (lf 16443613413) (lf 16443613413)) (lf 3490073)) (node (node (lf 103914386137229) (lf 107764957872164) (lf 103914386137229) (lf 103914386137229)) (node (lf 127008023109831) (lf 7231952416195958210572) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584210991) (lf 1044956066809086000) (lf 7584210991) (lf 7584210991)) (lf 3252619)) (node (node (lf 57727649128487) (lf 1004413779524010034) (lf 57727649128487) (lf 57727649128487)) (node (lf 1089988771796639890) (lf 7748461254658811691028) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 7986667575) (lf 1044942872669454404) (lf 7986667575) (lf 7986667575)) (lf 8855364982673246896156)))) (node (node (node (node (lf 1409392645) (lf 123156577386536) (lf 1409392645) (lf 1409392645)) (node (lf 101166412513416) (lf 1098983324787834936) (lf 101166412513416) (lf 101166412513416)) (node (lf 134704470319253) (lf 1098959680724140052) (lf 134704470319253) (lf 134704470319253)) (node (lf 136905775554793) (lf 9003002015344788996178) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3154255887) (lf 119860592590926) (lf 3154255887) (lf 3154255887)) (node (lf 133603213598867) (lf 666607514862911496) (lf 133603213598867) (lf 133603213598867)) (node (lf 139103053766813) (lf 990899676335603748) (lf 139103053766813) (lf 139103053766813)) (lf 115457138689183988937637950)) (node (node (lf 14429642887) (lf 1004423672578670604) (lf 14429642887) (lf 14429642887)) (node (lf 103916399648923) (lf 6272559594774731063308) (lf 103916399648923) (lf 103916399648923)) (node (lf 8121032745) (lf 97861903990832) (lf 8121032745) (lf 8121032745)) (lf 3506491)) (node (node (lf 1269911) (lf 1004403883113906214) (lf 1269911) (lf 1269911)) (node (lf 1486237360290619402) (lf 1062926485121794060) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 141303419347177) (lf 7305757431078695960632) (lf 141303419347177) (lf 141303419347177)) (lf 7600815242275805528080))) (node (node (node (lf 9597689991) (lf 119858445107246) (lf 9597689991) (lf 9597689991)) (node (lf 4094042155) (lf 1044942878508122180) (lf 4094042155) (lf 4094042155)) (node (lf 12618104422856248672278) (lf 93461709930532) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9445854497302812360888)) (node (node (lf 44531361882121) (lf 136355548954736) (lf 44531361882121) (lf 44531361882121)) (node (lf 4094107685) (lf 1044909887320260616) (lf 4094107685) (lf 4094107685)) (node (lf 1827035) (lf 1044956066809085988) (lf 1827035) (lf 1827035)) (lf 9445859000902036996286)) (node (node (lf 14698127515) (lf 860290892853379092) (lf 14698127515) (lf 14698127515)) (node (lf 8389107771) (lf 76971182948364) (lf 8389107771) (lf 8389107771)) (node (lf 7315742763) (lf 103359462211632) (lf 7315742763) (lf 7315742763)) (lf 3342675)) (node (node (lf 6509830161) (lf 1004413778987139114) (lf 6509830161) (lf 6509830161)) (node (lf 131405532684431) (lf 1098959680723779604) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846315731) (lf 1098979471933440056) (lf 16846315731) (lf 16846315731)) (lf 117657408552976))) (node (node (node (lf 92918464454789) (lf 1523770) (lf 92918464454789) (lf 92918464454789)) (node (lf 7315365925) (lf 1004418179181199434) (lf 7315365925) (lf 7315365925)) (node (lf 15034138836) (lf 5369102372) (lf 15034138836) (lf 15034138836)) (lf 68727329366109)) (node (node (lf 5570207763) (lf 860285394489851912) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957911) (lf 891787497708060680) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990887) (lf 9003074048749571244070) (lf 1990887) (lf 1990887)) (lf 3260675)) (node (node (lf 86322065875085) (lf 1099000914557960212) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564859) (lf 828739301008605196) (lf 1564859) (lf 1564859)) (node (lf 8389533805) (lf 1062958370958917680) (lf 8389533805) (lf 8389533805)) (lf 3228003)) (node (node (lf 819750800968704134) (lf 127556167467056) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 1728595) (lf 1062930883168043028) (lf 1728595) (lf 1728595)) (node (lf 136905641205973) (lf 8707773033276978577468) (lf 136905641205973) (lf 136905641205973)) (lf 136349911810076))) (node (node (node (lf 11476885643) (lf 131955220676686) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176664227982) (lf 1099000919389798492) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1810525) (lf 891813885987192868) (lf 1810525) (lf 1810525)) (lf 141304224653533)) (node (node (lf 696341) (lf 105012755988492) (lf 696341) (lf 696341)) (node (lf 8120639543) (lf 8560136001704948105224) (lf 8120639543) (lf 8120639543)) (node (lf 7047274567) (lf 8560136020396645777450) (lf 7047274567) (lf 7047274567)) (lf 3490077)) (node (node (lf 6936696433977169445004) (lf 111063492804644) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 126457663250566) (lf 8560117989505461846028) (lf 126457663250566) (lf 126457663250566)) (node (lf 16175194319) (lf 1099005860212703280) (lf 16175194319) (lf 16175194319)) (lf 3449251)) (node (node (lf 31339370061861) (lf 1044940128856637490) (lf 31339370061861) (lf 31339370061861)) (node (lf 51132995625029) (lf 7305757411287486660628) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712130743) (lf 9002956971651933814852) (lf 16712130743) (lf 16712130743)) (lf 95668786282536))))) (node (node (node (node (node (lf 1106053) (lf 1376296) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 860290895269298232) (lf 57727112224777) (lf 57727112224777)) (node (lf 64327135158293) (lf 9002857866071852417044) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577650871) (lf 1044943972181082182) (lf 16577650871) (lf 16577650871))) (node (node (lf 1946296333) (lf 138552693194836) (lf 1946296333) (lf 1946296333)) (node (lf 26941189333009) (lf 5460866824533992112136) (lf 26941189333009) (lf 26941189333009)) (node (lf 68725718605853) (lf 882808885621522468) (lf 68725718605853) (lf 68725718605853)) (lf 139104664395965)) (node (node (lf 116558702747794) (lf 122604942131212) (lf 116558702747794) (lf 116558702747794)) (node (lf 8120639529) (lf 8707745983091911983112) (lf 8120639529) (lf 8120639529)) (node (lf 15638257863) (lf 8560172049193664806954) (lf 15638257863) (lf 15638257863)) (lf 3326247)) (node (node (lf 8117414157133615890572) (lf 120959097602084) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4765294601) (lf 846753701128798220) (lf 4765294601) (lf 4765294601)) (node (lf 16040911023) (lf 846774591849726002) (lf 16040911023) (lf 16040911023)) (lf 3219847))) (node (node (node (lf 4630814725) (lf 8855364989270316662824) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 1004418178241675324) (lf 1400875) (lf 1400875)) (node (lf 14295802005) (lf 8707908119275567382548) (lf 14295802005) (lf 14295802005)) (lf 16712130745)) (node (node (lf 11745239183) (lf 123159530176596) (lf 11745239183) (lf 11745239183)) (node (lf 1089973376620322962) (lf 747672307484622856) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1135030266232520916) (lf 1044943972181000228) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 2105535)) (node (node (lf 1261038684136980500) (lf 105013292859412) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 102816351084699) (lf 8559955859918876213260) (lf 102816351084699) (lf 102816351084699)) (node (lf 132506789388457) (lf 891813885987192880) (lf 132506789388457) (lf 132506789388457)) (lf 3260741)) (node (node (lf 1564823) (lf 1004418176765280294) (lf 1564823) (lf 1564823)) (node (lf 128657491869899) (lf 81367081975828) (lf 128657491869899) (lf 128657491869899)) (node (lf 140753663541480) (lf 9002857885863061717048) (lf 140753663541480) (lf 140753663541480)) (lf 100065222246416))) (node (node (node (lf 13355835527) (lf 8043735274921919152174) (lf 13355835527) (lf 13355835527)) (node (lf 7315218469) (lf 1004413780866187334) (lf 7315218469) (lf 7315218469)) (node (lf 16577650887) (lf 909820588183601188) (lf 16577650887) (lf 16577650887)) (lf 16980599019)) (node (node (lf 82209907429036952849072136) (lf 122605479125012) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 7852204053) (lf 8560036922513145774088) (lf 7852204053) (lf 7852204053)) (node (lf 12987084341976450596896) (lf 828753594659766310) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 8658034801)) (node (node (lf 14698373275) (lf 1004411578487455764) (lf 14698373275) (lf 14698373275)) (node (lf 8389107741) (lf 6936723446222775697420) (lf 8389107741) (lf 8389107741)) (node (lf 16846266603) (lf 1098981670956531760) (lf 16846266603) (lf 16846266603)) (lf 3490135)) (node (node (lf 335909) (lf 1098983323848310826) (lf 335909) (lf 335909)) (node (lf 8781650092016033906830) (lf 9002776801278559600660) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867123) (lf 7305793462074738245692) (lf 68727597867123) (lf 68727597867123)) (lf 92369446043676))) (node (node (node (lf 92368641532038) (lf 138550948364346) (lf 92368641532038) (lf 92368641532038)) (node (lf 26941189316623) (lf 127556167467088) (lf 26941189316623) (lf 26941189316623)) (node (lf 51133398278219) (lf 134148203610148) (lf 51133398278219) (lf 51133398278219)) (lf 114852675792889672121417788)) (node (node (lf 12013707411) (lf 1004410478170505224) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 1098953083654111240) (lf 100617327796375) (lf 100617327796375)) (node (lf 7047258181) (lf 93463857463338) (lf 7047258181) (lf 7047258181)) (lf 3375377)) (node (node (lf 121508719730843) (lf 12818186276) (lf 121508719730843) (lf 121508719730843)) (node (lf 15302557893) (lf 990868890009862156) (lf 15302557893) (lf 15302557893)) (node (lf 1135039063399416036) (lf 127550328799280) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3375473)) (node (node (lf 1384489) (lf 860290894866645042) (lf 1384489) (lf 1384489)) (node (lf 133605092925651) (lf 801722102901522452) (lf 133605092925651) (lf 133605092925651)) (node (lf 1117027414004498644) (lf 8707908141265799938108) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 119857237147676)))) (node (node (node (node (lf 1204359) (lf 123156577386536) (lf 1204359) (lf 1204359)) (node (lf 57728185999369) (lf 891817741928415288) (lf 57728185999369) (lf 57728185999369)) (node (lf 64327135043605) (lf 9002893894868871446548) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077753) (lf 9003056051943247773766) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 702640716170477700) (lf 136354072559706) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7583703081) (lf 6789032397843495747592) (lf 7583703081) (lf 7583703081)) (node (lf 12839366271999406669852) (lf 990895278289027108) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9445872513900345000124)) (node (node (lf 450583) (lf 1004406080392364044) (lf 450583) (lf 450583)) (node (lf 16644513974) (lf 990866690986868744) (lf 16644513974) (lf 16644513974)) (node (lf 16577781959) (lf 1044928579018293290) (lf 16577781959) (lf 16577781959)) (lf 3375405)) (node (node (lf 188431) (lf 129755190755364) (lf 188431) (lf 188431)) (node (lf 7047094341) (lf 9002857861673805905932) (lf 7047094341) (lf 7047094341)) (node (lf 62129722695761) (lf 9002893911361545863218) (lf 62129722695761) (lf 62129722695761)) (lf 3441021))) (node (node (node (lf 10000375941) (lf 100067235512366) (lf 10000375941) (lf 10000375941)) (node (lf 129205167022219) (lf 1099000917242314812) (lf 129205167022219) (lf 129205167022219)) (node (lf 134705007206549) (lf 91262686642212) (lf 134705007206549) (lf 134705007206549)) (lf 16712114409)) (node (node (lf 11745222791) (lf 123159664394326) (lf 11745222791) (lf 11745222791)) (node (lf 7852204083) (lf 828737101985251336) (lf 7852204083) (lf 7852204083)) (node (lf 1135028616763703452) (lf 115454224498724) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 2056383)) (node (node (lf 1269787) (lf 860280997248581652) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029098) (lf 765688905285795852) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9150666052579048063144) (lf 990893079265738800) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3359055)) (node (node (lf 8191210140627507527822) (lf 860285396771553322) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1053962173398212746) (lf 882786895388770324) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7718199347) (lf 8560172056890246201400) (lf 7718199347) (lf 7718199347)) (lf 116557896908816))) (node (node (node (lf 7305658333200028598407) (lf 117659958689846) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4094042149) (lf 990900782491205702) (lf 4094042149) (lf 4094042149)) (node (lf 135804116066455) (lf 1098971775351734308) (lf 135804116066455) (lf 135804116066455)) (lf 16846315707)) (node (node (lf 720655664502898824) (lf 860268901815189512) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7852040213) (lf 7305676339897124077576) (lf 7852040213) (lf 7852040213)) (node (lf 876647) (lf 7231952430489609371686) (lf 876647) (lf 876647)) (lf 17249050865)) (node (node (lf 51129237020685) (lf 122605479264276) (lf 51129237020685) (lf 51129237020685)) (node (lf 138551150198940) (lf 6936741460621285212172) (lf 138551150198940) (lf 138551150198940)) (node (lf 16040943787) (lf 990899676335603760) (lf 16040943787) (lf 16040943787)) (lf 3375457)) (node (node (lf 96218610196615) (lf 105015977410608) (lf 96218610196615) (lf 96218610196615)) (node (lf 62128917192783) (lf 882786895388868628) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389566549) (lf 8707746011679214305340) (lf 8389566549) (lf 8389566549)) (lf 102265050841116))) (node (node (node (lf 5033517067) (lf 1753174) (lf 5033517067) (lf 5033517067)) (node (lf 96218744414351) (lf 1044957723190165586) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510733373595) (lf 891810587452260388) (lf 121510733373595) (lf 121510733373595)) (lf 139105067245757)) (node (node (lf 12013756563) (lf 1004418174752014344) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 7231952413996934955016) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15906709733) (lf 1098971775351783466) (lf 15906709733) (lf 15906709733)) (lf 3375385)) (node (node (lf 103914654638221) (lf 122607894986788) (lf 103914654638221) (lf 103914654638221)) (node (lf 125358554259588) (lf 6936777489418304241676) (lf 125358554259588) (lf 125358554259588)) (node (lf 138554573168868) (lf 1044950569250865200) (lf 138554573168868) (lf 138554573168868)) (lf 3506545)) (node (node (lf 57727112241189) (lf 891817741525762098) (lf 57727112241189) (lf 57727112241189)) (node (lf 133605092909203) (lf 6936804515414115024916) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147495) (lf 8560181070686570725444) (lf 8121147495) (lf 8121147495)) (lf 7896134290838605381660)))) (node (node (node (node (lf 872488965) (lf 113260972589096) (lf 872488965) (lf 872488965)) (node (lf 128105521160359) (lf 1044957721445335096) (lf 128105521160359) (lf 128105521160359)) (node (lf 14295916741) (lf 990873288056635412) (lf 14295916741) (lf 14295916741)) (node (lf 13872496543863466164280) (lf 1062977062656868432) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 85771370446980) (lf 136355548954736) (lf 85771370446980) (lf 85771370446980)) (node (lf 3959873587) (lf 8707493781512778776584) (lf 3959873587) (lf 3959873587)) (node (lf 123709890977949) (lf 891820483057057828) (lf 123709890977949) (lf 123709890977949)) (lf 1056887)) (node (node (lf 12282159251) (lf 1004413776973873164) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665754) (lf 8707908112678497615880) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1908841) (lf 828760191729549360) (lf 1908841) (lf 1908841)) (lf 3506487)) (node (node (lf 1319055) (lf 860285396503117862) (lf 1319055) (lf 1319055)) (node (lf 1477237857080344584) (lf 8707754992490189996044) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 111225898279995991999184976) (lf 9003056040948131495986) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3506559))) (node (node (node (lf 1105927) (lf 131953073193006) (lf 1105927) (lf 1105927)) (node (lf 128655344099466) (lf 122608700489796) (lf 128655344099466) (lf 128655344099466)) (node (lf 65426781003847) (lf 91264834125860) (lf 65426781003847) (lf 65426781003847)) (lf 141303956185273)) (node (node (lf 1187857) (lf 131956428636256) (lf 1187857) (lf 1187857)) (node (lf 3422855189) (lf 74772159692808) (lf 3422855189) (lf 3422855189)) (node (lf 778327) (lf 134148203872292) (lf 778327) (lf 778327)) (lf 1958111)) (node (node (lf 10537361555) (lf 860285395295158292) (lf 10537361555) (lf 10537361555)) (node (lf 1548349) (lf 846753699786424332) (lf 1548349) (lf 1548349)) (node (lf 1117024664621449384) (lf 882808885621522480) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3162451)) (node (node (lf 6509830173) (lf 1004406082405629994) (lf 6509830173) (lf 6509830173)) (node (lf 131405532717255) (lf 990873288056274964) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 8707755016679445807160) (lf 16443662515) (lf 16443662515)) (lf 138548129792016))) (node (node (node (lf 2751602697) (lf 136351656640566) (lf 2751602697) (lf 2751602697)) (node (lf 7315365937) (lf 1098987173548294214) (lf 7315365937) (lf 7315365937)) (node (lf 16711950551) (lf 107756703318052) (lf 16711950551) (lf 16711950551)) (lf 9298289549712696230074)) (node (node (lf 87970662170760) (lf 1004393985495842824) (lf 87970662170760) (lf 87970662170760)) (node (lf 93696104730989123407855638) (lf 828737101985349640) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925349) (lf 8560172046994641551398) (lf 1925349) (lf 1925349)) (lf 17248952545)) (node (node (lf 85837127663781805736280084) (lf 1062954525352886292) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516155) (lf 8560054939110678544396) (lf 516155) (lf 516155)) (node (lf 9224444023324234301610) (lf 108857020432432) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490145)) (node (node (lf 127004935774343) (lf 12818448432) (lf 127004935774343) (lf 127004935774343)) (node (lf 6510223377) (lf 945837291111579668) (lf 6510223377) (lf 6510223377)) (node (lf 139104664576213) (lf 8560181066288524214332) (lf 139104664576213) (lf 139104664576213)) (lf 119857237147676))) (node (node (node (lf 13624254603) (lf 2031736) (lf 13624254603) (lf 13624254603)) (node (lf 855780147877691534) (lf 1044957723861254236) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9224371956933029675162) (lf 1098976173398310948) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224719085)) (node (node (lf 1220629) (lf 1099000913752653832) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 7231970428395444469768) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15906676933) (lf 7231970447087142141994) (lf 15906676933) (lf 15906676933)) (lf 3522841)) (node (node (lf 121506572181645) (lf 122608700391460) (lf 121506572181645) (lf 121506572181645)) (node (lf 118211393151111) (lf 7305739392490930634764) (lf 118211393151111) (lf 118211393151111)) (node (lf 7449731119) (lf 1062970465587003440) (lf 7449731119) (lf 7449731119)) (lf 3375481)) (node (node (lf 31338833174537) (lf 105015306485810) (lf 31338833174537) (lf 31338833174537)) (node (lf 1089990970819895442) (lf 8117396136133673811988) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 16712130803) (lf 1062957271447371844) (lf 16712130803) (lf 16712130803)) (lf 8855392004271011168284)))) (node (node (node (node (lf 2483134469) (lf 131952670539816) (lf 2483134469) (lf 2483134469)) (node (lf 127555698237606) (lf 1099000916973879352) (lf 127555698237606) (lf 127555698237606)) (node (lf 14832804037) (lf 8117513229723985657876) (lf 14832804037) (lf 14832804037)) (node (lf 16712130805) (lf 9003074078436385194076) (lf 16712130805) (lf 16712130805))) (node (node (lf 5301739535) (lf 123159127523406) (lf 5301739535) (lf 5301739535)) (node (lf 102266796662930) (lf 6567707497755597504520) (lf 102266796662930) (lf 102266796662930)) (node (lf 139103322218709) (lf 1044942872669356068) (lf 139103322218709) (lf 139103322218709)) (lf 2105595)) (node (node (lf 14429905047) (lf 1044957718492545036) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393267) (lf 666609713886167052) (lf 138001394393267) (lf 138001394393267)) (node (lf 136905372803303) (lf 990889780730806320) (lf 136905372803303) (lf 136905372803303)) (lf 3350935)) (node (node (lf 1269903) (lf 1004406082137194534) (lf 1269903) (lf 1269903)) (node (lf 1486246156383641610) (lf 8707908114877520871436) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 1153054011731837160) (lf 846777890384609336) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 8264898028930557345808))) (node (node (node (lf 10134560903) (lf 136351119769646) (lf 10134560903) (lf 10134560903)) (node (lf 3288686605) (lf 1044957722250641476) (lf 3288686605) (lf 3288686605)) (node (lf 12618104422856248573974) (lf 828755793682972708) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 8389615707)) (node (node (lf 44533509398541) (lf 138554572243056) (lf 44533509398541) (lf 44533509398541)) (node (lf 4094107669) (lf 1062924286098178056) (lf 4094107669) (lf 4094107669)) (node (lf 1827031) (lf 1062970465587003428) (lf 1827031) (lf 1827031)) (lf 2105473)) (node (node (lf 12550627475) (lf 1004406080929234964) (lf 12550627475) (lf 12550627475)) (node (lf 4094124061) (lf 990868890009763852) (lf 4094124061) (lf 4094124061)) (node (lf 7449960523) (lf 945859281344233520) (lf 7449960523) (lf 7449960523)) (lf 3424597)) (node (node (lf 10805813393) (lf 1004418177033715754) (lf 10805813393) (lf 10805813393)) (node (lf 1071978770998051014) (lf 747678905225494548) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846315699) (lf 9002956965054864048184) (lf 16846315699) (lf 16846315699)) (lf 119856431841296))) (node (node (node (lf 756683911430455428) (lf 116560715481146) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 7315169293) (lf 1044957722653294666) (lf 7315169293) (lf 7315169293)) (node (lf 136354475983060) (lf 115454224236580) (lf 136354475983060) (lf 136354475983060)) (lf 68727329366077)) (node (node (lf 5570256915) (lf 1004400582565707784) (lf 5570256915) (lf 5570256915)) (node (lf 135802102669491) (lf 74772159791112) (lf 135802102669491) (lf 135802102669491)) (node (lf 1990891) (lf 828755793683021866) (lf 1990891) (lf 1990891)) (lf 3285391)) (node (node (lf 103914386186389) (lf 105014500835364) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564855) (lf 846753699786522636) (lf 1564855) (lf 1564855)) (node (lf 13429788193594314408036) (lf 1098987168514752560) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3342691)) (node (node (lf 1035927981531660455) (lf 127558314950704) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12470512453668972429395) (lf 1098959680723877908) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 139104664461525) (lf 1044938474622943292) (lf 139104664461525) (lf 139104664461525)) (lf 138548935098396))) (node (node (node (lf 13624369291) (lf 136353267253326) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 1062977070374420584) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332555817045) (lf 101160438923300) (lf 53332555817045) (lf 53332555817045)) (lf 141304224653501)) (node (node (lf 117108525670547) (lf 122604942032908) (lf 117108525670547) (lf 117108525670547)) (node (lf 3825655849) (lf 8707709954294892953608) (lf 3825655849) (lf 3825655849)) (node (lf 7047274535) (lf 8707709972986590625834) (lf 7047274535) (lf 7047274535)) (lf 3359007)) (node (node (lf 8117288054694580748428) (lf 122609103093796) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 126458200121478) (lf 8707691942095406694412) (lf 126458200121478) (lf 126458200121478)) (node (lf 16175194287) (lf 1099008059235991600) (lf 16175194287) (lf 16175194287)) (lf 3473785)) (node (node (lf 26940786647049) (lf 1044957721042681906) (lf 26940786647049) (lf 26940786647049)) (node (lf 64327672045651) (lf 846758099175309332) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880279) (lf 8560280149878373056580) (lf 16577880279) (lf 16577880279)) (lf 7822203205952626606120))))))
set_option maxRecDepth 524288 in
private def p30292 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b6a37fc7850e6d1a763cb869c8dbb1e5434e45438ec2150a269c75d09a51b6e3ad84d283231c040c844b78dfe0642002c6dd000910b636d800486af00cc216836c86330d5c18c4439896e10e221ec4b7087910ee25b843a887f12dc21f43b589720ed2798c4b30989326e1ae8c9a821b12f40864cb986ba32e2762c4f31d893ae62898eb89d7b170475e431786ae0c5a753c4bd1d4d39ce1b08e729e5f00c41b54e5b89e6396a734c35d1cd1394e24e8e529cbf00cc72f427986c209e213fc36104fd0f1e26083c688e712f423943c189820f021dfc4c1077d0f1626083c485e30d7c17842f586be0bd217bc35f05ed0cd61ae8334865f0d74197432d86ba0cb2228c4bf08a10bbe1af82ee85e70d7c179447b897a11ea23bc4bd08ed11d625e847488f312f423c44cd89761332740c35f1d013cb60188e5c886300cc2184f2b89e2178a794c57f0b4d3c9e06b804503c13c960938f238ea61bce3be86f284f707740f1850d04f53c86074810a8e131df438447478eb21d1a38ac77d0e293c7e02281ae9e3b15fc2d04f1b8846041a78cc5110a1218f21b7c4f706dd3c5e2b0856309c109d635e8275035d3c56026851307013c4e3258645054d3c4605780ab00253c3e146828f0f653c36324849d0d1d3c2e1b080a71ce537ee2038dfa993b13bc2994c9b8c960cba5dacbb519362ebc2008c9c898f12cc2634f09805a0db2783c5090a653c162bd857909c11dee3be877a9e070c1c70ec301100538066128e01080a3872780c6a10d521a2a77fcd5517be10146b94efd8aaa1382198c35d06613bee40982ff10ad3be607483f69def3bb47784ef5897e12ec22f4ef3854e004c115814306653bc602081e29ddf12f425f83f09ddb144428686bc9dd7095c1308b309973192c1984bb599722ed41fe8bb69973102c2028cb89d431b3c7504ee980560192773c50706f93b9628481de9dc70274136475f89a6072c370875e86670d741994ee186ba192c1994edf8276060a76ec555010208da13ec36104f93b6e76d8b59169e09045c64b599c4a08f45ac4edb96962d7c1258b6a9db3161c2c184e09daf3b5c56b80bd16b93b5e05f80c1151d3b5645988bf090222da769c35d0b6616dc19a4ed18c660c4a767c4f50d0a178a766c6870842179232bc4db09ba195a765c4d709b2195a727c5131c9d3b2627785091d610f0e25d80a907853b1e05380d49d8b13bc6504ec398ae164c64c4ec19d621b3435e4637898212fc1c0462583863ab206cc6250c6e1af2069c0d9032e034a144c2890f493afe27085d30ac93af607983f885af0d6416b4ebb808e02cc1c04eb985b6393a75bc07707513ad625f856f002604dc0d747118f261c42759c7510df31e3437c4eb18c8e3abe32284e09d5b029c06b40998a9a162a04ac09500120262755c0770755398e26080b31cc53aa603b83ac9d4f19341f584768eaf1d643ab4ea5805e399c00943178c8604d418b4ea386ba194c750c5790d793a7e25e835d0caa1af274ec03306d53a6e2e080f30545061e2d884e10bf2179a0c2c1850326061a74cc2ff10913a5e09f80129d2b15fc2d24e938c961af2748c17b012d3a3e367868a9d1b1d043c986ee9d1713541be44af82f212ba744c08f02ba05a40d74e87807e00f40038e831d0b0c840d747638eea1d8a741c16f019a023a740c607023e0bca396c72d0f0a1c8a012c4eb004a103c1b24e7f8b3a166c35e4e7d8c3a18a435e4e7b8c3239e637a87590f0139de2be85a49ceb065c0ca827d0d620bd2739c57f04f91dde1ac810f0be60b6430c87130f261dda086c64908ed041e086800b020d2a5e739825304a22a5a739ca8904b22afa034c075011d019e034800700cd39c62968e6f8c4618d435e4e6d8a12085c170804903c516a673381028b47168c35185a89cd7155404083aa9cd3194c1974e6781ca038c0d74e6589e613dc6604e638b120f0a730c36104f51a562608589078d1a4e349869f0d291e4602580128e0f13041e146e18dc21c1a3b3c69d0b321e443c987668e771e1439646df8dbe1cea72fc42706d11e1e29d839e8e0b1e1c382443189f210c272ec4f306d510c6218836c84ef0d8413b4e5b884e0db272ccb3909e62d02381c7850e05395e3aa86eb8eda1baa2b7c119023a004a2b5c56f09ae15aa72ac11b022e004a729c649027a11da728c5a509de169a727c04d03c5393607382a28bd7016c02e80128bcb17ac26c85e49c970c1417d88569c93391c5a5825f19d9391e129825104762d62722cb3118ca093461e4e43998a319c12c8b449c83097c1298b6c90bf0ce442f4dc18b2a164c6e04e3f81ce38f62db82a29c7706540ce81829c7304e409e83ac9c6f065c0cf81829c670b6c1874d8589ba0a6c0f24d819b0a38cc6c04b6f96de2cdc15c8b8e9c6738cc64a82ab1b1936166c282c105520af463b4e2f9c5e0b0415e8c669c6b1a9c34f813b066138ce15782c518d536066c28d809c63039c0094d859b0a0ad41658c689b0b32141588d849c5f314c1658d349b0331e46c082b91b4d38b671685930b1e350a716cd450b2a379a713ce271c570f54714c3cb113d389e45b83d70f85008e0228049035d0076018836e803700bc08540198032007400b801b1635007600c8a99003e2a1a00cc019003a008c5444e2584c2095c1258b4a9c47092c12b825d1879) (ReplayFast.packedGroup 6 0x6840bf8a4f149612e44a2c4670fcd244e1b9838d113a29b42338a74834f069c1b347bd87661ee20d3c0511256417c0d381ab03321ad420b84511e5e015406787bc8973244c4a2814f149d064625c80a1032125264a4897d056e27ca830c6af0342105c20f8476a0bf0d7c1b0905d8a2601340f2505b89b600340f250598a923aa282bc00d01214156220837ea0a71104828c04306fd413e27c8366a09b1a240bd8350885713e4215504b883e0dba820c031208141262da85e0885710ac00e504786ba0d7c07985c1054d41162a48564a08713cc8124e5b8066396a820c4ef06d540fe44b903d8602215281dc7b5050620e281cc35d06c240b24afc35d06c23dc2495c92b12bd40de0ba834a935316dc150499b885e05dc083499780220422495c92b132e0aac4cd82b9206626a281ac4f10bcd40ce1af90318c660c3a817c177003540b603a8230a0571104814c50706fd409e27c84251e1124ae1ae835f05423eec2db892b059e26a2812c02d06d5408e342834ca0430c2c31e41dd86be0d8402081dca03f13741be901d87de114280dc6d30a5616822ddc5bf0b7540665f98dbd059e31fa80bc4f91e5d405636b901383861332808c5d70bbe3b62807c5f1022210fa3c8c1af01da1e42806c1470caa11da805c0a3014a004a804c60505ed10f608885f108791c6e38a871aa00f35ec58b81ff198140161018c62a007400c8028c8103fe34c2802c20d040e314a801cad715e608045574ea580ea3a92759c075012d184e2f983010c251fd61ea83c90fe906de0db813309063acc7984131836e04c2078c30101e14006180810f05b317cc16c4fff9ffe097c12c8c629fff2da41298b409ffb3ff45ae825316693ff612f825918a53fee5bf825119053fe66608d7b04a22e7a7fbc55d0cd13fd608f84509fe706ec09540f1821e3fa2076c0f101da06ba7f8c02d00c93fbe12c8cbe9fdb060c76f8139046d3fae004800d00c93fa63648f6983763da27f3c007001a025a7f2c5270b453f8e1ae813b035d3f8624b84cc9fbf04ec1994fdd8d3e193c3298e5109c13e3e02a8f8e9f1b36147c64fdb839a09fa378c2350b021bc27ecc58901660f127ebc24512cd3f5662a8b5f048a33827d9c1151f653f4e0b58e669fa301d47e7c54b04693e2611a807900ea03527afc5b709c11bf61a48f888c870f5445e4537827632e20acc5b70bcd04c6098864309060c6437e81588a6b14d426a8536818f06f47af80c69f1700a404741b5836a03e402a8f8b02593f167e28141053d3f3627a85e29f9700e40e54fc98d5611da7dbc5891f6d3f1e02a812a9f8b3a6c7e282a08df7154c11b46678c7e199a0adc6fb02b53f162df84769f8700ac03042ef822e0bba7e0c277045639527dfcb5900c13ef614c8f10826f04dc07f817e862f0a5c18b4fbb81ce0a7a7dcc3f908653ede059827c9f6b063c0634fb38bea0b5a7d8ce631dba3b8a7b7c00f02051c767b787308dfb1bf438e4faf805e023a7d5c1cd04f209dc3588faa9f5b073413e8fab834a0bd2771c0b31dc53dce0e08f729f5300c41b74fa79cce04227bec35d1ef93e960158b5900253e8e0cf80d69f4300b41b446f18aaa1c1a0aac1b301f604b437881549f3f039c0844f9d89ae137c2f34f9b9ad2097462e4f478da23d1a7ccc1d90532004a7cbc137027217aa7cac08d1d693e4e09b813900253e4609f81ae9f1f043c0954f8d85ce0a8a744c51b00ae3a227c5cf61018d3e2609d8ee09f0f04dc07f81809e47131c791812c9f0b10a40844f8381d2106c0844f81845233827bfc5ff0d793df632783310b7716ec35e426b8aee09aa7bdc04300c13de62a982389eef194c1994f758d560cca7b9c6d709993dc62a5823296ab09445aa4f6f8e8610fa7b6c055018d3dae0de80551ed3131c791812a9ecf0bd47254f6580620da27b1c27704fa160c11b4f618de61ba27afce57098d3d7672a82f49eb7195423d4f5986e617d408a843e9eaf2cf45aa823b16c93d5626c82a29ea7029406b46fb8df61bcc0934f5183863d3e05480d69e9b01040f04f4b8a1207827a4c4f706cd3d1e0e084a309993d1609e84789e87144c1bf4f41828e195423c4f3f814e3982759ceb302b13cf60538eea9e7713c42994f3980ee025a79bc64908f13cd62b9837307691bc637c86f09e6715b478e4f0396b2018a77dc7570edd1e563ca80c69dd715fc7304ee38b123982136c57704d93afe28385329d4313cc1b34e89818e1e542cc4e878dbe1c9a741c74d0ea139d60fd8c6296b300f401f81ae8f2f13bc29747958dda1dc23c9c57d0789017e006805e8b3f15f42cf478d813e031a3c5c48d1e611e162018bce8efb15fc13c477781e61704152427586c209d23bac02f1d111dce27a8ebe8edb0034743476b84aa2d62262c6c909891d9618087768ec3191c750475d84ba3baa3acc35b1dc51cd67818efa85130a4c1444721833239d21acc0291d0509ae1ad826a85b30d6416c426d86b609b216ac35905a91bde39086f68ddb1c8437641918eb2064237ec7590df91cae3ac87348e3f1d6439546f58eb21bd2372c71f0dc91d6e3b6876a8e671db4399470b8eda1c2a39fc77d0e7d1d0e3be87428e9b1e343c544b78f2612da3a0c7930e811cbe3c9872e8e331e4c38c47138f261c4a3a5c7650ee51cde3b2874c8e031dd43a546db8f0a)) (q (ReplayFast.packedGroup 6 0x152c2b449878c0613824c1c549075525b611a896989b6078221ac555075907ee018802d00660d8c27c84f709e607ec00580fd086a25a23c3c4650ebe1b4c35e475f88ca17ec22e470585722faa0fdc00b12da07ec21ac4350e0a2ca458d8b2b09b20b2c15c8b251642091c39e8b1c8e0b1c141ca8c1a8e7b0c6c1524705872a097c5d946e186920a9221acaa315322a9454384d905720b2c54f8aa1054a0c6c1268a9a83f7136400580070e0a07ec1678abf15120b3455882bb155a0a9418d824d155107ee26c84e30ebe07ec16782bb072a31c21f0c06d0f0d07ee16783e109b20b347aa82a503f6083c4c182db20050f8626a82cf0b56037426c82cd058e0a8c15286e10e7a0f8421a837f071a3224654831b049a3112370c2d10dc2261c4c182db190631e4126831b187d260e61d824d18660c6c616475f8b561d7c4c1498b85b6078a4c3c4ff1f951d7e16782cd058e0a8c1528b43166e2cd416882db06362cb459784ff03f600e429e875e93070aec1678b328e0b13640058705168a260c15b8b7093072d145d182c9054a2e3c18d824716b51c1606e84d9002a002c4c18cc51632081c1618dc5056e366416482a3054a37ac16882db0636337468a84ff007201ac0e5842d8e0a10b24c1c98304be2b024c1c25f072a32da4bec2db054525b64b4896d1c42330c12f8ba092db002c4b682cf198125b626c896d059e39624b6c2cf05760b346398c91054a0c6c1268c4a92d3309c5dc825f164d256e3038ff492af004404b49499d0e0d9249ec35d209924be1ae902292470044049490986ba0d2a47cc92310d2211c4978909056e23e249bc6331d9924be81c8937125e40e415b89ae926f252449e8937059e280a4a4c93d05720adc4ad493d86ba24f4123834d0d0a255a49ec247056e0d748118a008b5f03842d783e2924721a4423892313ce0adc49e419183221a724a0c4f50bd1248e43488471245249e2a4856c92470ac4164893691fb18cc2f248e58c7614b2434c84710d223f44b8896d12d20ad447248fd908e25a447e835d069a0d2c0ba817b124e248c4c786851281248e35786a70ab2248c34549418576264a491c35d20720d344b18685131e09044b348e5a066264a434c96911fa21a4493835d055240dc4b84869855a25a2423c8e511fa411c1ae835f06c20a7c7dd82a10022137c2db823912c6248c1a6898312ea249c20286af06ba1aec3538361069605ec729898708661a2c82c897d08ce21a411488469247264c49382cd12e123964a0894911ca248c4a4894111ca0b3c47c48e591ca262c16789791501262e4c582cf0c76271a4c5c98b059e271a50cc00d0125283e00580110121271e1ae835f0586271a472c35d06be0a8449984df11ca08ec4974a0b8d1215b2491c9791245271e4d48a1c92f30d741af89a8929b0dc41e2494986ba0d7c7dd48e586ba0d84472494186ba0d7c7dd894112920e3c4a6494986ba0d7c1b082cf053e0a8400884df0b6e08e44e3823b13c5250614a835d06be3eec4a4892b859e25021d0c467074123a6141883691bb01047e148d389e2155e212836c834f24ac0d385571416283c4bc835f06c23b9410c905f11a60d7c1b08ee50432417c1558a1911d20e1c46e4a5382ea025a4bcc979141e0d7c1b0850903ca003c0038f85148525e650789791415293e317852c92f30d7c52782c312f2256a527c35f132625e63178e4a91a725e41c388d2941f282c50782c512e9283e1af83611dca086482f8a0f070e0b144bc4a0f858a234a505c35f06c23b9410b8a0b06be0d8477282170432238482f8387141d292e26d856c94630d741af83610466416c1184557834e155c4954a0789b615924fece79024d27ce2a48eaa93df119c43848f389ea1a0c2f0455791e6155a4f5c35f0615262e1af830e9227137c2f148f386ba2864489897513d623cc1588a4320462882489d05f122627cc4c5491386ba27bc48982b1055627f4518834d140d28f6003800f021128c63428a07a066281a4fed05f14ae0e1454049139432417c48988e893df286482f82b913de244e1c289fc8aaf155c50c88f31462244c4c54a31a0be27cc50c905f05720e144f748f392ea236615c89ea8aaf155c47988d894330d741af836113630a8414f84dd001e0792474c35d06be23a24a4c35d06be2522479c35d06be23cc4a4ca43135227aa479d05f06ba0d7c1c288e993de26a452b48d986ba0d7c54089a913f9155e2ab88d91479239603a823891b3417c529838314cd155e4a48a310aae23940ee82150556282a2abc55711e6077410a82ab1431155e1ae88e90556091c2ab8edd1362085446c48e9a0be07741c288e88aaf1abc1ae86b906be0d8452584db0aae0794006823094970d741b08253048e08cc4d64a31a0be25d44f9c38512f1252682f838d072628c247ac555010208e20d3c92b034e13e427b836106be13540f2835d09ae003426c800f054e001c47a836892270ae44fe48f586ba0d8411c88f512c6271c15c89ae91eb23d44c98969084e0aec49348f591ea091c54248f58572109c1678936919f001c1b541a7834e3a741b58367005a109446788d3059e23d21cfc541073d12e6005836c834f069c495905f06ba1ae40d5835f06c23a74797836b06ce001c004800b082e107c83081e509b6137428483ad054e0f1c4a489130332) (ReplayFast.packedGroup 6 0x130427f84fd125a3c544a3406d8b5a174432c866106aa24fa00fc4bf097a13041f9895108ce00144a388ad06e62272002c4bf09822a8a000c001084e02e2000c8f10ff2000c831800509ce0084000801f14ba29841fe85ab06ca1c8c36d84bf098213fc27e89a51e2a291a00fc00309ce01b41c9801e80db00841fe83a10e5a0d9200fc00320c6007a000c8f10ff20014001906300020e4c00fc8ef20be0e14526400191e21fe400280030002007c1c988ec803f1fe400088f1000a000c82f8385148d000647887f9000a008400184e707fa0d9439186ff0e06134426780850d4a12ec25f819b03461acc2a084670b5e0f8c00080db003e27245028995072623dc01584630c7a263408189ab030607bc0e5831b05a20a7a00fc4d10ff223c400283fd0042000c27383650e461bfc23383e307be044c06d873b00da0e742d785410e4e1cdc3a587290dca14e400f80df150a1744330839311be238c46d80890636002411b40df80da12ec25e805100560224305860f11623fa409483b30dde1d0421f40898ba2196c08181490112123c128803787a2027c063401f89a21fe4478800507fa008400184e706ca1c8c37f846707c6037c1ef811301b61cec036839d0e4e1cdc3a587290dca12c400f802b150a174432d81030292022424783d1013e06f4263874f119212da00fc7f911e20014001839311a900160028a34802f268478a8a32800b29148318a3907fe000c03686a50d6629fc31e801714660e3427e88e7131a268401d803713da007c0024037931a2684015806d010a066c0d180e7020605240c180e1053e00dc00fc01f12ed00de168830900ce02dc4bb808903de1b8c38181ca802f418c51c806d010a12fc0cd81a309820de41bd84dd000e00dc007804311ce005c00289ed054a040c0c180e1863625dc12289ba800b16bc0708004931b00ac10a89558082019248fc4bf098226ac78a8a58922b12fc25e8a9e91e302e4001842714760e3c532436f80660dba3fcc7f90171233625d84bd090a122c45847f988521fe242dc931047e24d23fcc92904a224d22d7c4670b5d1fc612f89288dbf16dc36ec0e7054913ae16d8e3e80a71a144d740038006277c48f40038172000c25e84c1083210845378a7700a63a1c2754053897e014c51f84c106f629541c18a6889d7000c05c842912aa12ec25f84630c66285c09188f109d606a435984bd0982010c0208a5505ea0dcc17d885a89d712f426084eb1c411846308877b0db913ae00180b9084229dc20c8a6f097e12f423388ac80a702e42128003800628fc02984a714ee02e420b8a6f14d212f42608eb714be119c27544a78062107c1b784a689d712f4260889d09760f244584053800628fc029905f14aa247c25d84bf0336068c25e84c108ba107c20b842714ee29bc4aa817f029e13ac52f84670fe20dcc3fc44eb897a13041d384d72049014e0018a3f00a6297c749841f14ee247c0cd81a3084e25540bf814f097e13043f087e519ba0dcc52a4053923e23c400b8003147e13ac541806d119a29dc05c8417084e29bc4aa85ab08ce03741f18053000b1b7c00248cd800628fc25d84bf0c13107c22e44eb87f602e625d84bf08b9000e541800307f63bba001c003004e2632001ca8300060b3c4c6400392aa02e400184eb14ee119c4e18a5e89d72a0c78d817914560b2c4c640b9950612fc25e80b880072a0c25f84bd000602e65378ebd13fe418c7724003950613ac1b287270e961c8c37f85ab07be0f8c06e8955000629dc46680b90ba2182446148cd8d4a1acc17c863d1187108c77a40b994ee255425d84bd0172108c46140b9822206ec3628f251e61000e54184eb06ca1c9c2d587230dfe0f7c1f180dd12aa037c06d800302221cdc39486e5119a12c448a805100562c84081812902921bbc248848f0cb619840dd8f69145612dc0ba891f0172022248ac8f109d60d9439186ff0b560f8c06e80db07be044439387371642245432d8955097e1304832848f02920e1c0818a55000e0dea832c1bb024e1bcc3a98391098d24563a584eb097612fc48a85d0a0c7106c54c4efb808618da777c40f08063bec4aa44a78d5a1a9425d84bd094e12a425cc17b0d190fce20b84bd097e0fcc77784d9097141863198ef4a0bf12fc2608a6694971354525505b89ee3cba811c42120450d5e27b8356a09b13dc823c41f06cd277e4ef898ca06f105c7845023897612f42534f85897a13040408555075d3d5634384aa9e8716dc1524efb953229ba772c2bb12a93a4e25e84c107520e9c00484d706d93a1e2338e219d6e297a6e2c4bf097a3af266ec4bf097a13041bc837b09b600341d74c2d86360d2a5d0c2f7061d2dc60198b27884e042253fc4bb097e118a4efc25113bd270e25e84c11d6e39ac540891f1386093453f426b814209aa590c2c513192c6677d8598955b06242634aa386f60de400384d506d52a7e07483f8953312fc25e8a98953716d47774a9981d20fca543c68902f212aa542c4bb097e245630484629203245478a890094db108c5364a81897a130453ac549074d29b625d84bd0d12129a533c04306f5295e0268f42943b1b3c749434fa01a11dc09e834e874301b41d04a0394060ae415d8a9894072a7c1678aac9403152c18d823693cf1a244d741fb83f60d9a4e3c467114926be2a5856c9327))) (q (q (ReplayFast.packedGroup 6 0x1aac35b8c93149213ec11e8031189a182c03a8a390126025c11080cb0bd6033409d8fe301d60cc2543c07501252a0e2ca8cb4950300340304a398d5600c451c8a6e94ef03ac1514a6f86663f7c0a1809694d329a42c8887494d329a465a8595103d29a664981f5187628dc11e8c4c94cb00a40494a5f837e05f252ac1111ed12946021837c9493292412b82551685292659b8259192528de26b84d5146d1f1e40a83470f8d28fe0538a3b837e033a51cc27109d128de13881e1001a08d251ac271046528ce0dd8f2294571aac7ee472987fa1ca250ec0491f19285e7ff8ff893ff1b0c7fb49f183723e3a4efc3d71ed507760ee8ef691c7140c47149d586ba2872010c02106c913161e58f34896712cc2624931843224c2463c11b118d1cb6303872c939317fc80e49c783823f824e2c0a90f25270e25e8e529377093c11d8cfc9357064c0cf80d4934f093c11d8cfa934b0e241c78c9693470d344d0c35502760cd24cfc0311e71267680181fd04162af24ccc4d50052010c04b8093070203344c5c0cb1d691db603a803d00821db44b0cf630461042e733810a927300ac084493580863ba2498c4f10c5e3c1a496c5030a0a1af2483c49b120d0b5e2f982d6923f01d40388e60920f0f94480c13d08ed23c6016806091df1ac435585c31e0923b6025837a91d706740ca817e91cf003c08c901e91c7151427784e091bf142c1be48db808e06ba3eac8d70faa1f0246bc3d707921ee2464c8c9119f0f5c1ea87c291931f041ec88b6918f074c17a48c180a2400c107c209041e40123eac3cd10f51d8e0df80a5035d1d2e460874b0faa0e343b1474b91821d2c58183891609230646387d511821d8a463c74b160123063ea83951bd91d8e3b18df48fab0e443ea48ad870a0e3c65248a191420e141c18e189143383c1c78e0a905331c465b82bb17651fe63fc82b7059e36523fccc1d05722f9a3f7c7ef05720adc60947ef97ca0b3c6c847e58fca365c1678be88fcb0ae415b8c288fab0e4c1c38e068ec70e541c58dee8e971d2c588838516111d2e1c7838316151d1e2dd82a48e73130405481ae8e6f144c758472d88323fd2394c4670b5e124438087388e4f03e407e87d48dff1554040849d07591b962d382210af6079235dcc1719620b3c70a469d8b021382305c075046d174635186ab0d1516ae0e180d48abf0ecc4504541859e0aec4b5453f897e1f920dbc17500ea3eba06fc5b70bc5005e0db80df146e0e2400b453d857e25ca0dbc385002d006e36481b6802f005c00d40df884a02e2044c68906a9006e25f84c101bd005e05c8089123e006c2a085170726005c21382cf003d022628b855f0002007c29e8429083a022429f455f8586196c29f453986921a3a00bc4bf0982005a044c02f057a0aac04485ab02ea039c08544eb89f2007213dc37b000e0db2044c4bf0982174200dd05f1492417c00d8a230a2e268c305897b01120b2400f408985620af42d584eb0a7d006e82f89d50b2a1a9428b86b70b4e268c305801b09b612f44bd820104f6000400f853d0112044c29c855f14a2291c233882903aa085471f853f055616aa13dd05f134625ec020801b09ba1aec0d682b7058616ac29f82db042a0a8418d827a8c1b05d47d7460ba0be25ec48f82cf1346006c26e8517003e0ae416285ab0a7e0b6c726401b9df625ec34e85ab0c1a14fc77d89a30a2e182c16282bd0002007c48f8a23003614f234ecefb0d3a14fc155897a8d3b3bec4bd82b70d391b8e41583c9104d1a764d18517131a007a306cefb0c19182e15b82c30b56182c29f45ab897e13042d5465b8c6629fa306c9a30c170854020898a8ba3288c78a899e8b5b05dc25445ab93e23c544cc455f897e13044d38f151499155e25f84c106f1150625f84c111d63c5446b453f897e13045088f15133914f625f84c1120114ee10a8ef089fb137c26c856c89d301d411a401b81ce05d4214801a883b18cc20e44e789ce0aac15e89e889cf282415889e489a70ff44e3441d897612fc214845a8113107454c401f8002000c47d8089003e2562268c2db0541129e2128fa8803f007c82d89428113139c4ae84d109fa000c49484e90112000447d84d30ec6007c4a184a712a6253c32e858f0abd139e00088fb0006007c27384f9128514e625e84c100ee0eba27ec53b0a7a252c7c2893089cf007c4a180310aad1396129893489a312fc25e85ab0b5a254475e8938899f05dc25bc4bb097a123e21184a888d71644483443982f2041a1f9c42901710f7e15183348743106454d400180022a041ef83a100023e141f1c24d12c90f7e1d08990803f007c1c28946874300047c283a104be09144e243a1950200021cec4bb097a2a1a036c0e702050006000806d084602e21cdc1790951044e0bc84bb097a10bc7aa40e18a9608da06fc9611e2a25ea036c06d00060e244a7406d928e01b44a187f112b213dc25f84c1119e0dea036c9470006007e1c9905f11a1000600187f90002254c4a5801f12ba254c4a180850336068c0bf806d01be25744a98943081212f41ee84331149037e25f84bd12a23af406dc939057224a2036c0890812139401083650e4e1d2c39188c7097e12c425e846708d6254475e89390b5a01b4305860d0db614fc1cd869d0e8e036c1c2843881b712ec25f84c11182120c3f74089897e) (ReplayFast.packedGroup 6 0x331406580cd1df613cc7c6858909ae28dc7779081182e42527c7c28f18d30f2c404476d89ae1ae435b8c83190a090461f860b0eda0c6c7528c6905762eaa662c55f160207645418f8f198a2044833c20b03e230e2662c4d7146e3bbc8368cc509f20e3c8404cc5a0da1a8c358863d09f632ac662860f20d53e3e01486b90d6e320c1208c3f0eda01923d4c30505f61ea27aacffd19051e763d0879d14d30f3c3cf41d99602076410e822509e6135c7778a69210623a2534c27120ce0e448404a3994d20c1451c4dc19b8236ec2c88db891d323a4732c2910f55006e3ed801b11192c2e183881083b32c047c78f550d6213cc7c6858909aa07645858f8d0b12304c7038ca51cca164c8394f558a6a13cc7c68589182613547038f55153e425c7328ee706f2001c0078455020a426484d8aa71021426e2c987271765426663d8aaf072231fa732ce65194a164c3718aa7841207c4553509789ae28dc7778e4f210242561c190909f1f157c580909718263e347c79094a12f2abc640839518fd425639a8c131f1a029c2c48a8301ae41cc3904fe199822afc1c98ca09f1f1a8c358863d0bb22a7c1aa4cab90260a3c44b4b439f1e2d0a580cb011fc232aa72cc2591cb1424e75d860a9beb37d406a4cab950621d2637c41f06d12ec66558bb1057631ba840d0811941424662282411951023e039808ea11f01dc049508da11232827dfca810052023c54086b90d6e00a41ac8fbea11700fc2284a999e1e285c1c28a992113096459c4f0f967609646544c3b987609645964c1398263c3c148879aa10f00a478a50658156024a742ccb504b22cf2580ce8520ca2c048415085850a20c2841c4f309ae034c27490671dca3d541c890818482310a580c55f1d0a2c04832507787d2004a580cb01042e14a426b86b11bde034a7c6cf8d050a0a3c3fe50659d0a157c8329076a0ff0e3459d506589ae088406984d50d5641942c584e90152035c0c981bf20fe13ec7fc804d03ca0b6c7ff507f8c660d2c7198334a0fb051c19a507b80623c5283bcb0320ee3a12836d06d198141de83b8f8d9f1a204283cc04d03c141de2c49073103e016483acaa703ea2af2839c4d71c0e3bbc838c87d07922242761c55d10453a16761855e80d316240348e84a0df2ee42c88bba9cf717cc73d89f09687313411f8b42a0db0904625506b8482313a834c0931c4302ac7105067957e3f061208aa89f1f09641208b2e9583280c5604eef996a3b9412c827109d22cf2772ccb504823122761cec311d21624609906509e213cc10b8ee51dde3e3c65287c3a0ce1f0a772c5891c4e3b9465282591f81329655b8ca51931419e1e6887ca0cb162411081cf04e2237c729ce530482312c624839515513b0e54184f3051e0a14148879b0f4a085c2c487ad079632d412c8ec31f832cf47c780699dce001c0344ded8d561a8c6f64eef8382132c7774e93833e3a4c13b4fbd809611241bf431d863a0a9275dcebb034a3f0275dc6b90d6e1ac40d78fbd05ed0b5e0dd82d691d323a43d942d78be6043c36482d69d0b3a1475d4f8d850220da609cc131e1e1e8216bc4c70ea61bcc38a877b05ad3aee2c486b90d6e0e0475d800d1f190b5e16b812705761852831d06520c53a162c486b90d6e112446f800d015e3a12832c5950b26309a831cc1b0b22306280fc3f708a1267628e8c80918323044ce501d88b20da2802c6c90376131a7ffc33506953fe606980d7078206fc4cf4ff7822e0a92732cc7b1cca2aba54cca9919813fd618d860a811f058c0474fe184362c027eec10f1ed12c2e7628b0b157d3e3e35c86b70b123b9c00680af1f1b012c742cf631d0a09da7c2c0071e293bee03286b90d6e00345ac8efb16093dae31984fa9eab3b1479acb09157d3bbe2e8835495073bbc5414f25883e3d92791c04d06f93c560398163012d3bee1908f629b2f00c46cb4a839506330277bc45306f13bbe2c98eee9ca733047298abe9ddf16446594a8180122a02772ce2719693b0e55b8ec3194b0e1c6524e65870e31f2662ce650c1e33120eccee706f211240ec82f49c0f070c26b84d50c4a381a749c32100fa3d8a743c321046d394e1c68ca89c4301d413b4069832e05bc03482769c333c942634e1586e610fa707c4a50129382e0d280ce9c0f035c6fac0a90b1537c61c683931be137be0538b0501ae182c18d8195174137b624f868a9b2f1aac35181cd04e230a4345817b0696025c008807307bd30a613886ab0d6e1a8c358834d06aa04ec0b78c2904e9364658280a7019e0c3c0ca81bf185a0bda0adc1b302b530a653b83348eb705ec04a455f8abe30a43ad4cdd839a0bd2614cc2909e2095c6484cb18c661192614c6ab0d461a34590cb2110e9305e0218ee698270a344084be995622f961c88c8c9643157443c475b8abe324c590875b19060b046624b2189e23302585c38719511d6e2af875b1982086c55f8e6519422c261c88cb4960b029c13b4b03851e201a3adc55f160233022cbc7550eb6165a580c63b0a6929a6182889694730a1441c499984e2162a2afc51709ae1ae45348a390b22095c1208a49188201d411a858904e239ac1108c8b133232342af8c88953f029c54dc1bf01ad28e6534851709ae1ae451c84f91926292411e8c4d00ea08d42c482710442266454cc9a5196928e6534851709ae)) (q (ReplayFast.packedGroup 6 0x1e042c48a51185213542c48a510d9601442ac86b113fe3da408781111b3237dc27781cd1622087a614c5590f0213bc17c821f04e215644ff84f7178f22b411d8bb99a120e146824bb1914237e2456c8ad19312c467fc8b04826304c443a4ab7962208341008ab6962332cc0ff8b10826304c458147798e9a1de25cfc6cb098d2dfe3f28bb88fdf1fbc5d84b13978e08ec5de4a03892a11e2446c221039a0c3c1124861831e0ed2098c06910c204c23b2c5190ec9218627784f70442073c2c487db91be1d2a098cf8d026223a219cc393071a325a098c4d500d2135c2c584ef044a088470380a90ab21aac0698e7901ae0214274804d14ae0edc0c981bf03ca110418482db08f60cd43c08891106e21843ed888d04520ce4098484f956e32641c98cb28f030a1483589ff10691db628c859685ab009c1b241d99a2a2c4a034c87503b2094412987810eda0b544278529173e1e0403481d9050a30a45bf8215160a017402d80a70b1214a412984d70d721adc0668e210c163fdc50185eb10f604fc15b83cb035e03ac6c94b7f8a5208ec129824f09b208845bf82710bb2391c67f8d9709f530a6840883500ba280a575ce670241213e16a876d050a07641288253049e1e04034884f15d633141878b05014e088402e84d71b220334710860b1caa30a26c8c25104a62e7a662c1d904a208ec12984d720d63bba575c28500d21e0410a8aeb2101213e10d90810b12364410b86b1109e33126c8ce071c5133166c88b8c909f135c358884e98531ae435b86b105ee0c9c0d7484f9bde378216ac76d05f207643c086cb185214a418483d505aa331411080510e2b28cc7b4810f0222213c07e845510990b560dd86cb050a20bc08784c71f7e1d4c02886f30e2a088409381c9056e0b52614c76d03b201a43c08c291d053bbe5cf84e91a253a0e0dd86cb05f2094c26a86b107aa27fc263906b0ea616243798cc504422c140288a511fe6043c0888d991ff237de28c88569b3314644444cc58476094c10a8df698530764129851713ff06ec2b883d50b2d1db614281d9049e01a43c084d909ae135435186b10eda14a431e8225043e17142ee85d916fe162c05489ff106a070c83180d493ff0a1441d86c303760f544ff8e83098d2dfe11d8253049e09c40e68e47185233fa4ffc833107612244ff476d850a0764128823b04a6093c034878120da1db410f8d99043e0894142883520d6070c8318a168edb135c35c86b709e2420c02d8219198a3bbc0538b051c962dfc6d280cd1d4a1db2777c4d709aa162c41a8839105e02a40e1830101aa13a46794cc580ba1ac417a819d198a135c26a858b1dde20d2841c21d210209c40e68e4b19e542067038834a0db08ec129857103760f542cb8517043e41ac1388d10a0d70a1428c88388b2f1b2c2cb84c69ddf070c02e84d50d721adc35880a91dde3e2c2f58e55203a0bda831c0cb00ba016c26b84d50d721adc358858b03ca3e2c2f58e5505e6407607781ae9f1702a47c54a03a03a280a7fcc21512b6047c17b80f30eee08ac2f54ff78d721adc75290629f7f1b2c1ea8f689f1701cc03b87391f7a0f0273cc0a91ff21d2a5cbc12b1cf21852034c0690b1223a2034c1d90f0201a426b84d50b16094c723825104e213547c584f317262e741c88a9714a20e0c5cb4f8b89aa285c1108a51172e0e245ce4f6b823e0bd27b3ca8b16a60e345ab4b9f973e16545ce4f55884610e23b2c6c70ec9396600780609caf2e7c5c98385172d38262e4861a9c072c4c70b838d1c11030e1eb86c9018537de1108d9984e234442ca8d1298572c5c70183871c192fae35586a30f870d24348406983b21e046cc806911d2093c1298c2b0b121adc10a8df717d6389a034c23b04a6093c47485890f8601a26ccc8e90b12076411d8253049e1e0414887ad079636646fbcfbf1bc136662c487ad079601a626a8b131bc23444138822109e601a468acdf7070e3822061c1bd098e395c0614c2b8052136435586b11f7e0184540800f007a073c4638f8b1ec604ec151833097d700a40308a81007a00fc7c58f6303823f8a580c17b0ba12bae0e6830e954b3414684838715a10c76077831c946f03b41fb4a038c763daa3c0c1d9038e0636581881e8313280c55282b715d504b630d87810dea04a609681890251055e0c681568edb1db416782b71a2a3fd46cc476d98562f1415c860b06362faa2afd079009a162446f41d983b21db42af8b01146e396402d8ff704323fdc2948f550d623bbc0ca8f669fef2d0c26b84d50d62087c1388a350b16079418d80a905e63c3e0ca80d49cb31db458081d9146e2d0c474858904e2087c60b8f0f1cb20e0c7424e598a2e39647624eef89ae13546facec71be93aee2328463082a1142662c4d90d621c8417a8ebb1fee0bc251cd03f052241cc17e87a68edb28dc0ec8b010abe00a484180cb019a3bbc278852904321db451c8e93198a392a777c1d9210628dc02d8b0109ae135435186b1043e3bbc84884e920da41ac1c7908109f218f451c5091843e1624138837d20da0e2484850838abe3efc0ec47af85221eba839c2910f6941ae6419065848230fa7c7c13f0bd53bee0bd8354998b135c8498faa987700a48328029150e09da51bcb01198a3e342c48b43146e3d5461d81f11d0a3e3c4084cc583b2157c0148c131f1a) (ReplayFast.packedGroup 6 0x1852111c57f05ae225c2bf858905ae190c0dd8069178e130c2c386b10d962114839887f1db2029c26387530e861fe442b8f59111220fc17c822314a228cc30d819501aa01d458884128447162435880a70446073c46f861b032a035a30dc61b08a120fe2bf864303761b2c3fc8857021e029c7b48e1900a22a6c07c87dc8ff315fc2c48643178e160c2c386b10ff220fc42182f900a2295444448458afe32aa16bc57f0b1221144508b0b0afe40f416b48a1933a01a42bf8bc70986160c2c3858911412c2e1e4887c933b21144ce42d785ae21524cec57f161601a45e383131022071c4ce4845860a01a458183d50afe2f1c2c185870b121ac44228519061e36e2422c4c310893a0e7418257047a33ca741ccf10482369273cc2411881391e1288b729c533ff47fd4bc584a608ec5e243eb89360faa703c47d0865381635888c71d02047c46f883b08a137e628185309bef3cbc3a5411581420f2408a41898f5a06241c587ee99871a0c2b64bb199862ec26f9c4dd09be162a6f7c11f08c1185608785f30c2937b624c8ea69bd30bcc178811b03c1376e0a18234824f1b1407c81269ba3069406b4db3834a035268ac6ab0d620a6c68a82f69b33047c17b883b12b60df4528804701ad365e14d8f049b27070c560802f00ba034a68ac19d0669049e24681269a2300bc08146f98a8a159a0abc54f09d1049e0d98f310ea61d4437986f902ae049a680c37d12b52f1e281852c962315142b4469d8b0a1a72560c6b90d6e042a1f5c3eb120128ce2c486b11db2239c2f549fda02237b2450c6b1108b118c421c1cd107e047c52882f71076256a41fc1cd044120ee2e084e08e430734390483382ca025a3a4c749031120a601480648fff0a6c1984697994e0e1c64f461b87ce1192096c0fd0b9a04b230bc61b0d2e185a39fc6870bc91c5603485688827104c7724411816a06ba034c0690822158c7f28d148cd3043c424463f86921a322fac0790469104620888788b9f2f1c098823b1a1d12d641d82811029104e1298714822b04542fa4191832219a2208c0690afe1044293835b989e20c20c8c253082504ce360835b10d61f4c438886f036612d431f8133022217c40c8441180d227f420885a309ea405432c857f09ae1cfc22c886d068a173c07e883306aa10e40bd88288e7f1cfc03489fd0822168c27a90150cb215f42bf84d709aa313c3ff883f068a20ca41fc1c3108520ce64a8ac1047613a468047ff8b9621da39fc06913fa10442d184f709ea405432c857d0afe135439f845908ae0de41a287ff107e0d5421c817b105203f4419483f9bb637a41c28dd08fff173c419473f80d215f44fe84110b4613dc80a873f09ea070c32c857f09ae13543ff883f10870d5442184a108c120fe1a2883e90871aac358834d06aa04ec0bd80d301aa017452881a50146402c228823501e60cd241fcde31bd20e3c6e847ff80d215fc2e5883e8e7f168c27b84f50afa15fc26a884308b2115c1bc87ff0e7d210e1898d090ffa0c1c2e581c719091ffe2d184f709aa15f41bc857f0ffe2c442e781c7108a210c4d28373194d1ffe2e787fe8e2b344411d8cb48cd31b04334861a882301a451988730afa104445046e581a61b9438a8c97800e00340df8096882321ac1e48410946728cc4394835906a0a044074a3380d2345429385a309ee15f426a886b10ee325c1e48a329b23072410f4d1580d22284627c281100d22862bf88308e7f330c450471581ae029437244139c8609042748c4e882306ec362857110d6028426387530e9e1cfc39783b506e20dcc437845510da122407e85cf0826104417d83dd12b621222fac3730bea1c52684c813050220e21f2c46307ca1192588c5a30afe13546598f4d16212b1e10081e9158d34166dc8db3070a36aa519ca510b96228627a88a11465336e20b84509987228470283891be532ce6618cb287cb0f944ad4cb3996607a466d4cc59e9a3c9a661c20103ea30da61cc20d03e607fc61c4c9984762b5264bc74b1e4608825a1ce47168531ce0208060946713d427b8df893fb27f43d5441383761b1426387530e7e03f424485cf14660e1c20949fd80d215fc14188308ef312747a246698ef219a230ac9fd0c2930a618d823296ff1b2426347a596fe30a414087a498531e6c5bfc28d05061ff25a6cd0f07263412595c11f05ed2c462778ab695832e3c1288c9493ff1f943f7838d031121ee7108f628fef03e407e87f690532ef41288b2a8ff3073410f4749841a07fc3a447e58fca1d265bf874919851eb63fc88288313062456047818f022cd411d8b4c8f03094411f8c3e8edb08fc59c474985760b3c639471d8706327a38ac71d076904c64568cb280d321d45818e650e2a04c403484d709aa01743b6858b0ad61a8c0e1805d00b613d426c86ab099a3b1c7a387810d12025c10a81cd00223bcc6c04733861e087a262c10f06e617d421f87450e921ccc37b84c5031604aa3c0c1c31d8e3d1c71080968edb070c35c80a901aa3e2c04b8f470ad51c56098805100d213bc27a85590d461ac4148871511d21ec42c486cb0f5a0f3c3b690730c7a0c2417c8fdd0f4d1db614887b111d216243d68571079e06ec3b64715850a1c541ea88350796162443d471590e604c4034878109de13d435886a30c7a0c2402882f90d961c523c0c55909aa)))) (q (q (q (ReplayFast.packedGroup 6 0x2b1c83a4ac3860a2082201cbf117f2100c5fa420384062b0a6d6c50d03c12b8e571840f080a36fa571cdb1080e36b256ece7515c62b745554e759de639d46174ef3840e07b46654d5795c608145554d499a923bfa5e9cbd317b22f3c2698bd69a93101c2078d4c92af002c4ab4add840e07bc5614ac995ca2aac1238ac895b72b746a58d4915b52b766ab8d4907062b726abcd5715bd35261c583911a913bbe6b4824719cd3b962818e8589de14c2711cceb1a86090c6314e1792b6118a6a8cd5115be359c1c98d4a9aa335441c7839515b5354657183911aa136e63a7819101ae1ce430b4dab8b023aa44454af19b562bc41c98db8969b127c26648bd8a3a146c45e4ad1969a2b34569838f15a12d365a683951c2d326664c8afd15ee0e3c57d4c9999320e541c98dc8993337341c88dde885b09c425140dd81ba10b22e0c5c11931355e1c38d56973b3a141298b9d04a23a12676cc5d04be2d92670cced19c135ee6318ceb048e35ea70ccce3048e315a672cc59048e33926adce231c3235441c18d5a9c47352c6ab83851acd33b67118ced04863192741c2491c4a33b2670cce11a8a091c62a4b198d962c62732c86110e909ae388826a9caf120c452484b8602212a66dc46519b6118a6d4cd05071e0e246d4473f83761cfa60fcb8d19fe09146494a37867e2172440c5190b31215e35c86b7146d1f663ec888110ae380407d8c0d983e100c6064e5388a2118a3c2c78517ad38661c4838f1a91385e1c88d069bb7326c6ed8cb887d311941f484629c1713d406f4e0596f202ec57841cb8eee256a01dc03b0395374621184649b670b6c112433d893e1a3a19dc33b067a1f7a321c64310f1366611282e1044136561648c1c9b270bf442c4b7f837a2dfa3ebc4810fad0fb61f683ef08bd2c2e5858012910f1ae435b88871e3e07926c3c225043e344e0148c729a1b039c6884a0f941e3442655c16f0389326607983f698eb12543454c4f879a21aa613c02900c12f0e2508f72974b064c2664ba1800e415a594c183084605f2589c3850fdd2c2e35c86b701d64072581c1431f1d2b560e18aad8152035254dc2f3042a0bda54cc2151741295607785ea9467118c08f830e93fb120c43849c79b2a0ac465b49a7991a361c15c8de28b2337842c88dde933b2eec15d8c74911702a41e0488780920a02430c3d510e5215e44084851115210e7198220907f13c45e348338a160de23c7c1951c15013e052811b009d1b9626a86e48f13003400381d31caa013a3bdc30510ed1d3e0ca8dd08e7f06cc3ec47319c5641c238cc4ef178d1b9626b858a8cd31aac35885c307da004a140c6b90d561adc35182808ccb0dcc1da87310e5e1d0c3a78aad1c29190635c86b70c3701cc03881ae8c2f011c1be443f8be20dcc430843e8c2701cc41945cd99322afa251c54f0469124e729823b04a6344c686838d15a90c6603e81ae85033bb40f2422382ba025a0c8c1931f4505262a68eaa824f049c4218874826715e42b6412790ee20fc09381330502313c2be88570946056c25281bf0af2088c03486b90d561adc3588f89026a104c23186851cfe0c640a480d7011a022c0c880a520ed0a0642b81270266128c2324133907e0a04099880682b721cc1e4886a8293215c03480d300ba15ec2be80d314a21ac478288e70c36402c787413390ae049c09988a108c601a411186b90d561adc35186b1029239fc24980850fa63c1418280f90686175c1f3868b0d1a23bc23e834b02b60a6c33444938d561ae435b86b11cfe15e42bd857d10ae01a4069821b1c52381472541498af615f4351831904421b940e981491e090c662bc857b0afa1ac402d8a510632087c70281e486330c3c10a895b023e20ec17b414987ce340209ac9a7191a08f4624413390ae04cc80a84648267041c393812708ca215c111857903863e2409a813316261a0c0a4823d049e2e920a4cbc30482301209ac73f162604ce2e6886c824f21e441f81270fa604d46278857037e088c2bc8f89026626742bd857d00d21aac358856d0b4605241828e8308c60c3c10b8d98829315b41a6813b066a20ec0a48b43032305d4797843282933b4c2f141358266088c2bc80690ada15e4182834508fa10842e585a30a2e0642099c8790af220fc42b822300d21aac3518465038640547c4847d026a271c2b681491fbe21741148133189d05260bd8b42826b0d144fe4133868215e42b685a30a2e11842e586410d8215e42bd857d0cca1e3c3c4877b0e32185c309831905f204d47028850824f20fc42b8127202a221c249845310f205242be85710265221e0a483431466221c07d888706aa179408385cd180d28ce1a1814913fb0d542f28727020e172c60342d786020b5a093c87310f20d0c1828126933b128480a44a389464052450c49f202922260ca8db290af088c141c83105061eaa422cba504822eea421c285107f088c418455d8a9e08ca263c00d015e3d8a111c57f10ea15fc034855d04462c444fe887700d215fc2ae8e6504462f1c7a3857f00d22c4458180a71b2621b441f85910fa603ec263483f8fa603ec28c8c268447088c43947f980d22c422aec87910ee01a42bf86f90aba2f1c2c4886b0a320f2c70b4643890e21c230aca9904a2395a16bc6c105ad172612982511651131e613825320dd0b5e0d980fb0b92) (ReplayFast.packedGroup 6 0x2f7a18bca2119450a5e14b83170e363eca4b4c3ad12d2434e21a8ee30751434626e84d90a59433e0158954a08f010410c80649b1b13cc8234be185720b2c1678be097db2fb415b82c91b192fb660382b117d943360e6827c8397072c74048f5846202b447a47cf964a2f341288bac86770cec3e750cb886223627bfc4bf1efd0a9e2dd82a6a1930fec0838d4ea10313642b24de9823e181c74082f7039a0c4a010c3fd0041331e0e1807707861ae42c28f8a8e33086438c827c831706fc0c0402189da0082064c02b21010316062818b01912b8e15d8c6695af08c411980111bd10c661188079063107b60f581ed15ad080e1018cc688072b8c2014de989b6137c1528de8a03b292c2994f3b8b82256a75fc31305e9372630384609b1f1ac439282f495d715241d64a7d85f6212253cc52b0b45290e6e68dc90712371a520c5230a521382514caeb035d288655a8d8f056e303a297c4db09ae14ba4edc4db09ae14b24e8c3610dae15fc35e49b986be045c80e89758bfa0bca497c4f31d7d24467c9817c91b3274446c8a41125e40e412c8910925f236452089d1048226e246cc9d111b2257c11e89b892570044004810291b328844ba892f148624ac1ae835f1f7623624e0c6b903561c1a4c4c6d30b49254e3178f3a91571f8c455848d114d014e0298988923b12fc26090be80a729e44a9891d09ea276c12780531451247648e8953938208ec4ed491d94fa0b3c864895313b6094448e807514a700bc5294a7994f2094c4ed50c99452093c4ed504589ee41123e5c0f90f95431e4e480b318d9431609e81c1092e06022eec02f1f3d17562ee85d509c1430e1b085870d79430678285a6a17f141c1bc4145892a04320a0c145028142460149090a17b13c429648518602214285dc3bf21621c1a85cc3fb08c142de2839050a16b0584082509b89ea426a859d0ab0d7a1c1c2ff83a309c105060a08012a163067c1dc847a9cf70c0473d50afa04a034a7adc19f08f52e960a38f5a94071b4424a8ba5140542b623d90ab8c9a194427050a98afa1c1a853c0a90789429603f83aca14714142ff84e0a1431b3c2d2509f8086309a7bdc02d1ef542760588012a137152427050998bfe261a84bc4db0ad134360ba8d0ca12b033439c509382ee3c6a848c0770025422e30d80cd184d420e03880770e0d420607480128b3f1b5c2cf436f884e0dba47ac55d11ea1c1a83cc5d30bb21a7283bc35f0bfa1af2683c57f1b69332e36b8f3d19963a547288625123e2b0c4d74435810210d2636c04d18d9340e292851f09c12f8e2fd863c975f1b5c2be84cd032e0f12566c0691ca1248e00589228047008c0f24ab5975e0b3c15c8be28d2f340c683838d15990ce655a83390d2d31b6289837c956b2af4559838515691bee19186fa975f2ebc15d8c6ca0eb15fc7399063a0c609e2839c4db09ae14ca838c5bb054116e62de85b90d7941be2ff86bd0b7a1142836c4f706d541ae4c18e6b015702ac7305063815608da82bcee70a0e185c0268e72a09714240f145b38b6616c435e503d842a019a7fdc64b066909b63698e94814302841364ff98b321a6c30c4ff789de14b27f9c5f90bee13827f2c6d31e2e17dc2e9863c9fbb15f47e3c6d70b4d3efe0dc8fc69f471b343454b3396360aec5994e45837e297c344817e8e0305fc04288f889231c042484ccb814e16aa440c575013a3912102c881102107be0f781f9999608140fc8c2e99ab15241d74c198a1e1af2604c92d0a5922063fe828b0f3520ce52b827d0b1220ca3b7c0131e22010413e476983d207f466a45998d8e220221fc5730d8e14642cc87690ede1d0c21f472b9812306221fc72b087d1ebe3d788829b7f41cc44b4d4f9b7e353c6bc840f17b135362058d4c940f13545034f8f80c600f402183c483df34c40f78c52808f0dfc02387069f13353c6b6840517b100ce01983689ed7151c2b34f69894a1a4a7b1c6ab0d3e16827acc6ab0d3e3a242d04f459c5a34f2793c6ab0d3e1692791c5250a3e3ac2772c31305e53a2629085271d61005e00b80029b6b14ac6d4c6d30b4d30462838530949f140c5274c0998120e146084ceb98c631741c48c5896d32da41228cea9a0b34146d48daf070636d250ec0eb143930e65a18c389333153c4cc4b4d8da22d32501c64914051c662cd8718946b153c51a48e78bfe239a1f5c64d07d51de632487789c93181c7b549c98a2641e208cc119139114de1a485369c8b0f647444b7d96fa2ddc1c28b74973f010c8454ac380522b0a58ccb19173d332e66581eb18c5157e286855e9c4b166c77241ef83de331a561cf47012d0c1e561830710ed307e005800f00c9173e0ad85ce84c3098460f4c399c8a30e4724824516d532ce0168c6e84c3389413043a78a9a0e9a130c261166e091c5a7426184be098256eccb315b93c7e02188de9e1f13bc2b44eff8a36165a779c02d20952b060158ac09ceb0e0c1c78dd69c3b13dc8124d599aea0e246ac4d498a160edc5284725808236b2380c7010e491e166a487851dfd1b8e40b86e29b7f36fc5ef8409179d36fe206840b1aa92b7662e8d6703de3322563cac715b926662868998904338744104db1851e21d261cce45048e3922130c24d04c231025facae5040e319240bc81d079e205a5f8c0a701a10e7e3728b1080df01bc1cf4ac79872)) (q (ReplayFast.packedGroup 6 0x2aaa6c5ceef18b9347e054870696972d2c1218b309a173fec1a54ccb98e231fc1568bb297db28842304be188b20c4a5d4c63b04392d3e73c8c9296272cdc11f8c40953708ec1288b4e8e831924347472f81520d7c08f860715361ce452a807301a91a6e0e084a102fd0ed61b9872f0e820ed434d8e1495ef0a6419a49498a12086477848958882295a3eec331065a1f3e2a984e88c57187c31586bc8f8f00b403147a38da618ec2d3478b8c9e194c68142878afa36a2102c28704091dfe08f86071d75159627785648eaf1d5c57b838d1b991d5e1c3838515f90c5e18b8b130fc904562bb81148e3f1b4c295863c8e1b2f8c22e420383da080a385c6ab0d1d1b6e1c98d0a8d7f17f417a46998d521a3a2adc6c70ab51a5625284328c331e042e345ef99be314c1238d328b8f337c629824516b916be05390cc8ab7146473d45438dae1692280c0a9078d138e0d186bc804f009c27689490b5d12ce2fe82f08077140401d41ef8ed207ba1ccc57f19950e5e5f08bec86cb0b8c0f1428f9a3e35e415c8c60842315f41df40c381661a5200ad05f21660d841478ab50422005436986bd1b862ea200ad0b3051e2ad403386d91bd63c2c7278c6d1b7a2ab40df801521de1b3c7d880c306263a0418d87c7060e31e2108c50f21d629447278fb681870054859828f156a417c021805104223edc87d8f0b182e0df404d84d509b6143c83a89d506ca09441cb80c3101d0e5e87187a28187030c3cd43658dae3cca108c21121661b64727828f156a0d8482f90eb1b861af43678deb1fd636f4127825104a60d94070834d17190d9617c8e811f320c6c01582c30f9d08468598e4f0db2084475c8de884230a3c55a90b31c9e31b46de8deb0db23a047d8831b049e391a00ac1c7051e2ad4859836120be368c72790eb1b861af43698ee5125e0a3c55a8da3218e31b477290b306c2417c72790eb1b861af438383990da63c1c27884e31f62145c36786bf13a21b646f5811f1b7a07246c58227008601441b88efd155a06fc03281b1219e00545248e4306360bcc17c82110e1a1c2c38487570e3e1dfc1b2839711321e2c3ee439789661104703878686cb225444983971c12171c30c83650d321a6c2f787230db6156c2a14efd851a1eaa6e1cab51bd6154c6e14ee5851e362c2d14da39b1642cc1478fb7182e168a6c5d0b3051e2ad46f5836120be010c6c5854b1fe21b4c35e8dc31f6e20dc6d1837c9b872ad46e18deb8efa431c7304dc38a263fac51582369b1742cc1478ab520be362c26d850f0a2641d46d1c9d51495362e85986d914a23edc7718e4f0a9643ac08f8feb046e368c6c5820b04020a3c8598a511dc6152c7f5823714a236f47db8e4f0086019c03289ab005a28ac19882db18fe0e3c63d4d8b993a370c6c582551921370e6de8c9d1b162d026dec0431051362e8598a511f6e393c8758ee30a961b647f58237023e362c6d1c31b1dc9362e0fe820121662944771854b1f6e393c87586d9051e2ad47f58237193a417c6c58da30a9608dc4ea8e811c160b2c6e14da394a23edc75c8043207a20a44d58a2b0661362e5288fb71b46263475c8c03056e362a63bcdbd196e0af46f14ba99e16019a36cca571f6e299a147c6d9182213bc29a850720a2010c22b8829051e0c0c31d8e28851f204414783d517391b66859804321e2019c52b8e4f21661b6475c8ba91bd130166028c93059e37aa5d4c6d90c663ae40218065005a00ac5b5c7ad0fca0e3c18b496992d20b2c5f6496992d22ef415a8ba892d30acc1668c768db3157c8638c6d14ae393c859836121fa1c1c740804320be3b8c875882915aa0194016802b183e3fac289844112d23ec41b0829b06523bf435e90f50db125a67408b6b08ca25a414d83291dfa43cc35e4969854a37b44b450fd808620a44d550fb9f6e237c13e50f98cfa19c435e50f789ea43925b5c6cd16d62f8a87ac62b0ad613ea879c5df086619f427d50f19f6e237c13e80a700cd42ce8598066a1df16942d38507193943b687582f4a16742cc40350eb8a1e181c82850d98ce6292a859d0d9216627241898768a1b342cc0218507182e327441480a91fd61bc45a150679fd6260a7f8c50f0bf641423b4c76920ce43625a4c0431fe10a265a481e905112d265a48201165942ce82f80431f1a1b4c55a85a71ca216942838c1720a202a4690854910523fac06a819921660eb255ac57d1e3d0c5e55a8316a1d315142a386bc8823186c20850e78afe43527c8c26f1f220382872ced909c2152c73050e3851a204a870cf93037e06bc06a808b1ca922462a2854b1e7d0a3e448828f101d244e26b891287a3209c1e8882aa1bf0bec42a50dd8b6a0fda1d2c0ad07493a362e985d909c136ee63f82531b7538b67db8e6a887704440958e8d0875164671685909db708d41188cd78aa60cc261ac6d3218120de2a58eda83eb20dc61a81f5193d20de10081e919ad0a260fa8b40850f0a2441b82870f65436e05480a3075543663b48c3103ea320286bc5a3024e15b486ac6cf0b4d1da610087689f671a8478ec6b10b4d3b6e070823300f209f21d2c3a50e0d3a0e053827c83f707ec1b44d21815242a2651c54b0c152dae83c85d91d812cae3678f1c8ed70cdc76d876b1d051d7619b875d049e29223aec75d18ca096c5b54a218c0e2caa38dcd21056e) (ReplayFast.packedGroup 6 0x44c15a899512de0084029801f0c62108477a401f8042014c25d84bd003e000421785ad11fd036e08982ad0576036c504865b145d036e15680db02260aec50f82958042014c343902281b70ab407b82950042036c02942ad852a044c010805307360ab449d80db926e036a1cec0071edd0e6e1cd83a112e50e6e49f8113083a282214bc021052e014a154c4231271044e0108053097612f408982a907362654160897302f2123a1cdc11305520b1415e8a2f055b00840298179096d044e089802100a6005c14bc421052d044e17c81a90d66072417a811305f210dc010805305521a1c25d84bd1d9a108431784ab003e05ec16182ad11fe25ac2db89410542264418d83e285530aa44ca82c712510aa616182c512b9044e17c86b30352072417a802100a612ec25e811308460aa416282bd073628ba154c11307f60084029899512d60b040738fbb12e640bc18d839d11fe2594126899082270be401080531c7e044c273896b055225ca21bc43708ce24ec15e893e88cf0b0c1648a08886f25bc29e892887f70abc155899487f30bec42943f38056040a1d0c3a1145e0ac450243a185720b2c4f44373897612fc31d8462852f18bc77a41a38c760c4a0cdc43702fd008625d8873004212f40a5c9fd0fa500861d0814b00421dec17c86b3097a0fe418185db0e3e201a0a5c4bd029611f435686a50336068c14b868f07e6060214bca85004211f435686a5097e1acc25e84c1066e0d241fd886f10e221dc42e85db0d1629d41b988070e3e0c2414b884886e712f443884bb097e13040e3897f08ce01641b943fb897a0fe6438847f10d90f3e3e284810f7d02e641184811035008625d8873004212f44fe4021804202e41d0c4bd029721e42408870817312ec4394021829602e4214847d02961f4c05c842701fe0fec32c86ad0d4a12f4260868b0d1e29d40d68175069224541528021130a25ac4bb872912fd008601082b914e629140138a608043242c4fc89f513da00842338490829711f40cd81a3029605fc3e9847d0346066c0a5817f07f212f429f83cf0742053c48c43f988fa068c0cd814b02fe121c1d084bb097a130445887e902a2053c48783f914ea1a1448b892508ce246c6e282bb12150fe61d0847d0346066c0a5817f09761fa40a7853f116e15cc24383f90d5a1a9434589210bb622e4363846908d6000a234c4bf097622bc23e81a3033605fc1fc84870bb622e42f885c5118a12f445884b10a2e106430884691235121e25d84bd0907120c45d88b1090e1fa2241c4830fae1fb21d0c14b11f6007c1d084ef0ad2152c42d43a18fe225620a5c3a1029624a427289588743165c1d08dc50a81120e241848d1169165e2cb84c109761cc425e84c11d6e296a2cbc14b0b2e119c25e88708b2f29c44c2825313b1052e25e84c11d6e12fc0a580db1d7a165c7d486370d961adc53082cf12fd1b2e53982cf13091ade2338401114918de25e894b12a2134c4a140db8a82036c4ae45418a82281415b89948b2f11f40a58437a0b610ca1e7c3cf0fd6120c45943f9897a233418ac3150916395a18ac7e708fe1f8a0d6c4df09b215a20a5c56b0ab212f42608eb708fa1adc35681ad097e066c0d184f50d0a15a40c084db09be152c4ab8fe706660fe431b814b003e005c0e4827f062a28944de81510b2d0c5618a86ad03460ccc21b8467090626fc2cbc7d104521f3218ac6ad03460ccc25e87e710ca20f40a88229136d052e23e819b0346060425e84c11d6e145c18a814b128e288c52681511289052e23e819b0346060429f83b3029514fe25d84bd0982227444f84830fc1052e4a7847d0336068c0c0814b086f12ec25e88b10fd2119c0a88a268297145c53184bd0982119c45987e7113a15cc0a58596862b1ab40d1833308fa066c0c084bb09621304465894b144a26f452e8a4702a214fc3e887e90fc21fac21b83150d9608f41e785730ecd3a2e27b85689433001c50c48cd89761fa425d88cd114d0fde1fb85b50c8a1a3a4efc36906ce001c745499d8d8a277a382c99d059e1c12827c00900bd3c0e0148f02992f331464b81e0a07b087c0334f338052309c00980cd0c353bfe20b8ea09dfb13c431880de9dcb28841874eb99a3a35ac15c8c5c9cf334d462982b91a2d391e5ef8bc905722e9a380c1a103321c0246dc4f10bd1012e02588da9c873e940bf4e158102155411a4c19a0b20eb42a88690974b325415d8c6a974727247318c6c94d30f4c5344b5b8a9213dc283836b000e00241be837f075a0edc85190ab1cfe1af429686cd2089088e039822296ab3aac5d24b338d621a8c31e479589c21d8429642878a560a1a2ccc1b900aa1e542cc450b8a16306258ecb1d04762d5258ecc49047e2cf21d3cba31c8502ae73590d3074e02aa041c9ab010516f658e82cf16b510ee5998b4486e721cc437886b03760dcc21d446d8b7a11b41fc4e0984e22d0a5c9c25104a62e4a5d1c25104a62e8a571cae318a1381e18887350c3137ae35585a689c70684271402787fa009a4b4c33712d107b60f481ec949f13c452749a587ce269257bc13f15ed37362bf90cc9b87109482749d1897627426d5c0750df50e962c083a48fb310cc3ec4665879219926d1c3d51dfd04b6182812c9a0336ac85349a589ba3402456c9a51159221e286888683ef080c6178c5303ee))) (q (q (ReplayFast.packedGroup 6 0x21fc10f8b4118da2cec1c48b3c822b049c2d58255049e20d468483e30ada1b3c240841d1e2e141430285110c060a24401880d0ffa045440442858412152c1198fcf001a3e34142856b0c961b342b484d50a5201a410f84b103c90a161048fd10a960954105824f050a0f8c2b4428590720a1444b460f8412152c1198fcf00fa257c3d288e911f6049c307887f0d9e192c2b1821f083a0e6c27048fb8a562a0411247ff8d5601a478287ff0501183e3d288e90412152c1198fcf00fa3f4412a820b049e049c81d887f1682183c5a288f789ea15b243fc52109de167420e84e087c713bc27a8b410c1e2d12104c257049e1d744c7815709d2154c104875d00ea08c4274855309b6055c105824f04ae385447b83e3045e087443f802f11f521fe12b824f195a1d743ee80a503a601341e38ca9196a0ecc425c84b10fd1f7600981e5027e0a643ee422f80ea08c4274802900b62c0c11787dc87c71d7403a8a6507c508be1178e4a87c71d7403a823109d2136c12b824f131e082c10e8abf07c6048c5dd8faf005e05743ee8049045e008a1f1c75d00ea095c127898f032a065c1f188fb857e2eea47bd01b11d2406c12b824f131e1d74105853f044a033406585eb1506139627290de84133e3410486d30a7e1682104c209041723dc127823d04ae095461f8c831fa22cd2104c3051a1107c647b81fd03e208241058c331562005c64848f798f208ec129825119e236947e88b728cc719743318d468e371c6c57148d58d9a3ac434548d185860b1c63348cd85863172117c299045e004a465cc671c8235fa462cb9d19da35a2461cb3f1fde318245cc673090d22d662e8b6504b634f2459c19903560352457c6a10d621692452c07d14a9227e0758120913b0b0c1638cb690e31afc17a85050a591c6e167871a90cb33946ae485b98c233a41238d76907b31f466881e91a4d208e7148822904b115422886a10d521ac435a85a5097d208e7fe8d32903703ac0d447f3846a41cc7e782350946136c4c485308fe331fc69581e919a51fae1678bd48fcf07c40fe8c368827104c6c547e19eae021458e8c5d0fa3091467347cd859e2ffa3dfc46b05451e861e587f28f170d743c581ae8f3f1ddc7a08ebc8f2b0b241658bde8f2312041aa47878f0e0b0c1558be68f0f2fcc15b8d828eeb0af41558d188ecf03544d580f520151d8e0a18e968ec312447f347479ab63c7c6a8473d8e52168c796904301a51ca682d84f7215d1b2e6dc8ada8d7b268419746b79bfe3e8458a4397872e2e945d646b3a14e3e3a1e4c3c907aa0f2c3cf90a710490f2641587a10792429c4134651874619447ad83c689db13bc60842d589da0b52356cf1104fd0126024804503511a96015827a8cb7196c3528c210812302a352c3fd07fe303a32dcc0d184918de28489490b3a28ac2708601035d18c6339856c8c5701f40d443a987560ea42a884768227033406581130351186e2778ec91ed5012e358850f1a3e0df2000c001009518460008f028c130004799450b8002142a2f8c0011c8517a600087948b7700045ad45b9800218aa2d9c00120e116b60008f908823000420845a9800243a22cbc00121f115ce00090e08aaf0004514454180023e9a29fc0011cdd0c660008318854f0004153453d8002430a273c0012115139600089b8899f000483744c180021d1a25fc001181112f6000861a897700042dc44b7800216ca011c001004512c6000907682170004085449180021d8a243c0011259120600089d488ff00043c3446b800216ea234c0011fa5119e0008fe2886f000475240ed800203b2217c0011f4910760008f7c87f700045ac4275800209d21f1c0010ee90e8600087608737000477641dd8002077206cc00101b10e060008ec086e7000473e42ad800239fa14bc0011d450a560008e7084f700042d4420f8002399a0d7c0010d7906a600081ae828f0be410788c11aad044e000815d0b51014e000804b06f900860008edd1c2a155404080311d52267c5438e6b21b640340a381bf0f223f6200fc5b70e79005e02082191e9500161ed88248007137426c85308003000401080531eaa005c002801f14fe18ec00183891301007e0108053097612fc304801706e6044c0018385000b09ec00f891d20be000c0d480050726044a13dc02100a612fc260897b123a417c00188d5072625dc2ab841f09aa09ea00fc01f128e0b3c52c41a9803e23dc16788d08227007c52282cf1285007e14a80018002008402984210002418400b40018226265451782c9003e28144ae80e7002e00840298423205e230c492863b0001044e00b802100a612ec25f81a912e60b3c49f811312e60b3c49f802100a60004849890e8353008402982cb059a24a40d48001099e23fa0d4c2cb059a24a400b802100a612ec25f81138c76108c22f40178226005c50f81a914120b2c4b741a982260ab450d8297136606a4126890c8353044c4b7801f13ca005c50f82cf1276039c01081a900a50ab6089802100a6005c50f896f059e29b449d42978226005c50f896f059e24ec00f89e5063600840298179069506a6211902e81b7004411b40178226007c4f2802100a606a425f86b3098216dc14b8003002e072417a8e3f0546003c21b868701b6135427c8381141a0e1450840db8b6e008402984210bd1007e06d82b30562) (ReplayFast.packedGroup 6 0x2cf41ca8a888ccb32341ca8ab08c1f324412a8b4089cb07c4272823d04aa199459744e583e23234132c38f0712321c7bd8c8883e30454127823b04a609440f8826519fe28b45c6815709d2136c26b855301b214cc10d824f04a62bfc12884e51719099613281f10476093c08a860f1fa2416c67b872f04361ffa397c24f03e209943078fd10476416c67b89b51f1a04d41c8838311fe2b2a307c4ef049e2a6c7e7854b121a00240068593045e15a22c9c06501a509960f8825104a608ec127811504ca33fc5168b8d02ae13a426d84d70aa60364299821b15fe13966f0839104cf373c72d803111a63012132c1f10476093c08a87a511d2086c10b822f15362b2c82d883519ed08be2cd8fcf0a9620dc03e887e83e307c4129824f045e099470a8fd102ae13a46f08de71a3e136c1ca838915fe29446ec426583e2094c11d824f0c1e33fa117c1f10476093c47485a31fa2183a0f8c24f04a22e2c5c381f101a6094c1278251171a0e3c5c084f71e12409c2138b8f059e2c920f8c24f1536094c1288b8d1f9e0e545408a90822b04541328e1504ce1cbc0f88ab109ca08bc2c9821d1e5a321c48a8d2118da0e1c64449158e5e045411784e504ca13a42a984d709b6055c4b882948b2708bc13284e509d2154c0ab872f022a25c4490422f84ca139427484d70e5e04541178f2f190d13960f88914845f1cbc08a81f104172ac41c98c9083e3099470a81150e5e322c13381f10416245c7e8815709d201d406680cb1926347c26d8c8d14a2164c64483b3101208bc2f5901b09c9245e132872f14923f3c2a58009001a01f4119891909de019448b856892331cbc52481151922246410f82650a9608cc08a872f191a0e3c1c48c87191213dc2898a5720ba138414d8e80923309943978a491f9e002408a801519120e148368c868e5f099c1328e15022a094c397891920723f440ab84e915fe136c26b8553123a249410e8f2d1b9e0a546908c6d070e3762492c4e90aa6055c81c89218a7e41ca48ec265123213a426b811504a61cbc7e88aff1bce0e4c48dcf2f1b9d2466397891581a6099a397c25304ce099470a811503e2082c39790391fa2055c27487dd1bba347c26d85531bc229446ec83b31012087c29f822e8e5f09441298265022a2e347e7854b0012003403e82330e5e019448a89178b3621fa48ac253022a09445c682650e5e243e27789928e5f094c08a8251171a04541328fcf001200345c5872f043e152c1198b87071e0e245c08b8309ee144c52b905d09c23614740472f802a2e0c1c2906d1701099e13281150e5e1e94112821d121e24345248ab1191a0e441c58c8704ce3222487c90d04a609445c68aff121a37841c8838b1b9e3764133c031009a099a486c5091f9e152c277800d00fa08cc2708d850c9e0cc2397c265105e1cbc132866514911cbe132872f105f00a454347dd80520104133472f822a09941298251171a19965408fce85a72e145c183b3170d0a161638c9484cf13a403a84db0fba08c2132c1150cca3104120823f19262cdc82d8c8717d204543328c41121a005c6198265047e2cdc1428c8d04ce03341208c9320b6321c4b8820b0706322460b8507216e3ef47c587390e5e295441782d318d524363328115188208fc59b8c8d0482324c82d8c8710730e3c64842858cca0454620823f166e0904649905b190e0a1441a8ab0850b199408a8c41047e2cdc1208c931072416c64388e90b363234142890b8706322241cc665022a310411f8b370052099c639821e8ccb045411d8253153633fc82d8cf70cca1ffe565839119f519963ff811504762a6c1298cff0cca099c02d8839026923fe67c88fb8b3a03340148c17216e11242238d210e7216a471c8f389073032c066802920b633dc4da838319f2305c28390b708923e2c3048eb512ad1ffe08a823b1536094c67f905b19ee1ffc5658835872204d23ffc66504a6045411d8cff1536416c67b88e90b3604d4142838319f119961298115047633fc54d860f99fa416c67b838f0269099e08a82671882090411f8c93166e323482d8c8707220e0c5588015191117b6515833284cf045411d8253153633fc09a905b19ee0e441c18acb002a33e208ac24f047a095c12a8115189a2cbc2f682670c1e14ac625821f050e416c63688ac8c1f258c30784ef0a4615a42a285470529099e2f68267047a093c08a8255165e095c62681270cca1ff4624905b18860a2482d8c431892258c06680cb0052016c1c18c45182e42dc69090831f2a3ce23fec4ef212e14b2332c23d049e045412a8b2f04ae3134307cc4b1892416c1c78c428bdb095411e824f022a2cbc12b8c4d1892416c621839107062aa400a8c4484cf08f4127811504aa2cbc3d288e904ce14ac6c343e387360792133c255047a093c08a8b2f04ae313409382671892416c6218383188a0a14144c39115510a160148c172106024a133c7a5047a093c08a82551b0e2cba104c4bd0125045670a82091fa23f3c4af854b001a01e403e82330c1e0a1469081150512099c295821f0ffe36d2144c6d30c96158c7f981af055a09a62bd8fe484cf16ac41a86d304aa093c25a856d0d8a135427784f503c20a2431e8be3165a1ff440485ed101a099c1348664822b385430782851a4208242a582331f9e01f403c824f04aa3f441058127022a)) (q (ReplayFast.packedGroup 6 0x34c13382550afe250c785425584aa093c524826704ca045405385ab0ffe1cbc7db873084ab093c64682551679099e13280d3049e29243078267167a0e3c70e8b3884cf093c307826501a6292412a8c8d071e099a2ddc04318da43ea132c8f104ca09541278a49022a0d8459e891d1672410c544891b071616ec59d491d849e099412a8b3d123a0e44544491d849e099412a8b3d11e229243ff811506c224ec2bf8943123924ee397891d9f6e305c1c18b3a9237093c524891d11e10a261b0828891e3093c132825516822cf41c78389072a2ce459d8f7b15110a2627a90f71242159a132c24f14920994277811505123edc3ff854b191a246c55888f10ad1246e60b904319120e0c6434265849e324464682650cc90a2612787ff149204541b0827105121cbc4a18ab111e3093c524811506c232341c8838b190e32242ddc5bb1cc6415a397c4ef0a9624ea144c24f1922093c6468665071e01044788c8684cf3874643424f822a093c11d825304a20a245c68cff00ea1cbc48d80a704ce3c2c13e896100d2049c6fc8ba9121b1aac01480cd00b62c0c585833084cf1cbc129824f051209445c68267121a08646f080150706376248dc72f04a6093c11d828919fe09445c68267105e243657f83911bc11cbe129824f051209445c681151bce1cbc4a780a704fa01a4486891a929f093c144825304a22e346f38de107120e546ec909f15fd1cbe127828904a6379c11d8cff04a22e3403a811506c209bc138872f121a373c0188de107120e546ec8aff009a144c8288c6d019a3ad44cf8706921b0e3c6f0472f84a6093c1448de704a22e346f083951a262bfa169c12103510a2608a82890a9624342bf82d319461cbc277859d129e39cc0f8c19f03e1253e2ce84ef194615fc2a583610a1218dc270841d032204ec04a494b89ea330a4a3cdd707262be2397c28905a6328c08a890d0afe152c87385a70d421a7c369872f1e1639cc0cf81a5066215b454384d9005208844918ebf05451cbe48681150afe169c873828905a6328c2a5824f06c209bc2b684f70e5e326243fcda7059e2fba397c075005201045438097019a3e542b98e35113e119a169c115121a15fc144854b04a2093c39790751ce63edc5a3822b033e07a44a384ef0b3a21fc20e84e10a0a141c74f8cd505a620224a3c24f04a22e2c48681150512152c8738b870ada13dc1c78b808e5f0454486857f0512152c128824f06c21cbc277859d0a12138425b846b16dd250e277854b043218dc7f582368e5f243408a872f049e0944144854b21ce034c4a1872f01a6093c1288b87171600541c48b828e5f045448690e70e5d24fe7bf8f168e5f093c1288b8b05120454137890d0a96251c5c0893f1b9a1cbc2b64943842a2dcc2b684f5128524fe128824f127e0e4c548494789ee15b249fc251049e010400a87c717060e145c0490d8512152c08a893f014e1c5448684ef127724ec2b3490d921a0a246518115127e029c12789470ad6252c0c880d7044a32e40df81ad12ae25f24a5c07519460d840668b030bd616b40758cb8928f416c64c8945808220a249dc36104e2142449d4943858a2e3a38ac71504f91f363e68de2927f0a242a5824f121a416c4178f0f193124ee29689379fe60e02496c1ad05452436144854b1e1e0a242a58251049e24341278251125a2e2a397c4d909ea2e3c3978b6e925b0e3c5c3492988661eba490c677096d24367458b808e5f0b3c7268b248513093c11d8a9b20b633dc08a8ee3026a0e3c4dd839107062b2c60b8cf8848322442b4420b8062024a0f8c41d09c21414240856c822b082c0f8811505122924120823d04ae31344c7815709d2154c06c872f09b6135c299821b1e69242e584872f9e5a3282120c1f1041604541448a491926090462084e909b6135c0ab89710aa60364299821b0b272ac45f28f2d190d0a2610581f1022a164c7e8905b026a1cbc485823d0512086c00a83831889242e0f8859320b63f44397813512160e44558490b83e2164c7e8905b0e5e082c09a81150436005448545939242082c0f887ff1f9e24341178009001a164c3d249219242082c0f88115149224b411e8257189a263c494492d83e22924105811512e2324c1208c411253055c27484db09ae154c06c852c9243082c08a8f8d043607c42778929047a24847e8905b15521cbc1c388e5188924a610584ef022a3e3410d81f1156224847e8905b0e5e0e1c64488e58a0e2392490c1f10416247627789930ffd245e842887489cb12dc270420b83e213945248917041608f412b8c4d09d2135c7978fe0841707c42728a491926090462084e909ae245c797820b190d245e0f884e51492245c11e8257189a13a426d81571c2a33044178d1f196a29441c48ca8922f07c42728a491926090462084e909b6055c70a8c91122e347c6468a5112330e24644491783e213945248c93048220bc62049158442207a41cc23d04ae3132272c4e51fa204d40f8905b0e5e20e411e838f189520e62728fd1026a07c482d88390e5d23fe26a84db09ba30d486b483599160ecc64444e589ca07c4307883503e2095459e838f0e522ce2469c44906f520d60f88c8d071e1ca464347ff962608f412a8b2e89cb07c42728fd120b604d4397838f192208f4625472f990e08f462144e583e2183c272866504aa) (q (ReplayFast.packedGroup 6 0x28ec1aa85c9069509de138827689273b8c63684928ecb285c54b8393172642247f046db8672094c36d47179d1a174420f801c8e2b18cc2e145c98c96243a2c9c5c9163609645dd444d8c4218b40d74289845a24da13bcdab0f6500f638b8e1d04ee113401e821f039e07340e887170512309c4c042898b26152c1378d1305120184133802b0e2a1b64220845512150ba63f082e9047609445ab838f16a10ba645687a684ef113401e821f039e07340e88593022a029c4488f3f051215ac33f8be304ee0d2c0df897084ef00f410f859303a2029c4488289089a04542b5867f17c6295c7ec8717007a164c79f8115063615ac1a4821f03a2073402e8361089a224417484f7014e0a2433f8be314ae1d9438a90df04ee1a9418b4277838638ac13b47659e7e033448f8ca3113e025a38ac71504a22df238acc7b19020e1463e44c796f2094463f444d807a087c0e681c9089a0a466df8a390521113649d8115007a164c79f8965043e1c5c0e781cd0ad619cc33f86891c960d840d78f3f1a0a1b64025844d021a10d213bc13104a22e545c88385173500f638b8e1d0e2e085408a87650e2a0c242b586730d121a142de803d0086131c13b834906360e7418b45bd9f6e04540308c27001600ac3d98f1f062e3a6c14f891d063616f23d9c361121d1d9638b8215024e09e408a897f06360c8c13e80af1d060d84030802b0ad619fc34281af061e43ac18b47178442073c0e88225111a1c5c27b8b1106c20ba42a3890e8e2f0d8408a87170ec91bd67718c6d0de91d962b58673121d1c5e138858911be1bd619c823b0d2d0a4614887652002043c3d987170dea3efa4c0c2670c3125fe41b827892f7152c2704715842a1c524bbc05b00ba08ac18d85eb0cd2239c22e49739d061aac358805b00ba029c1b08e21019a17ac58580ed0b8525c61b0826f12ca03840d48855802204823d3cc4b047e2d02094c0fd02510a463d3829110a925be642823b19e916f611d82510b7925ae0d484610aae0484076843292b3112c231446986c208dc2b7895885a711a40b5815f05a52596190895d80fa03824acc3210351251e6d58918925319cc33f81ae92330c3c487c6270c7206ba486cfeb0469242e20187ae91e33a2434848e58aa614fa1c3caed1b360e1c6ce487d951e2dd41c38b76909f06640d580d6907739242314839948639d46ef83851ba520d65dc8d0e8db730ac6f88b07070a2c3234bc697106a1b6c5674835870a0e1c56947f99d5e15b23e5c3e91ca51dbe3b78afd0f962bea3b7c76f1bae0e2c6ef476f8ede1f2e1c4839515f11ef67f9863c8eaf1d5c4a38dc68edf0e346e9466598da1d2a30dc5a90b2e15b2307c7ab052221d203fc07f1305164e2c3860e8aab099c80d8e4a86cb14441b242fb8d9e168403481271e0a174c59942e9926e159a133d0df05220bec3d342578392069c23582e90b5213820c6cdb103190956366868c826b078c7c98e550351045612a81350f7a01d42aa8029022a024a127c00f0edd045608a85931f6e15543328255026a1ef403a824f014e3c2c43d827d00d2161c78f890d0a62095c48c8c9084af093c09a8593022a029c13e80691e16161c12a87bd00ea21ec2aa890d0a622a0c7db86ab04ce3c7c332825710fa32a41d98cac8b2709542aa8041184e09542aa80cd0052411c2aa8041026a1ef408a826f04aa00a43328075049e0d8430d825719220e3c1c48c870b26322230dc04100520d84660838f0712328465485938db231b475a899f1cc5155633285550c36164c1278c13044208743e5825715620e441c58c87191213cc47247cb826a093c55f839107163b144728ca88ccb04d41278c8d04ae32d230dc1150aaa095409a824f014e3c2c0c88a9f04fa23c403481271a2224a430d8ba91bf1186e563822115061f2a2aac5550b2704d42d18255049e164c2d1890b157d155609a8255049e155430d859384ae164a30dc509157e32d41c8838b19423b14654803106da14b422a8a568aab04d412781f104ae199464841f1957e32d41ca8cc0826b095408a81350aaa30ec0f845559e161c520f8c115026a09542aa84ef0c3615fc2ce877d1ce6152c0f88ca28c3715542778135022a243c5888278847b067c0cb8180826b095408a8135047a15fc48f8a651e7a033448d423d826a095408a87f9123e08f453245ad8d521a7c31e423d923e00a43b78361019a3cfc65185ad027e03ac65c856a826b045412a855509de142430d859d129e02544ac80b304de185c4f9823d0269186e2aa850909de04541b087f90c360a522aac25520b6093c238c84f08e22acc1ca8c9e88e30e3c1c88abc875f05c40b281a884cf15541d7826708e2155476e826710760cc23dec24f10722d3a11ec24f106a08f46238aa9188a03043de4835956220d406087b892b315fc77590e5194604ec20e494f814e253c872495181262a7c04b494f8afe3cf40c8841d1945252649d820a8e2b029c448871492772244745489f814e0d84046813b0a6e119c7cc80490ade227a494c24f1776095c5d6491d976a24a248dc57f123e00a43b78361194616b409f8e5501d62524198869f0b4d23c643d827d0d5601a4198829d1db11ffe44e8bb28c1f1ac43518069024e151437c8e8d0c79099e03a85551dba2d541d74265923e299212ac265049e1ffc524811506c2) (ReplayFast.packedGroup 6 0x124e08a838502c602340108fd1011606fc2e68221044a07240d38049002607240d38021022a1e9c47f802309262bdc1a641338266169a1c2c5cd0b460e140694133959a04ca1c2c0211fa2045428885cd06aa0d2c36785630ac2064447f85a72182435c64b86b11a2a0e123dbc28921b20df213bc355069609dc2b082670901144606981151fce14441a547918d9e0d52288c5cd0042045411082250a220b8c1848355024e1202288c1e5050214443c847a78d3e37aa37ac299201511c6000837e86730ce401084711b7208ec26d84e915a11b6e0df817e8d2f06fc1a545cd8042245a249c49302290ce601083390db608ec7e88696892719cc33f84928b2b1aa418f82f68a770e6c01144938392069c1718309024e06ba1c6c5cd04a63f020e3c6750b29018e51881970bea136c011402180420e343db81c71e7a15fc127806300521f1c00a82e883bb1b3c4a3867303b90e361c681c70042304c79f8b0500d2160c2b48492871b071c3be84931dc631b437a905b0a76094411f87a711320e345544493838e124a4a3c57f06c224ee2b086cf0ac619cc30ac267035d0a36407828d0f610e167699020849f003412742598c2a09641298384923b0c44485c7351c51071e3db81c70b45237e1fd80649183118c18d8de8912f1b34258401b8036225a0e3c1c721ce1ede010818c8f6b255c68841c7822a25942a58021069a0d5411583230ad615b4525857f09ea078c46f828d0f6e071c18188c106261ed42e58c8491831b4c258830b03de077446048df8042201a0f1c361014e06fc78581a90092078c72a808d111122962bf83610da63fcc0d74385870a2ce23b6c76d1885226659d823f1889214e205865a881f196c2078e008a773d9c11d87a720fe2a2223fc0bf01822a2411d8a8a8043008423f877d039a0744429853b1dd6011479e8c270c32341c7254853804211fc3be81cd044a2116683830e8e3f151c36cc64f09c111fe01090e708fd093e003824e8d373dfc4c3447f822a0d3418d86d9004215fc23f8e73043e06943d985a688ff04541a68323064208b418d8355108a1b64010857f03a207340e7853b184e0184015802d0aaa11fc2b684f50d361c7c7f883168d3700842bf81cd0db2074429d81cf184e155427a86d9039e309c030802b0d3600b42318907086a00842bf8e6318da214a2aac5551c5111fe2bf8fc70afe0d8423f489389be08da429c5a70dae1f545d8872b059e04c21c2cb3b070a2d02422c0a7004204541aa86d9037e01741a6822d045611a41cc8d0708c51c3638684649037364c44c47b38d421b4c54c44438ebe10cc22184628ecb0c8c1a6471590a60c04449470592b206ba36cc115044208940e68021061e07442bf83612036152c36c834d0646243a36cc57f06c2158c49b4601897610ca2dece8d16650fd607683f48b2b1a040d742898a160df213bc34b06aa19fc3df8ffa84cf181430084e084cb42ac0a08478807b2f144224021804200f41448265043e38a40e6826684cb00f41448b4304ca09dc01082150612045454086fb1f6e0d843138633121e01a42c18f1f1db208dc18d85c30b2a40dc18b8179022a3a4c1b085bd062e05ac1fd459586aa174478d84151e120c5a2c9c6cd0c4214f4746428984ee0084144821f039e309a21dc9230126048425e42918aa206ba144c02104ee00a410a906884cb008401e82650512087c71481cd14710a2601e8265142e00840938277042a09f40578061005a1c541c78b9c84cb049c13b802104c909de01e8361022a088411281cd04ee2d0c70482890eca18e4319890f074e0c8c37d85b30012004459385930e0a0b3c12c843a851308840e681c900420a4213bc221039a089401e8361022a124c138894680430a2413b803d00421ecc10f81cd1c52285c5ce859521bd0086144827700b601740538361022a033436c891d086e01d42f5881b1d6605ec7d090170042116473187310f591ece10a8e8300d2409236cc277019a0a2402d805d014e00f41b081271d063cfc48f81d1039a14ec21b85eb1036392c3d98f95202e1b644528dbb07121f92452cdb704a631f23d9c127123e3cfc06680a7022a0d541a58ac3045a111623484628513242c14481bf1d8d0a2601e82770f662474222821f04e2074408a828904560d2a144c3610df616e427d835505120d2a40dc8a510351c565c9908c888b00f413b87b3123a016c0538361022a08541848e931d061ac435580690b0e160c76c88df037e06a438a8011045604841a6829f1d1a11142e14715842a3a0c0348ed90d561ac4053805b00ba0d842f58b0b01da1c5246fc2151d0601a476c85830b0e1aac7db891d022a0d541a58e8d045617444bb84cb11bd242e13b87b3123a016c0538361022a033403a8dab086e242c2f5816302f63e5407681a901d624ec10f82710b7210cc22e89718daa133249dc2151d061ac403487151db1247608a8b051e7e07440e6853b0d5601a476c8b330b6e174c4d1490b80ea172246fc361014e17ac076805b00ba045410a8e8306aa1ac403485870b063b645858e8d0b851ece13b803d024e3a0c0e881cd0a761ecc7258e288f67049c74181cd04ee074429d8f3f00b6029c1b080cd00ea1ecc7ca86d91c9634123d9c1271e7e01d413b85c980ba025a13bc221007a124c1388225014e0d8408a888d04ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22242d280170d4204d417a890a80d301a411f831300d218ec0104135847e0c4a034c653014e0d8411f8021022a223c42881bf0116058c046813504fa3c2c03441358a12012409a488f814e13bc4488e2504fa3cfc7838dab114a1cba428c653014e0d8411f8021022a1f1c29a806904fa1c7c79f406980d237e23e3c7911d291d4628f878b07020d42329c1150ca605d43da46538ca60084277823f1f1a166c2ce8115010a3cb447c87d70a3e1d4449b856c8ea30454010823f1f1a16743eb859b0db3151c29f4653822a194c0b181bf004208fc04281151e5a23e43a884e90db241ca3a8c03d07f61f1a329c6530ea109de1ae82769037421c0c84653804213bc11f8f8d0b36167404281151e5a23e43eb851f0ca6158449b465389de166c1a8856d0ca614fa3ebc4ef20e614cc45c856c8ea33f9c11f87510f8f20a401e4751847e249401047158196083c2f5429589ae0a5234bc509004508ee652823b1549195614b834c8c1316a42b4424189de3fdc503867f0ce612fa11fc609004213bc11f82410ca9088e01782228c13008408a86090caa029c5a1871504323edc7418069024e3b6431785ab12ee1a5c763471581a6182611f80210c12086432a8e8300d23b6452789728db340e436c46098caa182438a471f9b5601d4216853e8e3b0d8477185890c4b36ac29f4609804218ec10e8361047e045454f86250c1209c473284128e2b19543128655024e247c54f8951005e008479681271d06073410b81d106c208fc08a852d08c611942788e4b06aa36ec3988fd9088e22540e384328db336ac0ab853e8cab08fc48b438d93b613a2091c4e9082500f61c6896f024600f2064c0c911f203b2304c5290c46148c1c0853f06a2193c3298a40847f008408a852b0a42049c11f8f2d0c1206fc0bd8175202a1c0423186550b3a0fa402d80cb130d0fa60bd901508c6058c0ba808b011a06fc3a78db90ec2133c23280131e2e0fa43e384328cab00842958115047e18240bd901508c63cb40ba8701011602340df865500b6262a32ac0210a56045411f860902f6405479681750e02058c045808d037e149c2908f4f00a6119423180210e9e1d8441283e90025182611f80210a56049c08a8655061a118c23088a106a90c362ce8fe712ae149c2958631061a405449e861b08961822186cfe712ae24242ce860912b20c32318cfe712ae149c42781910c623a0c7e88276852f0d740d782970db11956010852b024e195408a41d983b2094c6524655a1420d52318c59d0a4e14842e783531d9224fa2e7c71f055a428c30381e5045a3cf21c2c71f1efd0c3615685a90c6108fe06980210a56049c11f8543004208fc2958219043638a4174c46304b33924725423f804214ac09382191d06016c08a8889047e070c56a90430ea23b9c099423f8042222445985590a56049c10c8e830436149c08a8259182e42dc8768d21155a38540df86190e2a111c156867306a6206c32a86c5047d096601088b3022a410c09983230a960ab4851846282671c741c283830fc1008601081330f4a04cc01082590b463e3212cc13300423e3408a8259061a00a40998feb1d2200544e2901502660c3412c905b00423f4400a85ce84b30c340998feb00420ba45a1823509ae005481282588ea33f3c4b2895f014606a2174c13300420c3400a8feb1f9e0ba23a6c08515021d3430688f88e9b00a40478a81130a309a39fc0291502024a30fc043096b1b3c25a81ae8b9b2a04251413380420a0c0998127061a016c2e681150c3e033406585a70d4e1b5c393c6cf08c6261c1aa461f8266049c2e690d50c3e168c2e647058e0a06a230fc11506aa04cc186805d0b9a187c0df8aad0d421b5c44480d50ccf11940df8a4b2016294475d81368c3f173409981270b4d08fe39f823f10361c5424687d6847f045419b881b0e2a3cc43a8874d0cce214444741338b9a1b4c186805d00b6045430f83090c6604cc11f85a3019a032c82d85630d1213342d382870d722ad439386d30b4e240c61a4727822a3c540d4895704f6048422a815b0e4e1caa481c6b901163e54585866908b908fe2e685a30b9a0084186805d0da6187c3138133047e385469081150c66158c7e7856112be3dc4008836b185223dc1a48103062d08fe18681151686158c339836b047e06bc55a82e8847f240c11d823f10d1240e4b18251120504ce2e686d30266168a47bc6d300b61eda174cb43061a3874174461f8b9a1b4c186805b0042045410f898f0c3e1a1417d461f8b9a0084186805b0da6087c4c7861f022a0d3414b88f70b45263e78c863d0bfa07924c3c08b1f290c8e2a98322930b0d641fd48ad960615bc0d448998caa41f238ec899047609445a94131915a04c438e8ca693031b3c2d0496f92de33cc11d8c8292df094c832443b82de10ea308c029011e184247fc4f51226159a42ac4bd012d208609f81a901d60cd23e3c4b71f990ce61af819d034a22242b98fd106711db600688548bff06a4288c2e5035d12d6285837f0bfe3c5a249ce8114ad0e163b6823b04a22d42191c32304650c36010830d05050ce619a8350861b17342d180d30b9a0e140df811502c6213c3a7876101ae124c04680211fa223fc80581e1158e0c342b18f2f06710c363d38021022a04cc1a684b50da60cd457b8d09061a382c41085cb12dd) (ReplayFast.packedGroup 6 0x16c04490150892169c35387268893168c04490150196033435c8a3303510ce606580cd00ba016c10f81c9034e1e9c2d18f3d1e2a06a422486cf149607941738338889307240d387a70b463cf41cc857305ce3ffa186c253099e0c3480a808982f60222186c21b00d23cf400b883b00ba094c78a84cf0b36167410d852701960334010830d0ada151c3828e4b13990c36267859b04a6416c290868508c6119418681750891133e10d80691e7a005c293825305060ba480a854302f60d2c7258d151e090ba61748283804217ba129c0d304a6008414184cf0dae405456a85a71de61d1a267c283099e15f455685a7037e1e42267c4cf00d2094c141830f111211fc02e805b08c6119430389a50aaa0d5433385728aab1b3c2b190c0899f0a0c10f80691e7a094c23f87a7099e0084272c73d098d133e02e805b138a15f4054905d0c3e15cc1aa44c798da356a23fc021135a3f5c48244498d123c5c1f38432873307240d381e521b20f8a141c0690042086c3bd85c684a701a461c423b8042337c699824d16b901a6034823b1fa23c2c1cc82530506085c222d05b070b00846a8435b90ee403c4374283847601a47e8839904a6089411d80691fa23c2c1cc81cf03a2328c4af85270b9e118a129cfd1014e01d42a5805d019a111211dc0d300d208ec2a5821b042a3c2c6148889061e1ecc78e82f6847708ec112823b04a6029c873827981aa06fc1aa425380b608ec034821f0a9630a4191895f111200f4127c1e507c61b3c525403d85e600f435086b11ca108ee034854b12be149c290859d0b36138406982191d060c8c2fa8f7f0b56118a034c0691e1608ec74a8a9f0f2108ee10c85a280d301a42d1422d9b320c3a034c069042e08b40ab902d0a860c6c7728462845b01a410d80d280d301a42d141d9819a1c52034c069031b1dec4114069831240b418d83212072087403486a10d9e0d543a781bf05e61a5a0c4c05d2072055c03a902d019a032c2a188ad08c501a60ab85a4804301a4010860e82671ffc44e82c518390456290859b09de13843ea85490e0d017e2358d02807b099c1794021807a04540c4818d00be00842ce81d906b63b8c77587e120ae065c129813306ae13320ecc18d00be0084034852b03b21df43f082170432073414141d9804214ac01e8115031a166c27781d9042e0a34116897e83b30084034803d031a1484277854b09c209e4295818900be166c11d821d039a396c72584c710fa09440ec423b849e3f0a0c4c18d007a00842cd859d09de04540c4835b1dd61df40d280af0a123c1c82582570c7625d20c4c18d00d2008411d904300be14ac0c4877d042e07343f082838f0211fc3d44189804200f40c6823b0a4213bc2a584e104f216741b0859b096e11ac82181888477063402f803d0042045411d828306b7152c1ad86730ec90d6e1b0859d09de22942438c9c8477063402f802104760a0e7719057026508ee01085210a5606341b0803d0b36167427781150a96138413c823b06a2119423084cd032a133a13cc3610b361674277905701663ec41c28832847f13bc2b6423b89be13bc505405f822a01a40c68361047e017c11f818d004200f42ce84ef022a08ec64e8f070a0a0d6c29e423b804208fc01e80690b36063448f820b06c204543ad859d09de1c7413c862320ae1c7c3a8823b1ee6094a11fc11500d208fc3ad8f73012908fe01085210a560454034803d0b36063448f860d04160d843ad859d09de11941a884e1047e0a0c2d4423f807a00842cd818d022a01a411f821d123e18341b084491fb2148410584ef21ca09bc3ea823a8893416c290852b0eb6166c2ce84ef089213342328463088e11042d484e5086511260b7809486b736ac3be405f8052017c224428d834a39b413e425380d2235c146413580fa3a1a01ec35b06c204d40348021022a304c2bf803d0a4a147c36986230702195201ec03d026a0c4a01ec5550042094c31d835b06c2094c010813500d20454609857f00ce247c30686250079094e09a8313022a01a4010813500ce049c3d2891f0c1a00f460990730c160c6c1298e810a86118a129c13500d21cd4129805980aa01643cd444986b218421adc13506b509e61b0862504f108b6187822d0636099c17b4135826a01a43074135831a112409a45558ef638a209ac18d004204d410c8fb70aaa1df4034882e826b063409a84498dae3a52129caaf04a62bd209ac18d004204d422482171f6e155603487d5173911260c680210a56049c23184490c0e3eb2224c135004214ac09380690aa90d4625b860083b32abc1c88c7a826b00840c68521026a085c7398fb70c2e3cb40ec428388c6181c18741d980d2076209ac0210a4e3cbc08a8135004214ac0c6821d00d2049c48f860d007a04540b1846508c601a46558127123e0d846d5826f120e06a422490d3078e07663ea81d8847f410c3a641dd8d2e08720c6c069050504d604a806980d208fc0c6406980d208fc0108115026a0d840538f0b0afe194c277889101a6035431b81dd037e0d42329c13504da194a428c07d046d194e010813507323cf4034823f022a41cc329891d1fd6230411b465380d2034a09ac069004204d427780d3208608fc03480d3002a00847f587f3026504d611f8069026a1b4c06985a51fd6128c5a14135824e01a411f802101a6)) (q (ReplayFast.packedGroup 6 0x1d3c2d387610afa1f6a31bc0d30c4b09dc0f186d304da12142d3857d0bdd1216312848504da078c3698277109e06443a785a70ec215f43db87290e951896312848581a609b42b181e30ce6158445286d3007a18dc0df848506be17f425887251356222406a82f71c8a028c073842e8c6f09b42b181e30ce6158445286d3007a12142fe84b10e4a0d2c4448d9705ed121613681e30d0a09dc01e86d31f66408218ac3151162229c24287e8828f051c80141e38e7a078c13b83848bc312dc2f0432585120c9400046038c06145230fc57f0e49009e6928d291a5e345c696802718a518465b6860f98ce091467741e38c4a078c444857f007a1c943588feb0946183a0f1c26d04ee169c3678a4b111226ac7d9803d1fd6184475f8f4d03c60d52308c26d007a381c7788f0b1f9d09de13b826d0c3e213c30846319fe61e2a0f5cc5d199207ac695461f8c3e1896066826d20b600f440d8029010a3fac414809707f605d447c461f84da22cc13b86118b3613bc129853e8c030d740d4427784ee09b4277803d203909de136860104ee05d4042859d007a18442ce904311f21f5a308c84f0fad09de300861104da166c40d84ef12ae09dc1a5461184da00f46518fd10692251c7858fe72095183e75f8e068c1b00845b08c57048a338a300c26d1166167401e87d684db09b42d1410b805e042a2ffcaf10bfe0e541c88dae848f33c463c82471b4917fe577838f15e5133e16e8120888b409c31e438b8efe118a13cce0304f238341ca8b0c84f30e241c58b1684db09e422286d304da17fc2be8f1f099d17fe4c4844484db09b422286d3099e09e2136c4450da609e401090430b4a09b40ab886508260e0c143451180423bba224ccf304863692222c03d088a1124010841304ae0e2c1c88865125e0a1a224c445007a09e42099043050e00841c18dbd10c90a1e0108286888b00f4839827909d23c2c78384f3128a2a7c3e38021088a11241c88d3718ae09746a9444980422aac572825d15b111160108c5d1a7a09746b44279807a034c61c82790a4a09b47f587f284f30cd461c803d068e3a5405386cf04f10d1e069907312190d066918c5304ba34ca19fcee71f0a014a19dc4f906d5000600088d303510c86010890513c2097c4b342f385e60d7c19183210bfd0bce1af82330632154c28842618ed60982034c06906750a1e2248d5284af0084564422f9d02392a0c4c85d068221e2034c347067e218a025c6cf0d1900f60c4822f007a14ac1128221061207240d381910e9e36d46838761050100f601e85a303121114117403d807a08bc0c4905b0a42213c2ce852700421b2c56d81c308c6111c15685a91d1215b201ec527045e3cbc01e82171e1601a40108ce1031208bc290903902ae169436786010095074e555839118ad012e69e8ad907223cb469b403d845e06240348021044a08742938521050e416c2ce859b129e1d3c30681d304ae00f4179854900951836010905d15b50a1e0c482250a42149c10e822f00d200841438ce100ea10b42d286cf1e5e07240d380210c031b2c272c1bf06850a1e69e8ad91e5e0e4469b422f81a6062601081890a5608bc14385a2845f06242958069049208bc10a8f0b1c2a34846da873d049f00843a3422f80d20cd40c4852b00b6087c6da8d0711122ccc140897509ea16dc61a418980d2008411781890b46416c12782151e163f44711855509ca0d122aacd3d071e34da272c38f19c6090c62b44c7819603344e28d2120a2261c79c42eb8bde168a127c22f0312168c82d80cb019a017402d80690042087c0e481a70536093c2b98f391a42131a127cf3d0392069c2d187a7049d0a6e48d87dc831308bc06580cd00ba016c03480210a4e148410d81890b3a166c14d835f0ae60fa442a856d0b520bac1a18c550eea348a14dc189045e08647858fd1043601a414d8e4b09c9150e01089ad0486259a272c02118a6090c66f4345804231741218ce6853700847258d2283130864785822f00d200840c48ce0845f01a419a89ab0492150c11787a709ca08547858e151ee23484198829b0aaa17ba1a1c343068a1f7a2f7c0210e7a292c5288d5a89cb01a419a8249045e150c010821f039a385469084e48b8f008445a422f84323c2c1174543861e150a124c0210b8e17bc12d8249187917be0108b4a8b9f31546a382cf1799150e034854288ff257c23f45c780423f522a1ce4b07db00846918b5d04b6314a1f4c5610ac63ac430a433580421d7462a8b5f04be3512129c6730a8e15b2034c06904a629e42958021050f416c14387471b69094e06983e908fe094c034852b050e23dc010833487d3094c034852b0042257c069828711ee0cd639e8d5a861b17ec090425394f201a6186825300d23cf41f48225044207240d381910e9e168c3d387610a861b3c34286890ac615542d38399202a0b6c19a88ef0696022c04683ed0025150e0e481a70ec2292c0f282db13450fa62a1859d04a6416c186874f109e064429380210ec20fa42b685490b52012e0258ada87d3150c2cd859d04a6416c186884f0a420fa42a18689202a0c34129859b0c62118a2a1c30d0a42094c42780210e7a133c3678355037e1b2a267c74f0322213c3b0873d1e4e008473b828915b511260108e1886730a641a6430d80ba094c78a8069061a0ce42d180cb019a) (ReplayFast.packedGroup 6 0x1943d985350c46019c44489ab1166307c7f583050e9a25d417a842f002e029c73185ab0e6206c20fcc7b300ce222418284ef0a621424438874c82670194182882300ca0c143d984ef1822410c2a140658f66019417c830700ce307c05b846d169200b4813895520162ccc0fc85ab07922dc4099446d80ce222403282f91ab61d345d190ec836323345ea406580ce307c45989ab11121dac0d88067111226ac4598c1f0f6611b45a4802d204e222c032900b092216ac7d0841f0f422312236c0671166307c3f983130c7218cc6ad881708da115443641b19c3a06c23d0cd590f4212ac1c48b63029e2f4217fc2c51ad506c640a8067116622240d882ff05f21f643edcb330b5a225c3a647d985f213d42e9866b0b721d3476c8d8e85ff019c44489ab11660bfc60f876b9dd212441f942ff902a06c417f869709560e3c40644ab900a318a17fc6330d0a1daa0d8c1b1126a356a0d8c1b105f2019c44488150f66356c5d1881703de1afc22b844108aa0bfc86f880f0fb60f5423dc2c317a906c60338889135622cc40a87f30c4e0c2c0d88feb183e263421782f68363019c3f988150c6618e444489ab116615643d98d5b183e010c40b846d08ae110422a881b1a3e1ce42b886ab036206fc23d8883101612ac6d187d89037356c503837c902f299c82885851a3d205618983070fe510be015842f00d9204e40b90de902314bc787480d98ba20265ea82cf1ad520165ed82cf1af9200e34188fe8c5b0d7c2fe85a88bab18b42ea41fd83fa391a3ffc9ab1f920f1228dc51b10211ef636687bc8ff71b34347461586be18523fac8f5187103c6078882c8fe73494695838f1a611fc66958d310712349a3f6c4db09ae14c23f3cfeb12aa3d7211cc13b047111b66a7846d0f0903c640280f110551f7e35585c30d39131640688111012131440142ff90160bfc426442f837e10ba236d0530a16110423647a18fea1e843fd47dd9a4a2f2c2028d2c8fb7315c62f8405174d0f6e45387bb07b622a23cec47f125209221e8c4ef0a62136c78740058f3a0f443ce8a6900091f5e76c827c8a37146c28c88128c1313d433b86088f9b135484b47c789be42023d9c03d00cd175631085a90ba91ea60ca817c874f0e9c46547a58042216a3cdc02110c91e460108d7a860b086c0d14129860a04a2031c26f00c510fe1e5843e8f17008467042638042098a328c5810ca10bae0e482ea89cf00342734781807a37d2149c29311011dfe5e58c53059e34d23becba71782091458f477585920b2c5fc476b9a46314c1648bca86630a7419840b5816a06a23b3cc571aa6097c5b0475d80422e9c5ee825f163d1d465e78c57056e346a34bcd5518ae0b3c5e744038e9a1a5c201880a8e9b3a6440340838026402c04147478266406239ec40110a637f202fc6d30b36017a0edc1db1ce51c9e1838d048e4b0c1444245438a8634aa38fc0ef0351172e43b85cb10f11c6e38d8bca8d2f07ac34b838310791a5e34b8d2487bf00440a183de8e3b1b4c31e432586ba010c1924715828e201a0facd31071e34920f4c13115ba08040f481f507063362261c29f11ce0a82245c05d0bd615bc0768450847301f411c440f9c02103c6fd865a8913130c455848909161fb20ffc1ff19791c1623186d98ac61b3c78b8eb11efd09a629586cf0b4e09a42d146b99dce305c7a9469b8d3606ba101c35f0d9e0fa42d241fd81ee1c6a0f9c1ed18a62abc0f98c3083db080c0f681ff03fa2b1234bcc7b03d2333a0f5c7f10fce07aa0f0c04903c1157e2af8ada8ccf022c04680128cab1f346464653863e1302318ce2f1a4623445e645ed823a261a2a1cd250706349a282c4b72069131e355869088e3342c1aa439b88c6181c66d43478c0e116a0efc1c903be0bae0d3839a853728844e4895a84db142c23841e3882e23ba01ec26d007a008417583470ac2158c0f1905b0536166c42785ef0a0e2b6a14dc2eb04da416c1c281e384da0d1c2b185610d9e0bac01e829b03c6150c1a285ed0b36131c4e285ef0a0a186c80a815a8bdf24dc64e45eda0b61b3c2aac02109cb169c2be874683c70bac136905b0536078c0108d3d09ca34dc1c78e22868f0bac13680210aaa416c56d826d05d6078c1a385550c623f442f7884f0322141c6dc85ed037e01a2318c59d09de3c2c284894e8bdf078c010855515b20bac136905b1a6e0e4469e4555807a0d1c272829b0a8609b42cd84ef149615b436c8c9c89cb0bac136904103c600844e78d371a7a131c1c18d38898f09b447d82ea868f0bac136905b070a0a6c1a3854305d609b482d80290042292c2f78d5b0086131a1a3c2eb04da0a6c82d81e300421554711429b85d603340f1826d1fa20a6c78542eb81a609b40f182490a9611fc01e82eb0d9e158c1a382eb0d9e078c32a42eb84da078c124854b08fe00f417584ef0c610bae32982eb09ca2ab2329c26d03c609242a5847f007a194c3678563068e078c32986cf0cab0924136803d1e523fac7e746318b3a0d1e2cd89431e1620dc31883468ca7078c010826d0492152c2b684f709de34dc2e38021065f0e3c6a140d18386034209fc333027e1efc197463786be395400981a901de0bda312c14121491216444876684ef205417f885883c709b424284fd03c609dc31284f71869189631b827703c61b4c312884f0322))) (q (q (ReplayFast.packedGroup 6 0x8a103cab718ba359c1038ade905f31846ba820715c10cae16e82df0656138c0d4482d919220a2415ce9b1c9a10ca056c0ad2139011602283c4905307a436e80648e170f140568aea8d331a8c38546038d421a621bac3750c05019603289a6903f05b40b081a8903700244cb4797890e1e5a40cceb10d1d16fe7dd8e4d0b7e3f7a195c1a906560f2225dc2a1025d04f609e847487e3192c2d941f787e237cc25d413f827e0a846f985b2827f0ccc09f819f1be607da032c065138d204e2a490a48a37146c151480f8a16138232acc8f175a053c59b41e98caa07a465b82cd176510460b48208865305c40b28410854f154c19480db054d0bf642682fd110920160cf81ab04d91ffe51b87d28fd31f0404387e88fe710a481a47b38f66254a3f8ceb10d191fb622380468fd71b3c478462b80f218aa3f3c0e709811f6622b837a8f9300f43d54735843a1cd23d4ce4b1c9211823b4ce891d1d1cd60f688068e4f117414484508dcb19bc2dc443b812a024c006843a8d67351c6a2865d1a81187630e87aa80f701ec1d6451580f606a2114c83104522172224c64b0695092e3548514848f112412582468caf175c2ef84e08c6f12cc3a644bb89760fc2314c00706fd011e02390be83c30bac0f0450f82ee02521e9cc6d0a1d07de07582a283e738bc1cd83d31a8d07b60fb81f303da2a9a30eced71c0a34aa2b2c48709c1143e724837911da143c17a427f8b1202cc13f44c595ca2aac12f8a8c8497092c12e8c3e88931124641447d8596367a233c6290c3a0e0425b88da888b029c2fa440390fe31e21e9c2c518a90f2607582a4868300841a0439b9c5e348a1cbcec3103d09de21190b483df1a741df41eb8846404a089c11306fd050e0a1863683d30b2c6ca41678f560f4c43541558b5215920a1c011028606a2097c969072d044e32b850a81e319dc3358614816f10d47314051833a1ea200bc17302ce06a2001c067007a000c1b08f8d0006005c414804313ae274c1c4838313ba410c46c4003802e20a401f80670052044c010801700ce03340788003025e20a4021904320b600fc01e80b70052255402886bf03de409c59985ad079234ac7928d691ad63e8c6b2865d04ed04be36a8f2509990146078801700ce033441483fb0006409c021803f019600a44aa8fe71e4a416c01e816308ce04f4797869310f6340476586e5121d000e078801700ce0334065803d03d6115c22c8051000618ec31783f5002e00a44aa8829007e1afc22c80430805014600b882901e200fc021802912aa13140788067002e07ac17c80cd10520fec36a84cd02ca11f422c812f008600a44aa808500a20e6c0f4881902aa1f221cdc7d9002d07ae078801700ce20a4021802912aa0e6c222863b007a201c40281ea898b1afc3a68d04888b005c4148043073600a44aa81e9100d0e6e0788017105200fc021802912aa356c31d86bf0e9a150a078c067007a14d400b882900860334014895500a211143938f6506261da40788f2508a6133435086a30fce1acc39a84c481e3005c014895500ce00f429a905b105200fc02180510736336c39a86b11b821acc39880f08e4f0c4c00b882900ce00f429a80430e4d111600b87eb202e11123f5c067002e00f429a87d99052010c6ad47b38cde121a3d0c16f02c606a239ecb331e7d0bbe1af80eb05dd10be2178ba68e3f211c075c0eb0e3d196e304856a81e32b74078440f881e196c206873c8eff192c243472b89ea16a4335856682870bdc0a18f4287fb2f3c1fe8bd688db2f442368d5e8c0338f42db851b81de03ac30082a0888b0c4c0fa42b5917a146a0fcc291075902061648080826730e418d833481030adc68c4017802e07e4222813301022d0a099c13300ce26ac0168b49002e3e8460f902518de105c80584d70ffe0ea20fcce1d0267111400a872b026607e400b854902660c1c17c87b3088a005415a877f20cd18f6366863c826704cc22280150e57005c3d98f8d1fb2206a099c1330f66005c033882b20cd0ad6827880f130504ce22280151a0a0c4c185863300ce26ac444813106be00540998bb1056a0b3c39544458266111403388891356275c15a81b0888b04cc03388891a560c4c4d5813318ba275c3198d6b056a1faa099c44502662d243d987f300ce26ac2228133005a005c3d9881b208a13dc53a8f8d06da37b476c906a888b04cc0168b4920861e8403388b313561fb43f887d9214e0c1c35886a308891fc60e188de8fdb04cc5a490430f421fc23ecc7b30e611dfe85385850ee62cca099c0170f6604cc0338feb0fda1dfc00a83ab15aa20123bfc13300ce22cc4d58889056a1ecc29a862f0f4207d6298877e82671ecc0fa80150fe607d4099806683eb019c0fa8ad50fb107d603388890f421ecc0fa83071ab6299c636845710260c1a0fac7a103e920ae2778e251822429a40dce6b1685204e0f786bf102520566298bcb056e345a3ffc7ff0759203e00a8fd9040915366f984b68523153414843d5903e0f5440e48059f1a3f6439847f39fb23e323d0c01706260c2c1af80670fb216ac3d090da8fb31ecc73247a18a9a1544487476b98d2207a298c8d1174e0b145ef4491856e3472236c2cf18b110be1668c6682671ecc09940178042005a15acc1f0ed6019a099c7310b56029c7c64065856a0b2c63840178266) (ReplayFast.packedGroup 6 0x29c74186690fad0a5626d82948037006c069422383862d32011c5530469006e011874f0322006c3da81bf0e720fc2011c01b0f6a022c0df82230e9e1d8439c87411eca1994110401b804618ec00d80d2863b02a47db86f080370c74011803d13b6006c10b84991e1e0c3c0c8874f0ec20e2c1c6878a87173b9c1c5449980463d440e183f19e5a1ae419fc02115b50c7600d8023007a276c78782170322062c4ab831d0f160e3439881e8863b1d3c0c8803d13b6434479681c31ea2404c35c8eab0d421a7c23c804f112a407a027c89508c1006e0698023042e013c796803d0c76119423190d104820c3c08f8a21063a1d8419f801b06921ddc34a401b88c628842328085066e00f41a5831b07e2110421984990036218420943f1807a0f94680873108250cfe1a683550532199a027c1c31ea20cfc796803d0c76276c1878eab009e0fc42308a2112b603cc2e0866714060d521f8c1c308a62d341a68efb06aa3d04219808d0116199c75e8e5501da165405385f50d790abe361887880931b3449783f104a9008e06982af004606fc1108191153e012449f83090d9a217432788870dfa16cc4ff4049869221644214023855e06fc1108a9f0046221482e84d51bed008e011822105b604ba011c2af037e2a7c110803d0ad60124184885d004637da024c2af044206fc0c8874f0e7201241878e3303aa0df44ff464f8f9e3f4412a42af8c9e217c18487171fce255c43d82210d9a0abc43e83e2855f088401e81d1055e06b4465487b92ae0644018809700ea3b8445e485f8e2e21ec1104717927e250c327803d0696192c487802104421b34184895710be25f42c184d9035a1c5c6a84943927e193c1a5864b03223fec03a8221085a243a378c0750de124fe110830f05b6210e01081fc8c9f0d5449f8fe712ae210c184863905460a7c1ae864f032223641994843908624fe1aa812e927b001c836493785b6146a49ac9df08a62a8a193c2dd064d22de510811f064f0c9c0d4402389aa13ec83d802290bf0d2c7f383550c960f8a3cfc03d0e61198e21984410f3d134e42f84d28037006c45b46618cc2198c6bf465f9aee197c6bc424b925e092a442c191110924be35186ab0d1924962fa8cd7063116462c88f448fe30cd44ae8248862b142c1bf42af89f61fc20d0c6af034211dc18a8a1313f60abc53d458b9e763a020eec1dd0449134e69f8d411a6e134c69d43818b160e0248fc4710659112634584490d25224e75887fa864f01f419388930791114684c845090ff02bc43f491d933206ba40bd091102d246e7e78470871b08847db838c8f0f1e1c665491789063592395c6a90d3e1caa40cc56b0f9a20620a1c35f02851ec60dc87b0922305d4507490d86420c62125c68d04961fc246dcb6918c5220e153824885630ac45e447bf839a3eda3dcca9d11b62b9a3acc883086512ee1a684ba8213248c0844081979a020462a40a181421d643dc435d86ba1efa208c095005e1042407c5a9101d242e0108784909f06b436e460589ea13f42f1453d8c0a14f22f0c4f50bc1123624687c48fe73a347f9853c821300bc084448985d607921e7cc5d1a7a0b245ea42bb879e1f02060c48910e502f660082bb1bc902ee05d80c101791df6010877c8ecf00843b343e986be0fa23b0c761143109de31787f281cb039413b433d8da20cf2329c69f0ca50dd62c28374864311fc1904063833e018a139c54f04e51c5e26e87168bdf38942f7433f8a0e0cfa365c84f0d9511a62348234913f022c44f457386be15ca1f4c6cf07d1045601e81148b330f642cc490980ee3062329c6ab0ca5096e12d8c56920b0a140368d80902714540a981511645096e69b825b16c11dd67c981828273206c09c8b288e83040407f80128a2b2fbc6d0814f16e5030606080bf152912560e08910854f152c6ed8f7084ff0a9c0d740b7816e09fa1a2c3451a79100e4698ccc81df0a8c15080ef1dc10b3636884950e810b067168e1484e709cc2fa42bf9026145457542bd839a3922142c2cd057a0afc1428bac857f0b0415f8bbc859b100c3ba8c85059a2eaa23ec47d18ee0b041628c8c9207165c086447d98ee11f463f48fb9c4e1d1a15ec2c3057a0b1460348f781d60a7a0b3c16710e9190e32187d2900b065c40248f19802323c1678de491df0a84476c35f05be16a246fc707078216141bf48db859e2aaa46cc309044209c414048d7815a1a743834251991e09445c448d3977e0b3c61748d18da23ac419e40bd95c202f45b344079ada2f642038d78919b2fb4187441b8836385a465c2a3025d23060b5815f07f522f614f812e9173002c72c48b5973e1182458c2df063e06ba456c0ad078917ce2f9810f172d0d761ae829e915723243d648a998da22861108312913b1b448094833879621aa057c833015e02cc1bd489588a63ee2448c66b0cee12fa447cd3d111735ac1658c5c8e932b1c16d8748910b008c11047498e9207f2106c20d04022aea15dc2bb1b1102ee6b28b9901762c3a441ce9b03f92206083812e90ff3b8c21a80c290e321c47c4487d9e2604ba43dce33025d21c62008d4c90cb103c436486383a209c449b485d84420c2482e485b9192203242cc2db13610ace159808118a115362a685e690a70b8c18740b580920b8405a47d198ba1f445b2484d8392069a41ec2210612)) (q (ReplayFast.packedGroup 6 0x91c7b990a90faa01942df86bd05ce1cd2123c42902ea00bc54381050822091c229811f119216fc0324247885205d47b4802f020a10440d28a871432108c0b48f8702ba155c32f8459099a091c34f86a305c229bc35688e90c620e4a32fc42902ea232423e84631432041420881a5005e024c03b88df06f62a04213863b0e95091e3bd82468c631acc330865e872706244208f8110cd0ae6369898e83bf05dc34941878d421aa43588186820b021472f8847020a21a401089e30572272a085c4690e690416082835f03be1d3408289eb0216285447083932195077e08280028217041435786a706c218c40ef4105834e072408590330f6a042c3178429206613c40d381c90d6a00bc10e81050cca11947a390488f6b004c10e410ba0661ed2082c02f020a22e4009810a8f6b36440d347a98042230c5b3825f1aed042e06680cb02162134234479b884e3e823cac4f5063a22423c7c0a7034105f6305885102f90e9603c83a4817302e440e478980f209cc01180d88eff04ec2df832c8ee702bc7ec43c1877e09cc1e0474f80360c4a38fc01b0449185601e8e4b060e18540e68df28e2f03ac152832b0ec63dd2195c46b06551c2e3b18ee08df31db431546c58c4e1182361c6a105be0d7235ec4bd00ea0b742df46a58d0610844a584fd1496151447984f50c8a16e2194ca1906520252022ca571fb20112334c70b14e91936322868f0ad919162a387f887470e8c28481ec8c6f13d47b586f9089a23fa31ac5fd0c7918c600980668c53085400145cf8d360c52261c77712b6130a217c5cf0f2a10ba0c3c1af0b723e740c346238b6e14da2f6c92f130117867b485c99e8e11922e1c5d3148116b600980d283bf0d7c81981df0e69012e793804a8b331eec1eb88a68aeb00f478380670e6915be49182a48acb192c3e1453186ce0da426a862885171eac4188877051621d2136c44704d9123e305848e89530c3c3c4831287df1a2c1f786470c8a2902247c13502fd11a610f800287df16b434543b58bda38ea1d2c6fb04e606ba1d1c1e70006051a0acc63302b10e2e7cb800286570cac28d43818d06178218ec6cf09e219ac2b0859b12421592186ce9b201a3f12181c5891cc610d473042ff846630e2177c57f0df10ba6258830c818f1b144ce818f018d0a2e04e85750516166214ac09f0f1a0ed43734291846a11c20fcc00301a5068600180d681b730e409980db053d05567af82f082470c0c40341198c6e0c1a009c00300ba048c294836b002503261c5845c8027000c0aa812300260324294803d02321cc43f0803d1325046601e873111890326091862f0192004c0018155043600f43988119019a032c04287471a1a1a944348a6b057227da08cc03d0e6211f2064c0130006055410d803d01161cc4064847d14a61d1a064c62f0245004e091862f0232000c02d80c9002642444e040138006017409181190192148c0668f8b00b6004a064c119019a0214054871f000602a402d8119019a004404280c90246017429481f9214e42dc2b784551fe2347c10d81a11f2e03d45298d808343048c31a800300b602a40668011010a03240aa821b05221abc47c85c314820e8c24781a08523000c02d80cd00ba06a4148862483f31ac458587de823302a400181230a52148c0aa805b00ba086c4d588b301aa06fc14a80110c5e0bbc34e81190cd2115471888df0d461ac40fc8ded05d1046634e86b1002202a406a81bf1356000c02d805d08ba04641f78d490fbe42b471884a910c90bbe001812311660a540088d1f05de137c29f864d07590bbe4598d1f1482154429f42958006086c0aa81230a460a542f542e980420d543184295874a02a406a81bf007a399414a877312561d1a14ac03d1cca2312091c03d02aa000c10c821b02463edc7418731004220fc12ccc5d05fe34aa091c03d13b63c3c0aa80030432016c10d81230e620ba40548e15063a237c12c88228247048c46241558006086414a82ef15aa11a429185290daa188c4598b05007a30e42d4838102a9122e344889c85df0bbc04587b5091618bc234c03d13b63c3c234448b85de000c6639043182e086c01085310a850bbe00185eb00060bbc10d848b0c5e12ec0bd8177050912ee2e480028917000c02d82ef1e5a017404b80cb010a070c250817708c223e475a42ef9586070c001821b0432032c1778295007a133434f86a70daa208410790d11e5612ea14ac1c30006086435e87170196004402d803d052a0d8474190fb01d603b435886ab0a9e122c52785c314821b0c23042958e2e000c35e8011052907ae0f58106852b00f427484a320721f3c14a471780061af400881c31d8e22cc38b84a311ca08d238bc03d0a6a1af400889db03863b1c11a46bd80ba402c2f580750b5511a60e1803d0a6a017410d89db0d7a1c5c06584610e9e0a0c1a0807508d11d3e01e85350432086c3d48717807a276c35e904308a642dc361828708260e0c3cd46c388a6032c0e19043007a14d402d805d0436276c10c903900ea13a43058013012e3a0c58182ef094220fc4b546bd838616ac76385f51871131e35184c6857f0efc1e281a5057d1ae60d782df0b65199645a80608c9f13843bf860a808b417402281e48b2b010c7e1437586ea1b622a9c78f019e029c18c449985c624721f8c92b12350e3621381068717) (q (ReplayFast.packedGroup 6 0x15ac0288fd1047208d47b88e4506923b7c211881a80a315ac4af8f4700a204d433884a504e2165c44b834684e3029c7a381bf04e222dc22e413580a2029c2b5895f1e8e06fc14b854b05a619cc09a83490352328c08f8463112e154c009800306122cca028c56b014e257c0df82970a96014415782d3069223dc185874d1dba038424780091036109c7c180278042009a169c0a70ad606fc14b854b1fda1a64651889f04f90abe15781bf1946227c1a486991d050abe053895f037e152c5f88fed0716004c02e805b03521b6c169854108961154494830f04e211a2028c0a70ad6257c7a381bf052e152c34484a51e1e0abc38f805d00b63e5c22e81a9130e3ad409c8050855f15ac0d68689014e257c1578ca3011a0ebc3098a7719710abe0018a3e8553029c3eb429789ea264a148c63b102109b636687f30f79099627b892684b72fec1c78c0284a30abc43a424f8da2165c26642479f6e144c7ec41e38ad606b449186e10129069e0108bde833300840cc8e1d042a011c0b2803d1ab616540218c27150238742108d5b149629447db8fcf0d2e12ac1c787d08337107c64c4199883e011c1c241658296158c0239025044208941b580070d9e169c86090e70bae0a0416d81e282971b3c0238554822b3fcc231406f95020882034c57d049d011e01e804700d201bc707804700de1084034803d0a1e1d6c29084ef012a191427e84a1022a07a2037c069010a011c826803d0a1e23e43ad852b0a4213bc2cd859d08ca118426586d900de186c04a80930ada111c30381650052152c7bb8e4b061e06241c3406f897a112c30d4069808e14ac01e806900de0d7c0d381c902960c3c10e414b91720aa2037c04700d2108c29584ef0b36167403780e70c3637241ae406f8a56166c2ce804700d2108c1c0852109de01bc270897b1e2e186c0a5819908c2181c1878d80833305e41a9414b9cd22264257406f8a56011c034842308c214842cd86d909f901a6023904d09de01a4010860d13ce096a034c47f008e01a401086a5163e2cc41678b6c80d3011c03484ef0fc2279c2e3406988fe011c29084ef0b361674010861b0d4a066c270897b0a921df430780250e461cec1678c5b187a01bc1d987ed18b1011e023800909de0034034852b0a4216740a58631048e13844bd8f170a92099424181990b5200843f0834500e225643d042478b3614840a584fd00d214ac38281998042275a0a5c03d09de148432280470012004400680690b361f5408a9083115a13f423f84b4808f01a429084ef0b36167401e80470c8a066412384df09fa094413683ad02961f5414b870704224264402414b807a0254318802116ca052c3f4426d8b3a13bc290824709be0664034852b0b360a42123c03d008e025427785210c8a01a44bd87e1022b04540d5826c83370084190846b03f9011e034852b08ca00f4277852100d2011c270897b0a92066c123810101fe235c1a8c7d50fc1066e03484ef0a421914023819b0e020ab478b852b1e56110a136c2ad007a148427784e10a92167408a87d5033e065c1368210833713bc29084e100d2416c212819b022a0a3e0cf819702fd066e277836b0016166c2ce87470f5a23b41ae4047807a13bc29080690b36167426f84fd07d609441d68349008e08dc3ea819b06a2416c1b588eb000e0a3a0cdc2470fc1011e2cd859d04222704383804708820ddc25b819f032e1d040cd429189c64264231428f807a148427780690a56166c2ce828f012a416c042803d09c21194330874111f10a3e034852b051e0a440c2874108c90a46034852b08ca0a3c29084ef09c20fac14890a307ce0e7422843518e020d42148c0690a56118a147c52109de1384034852b051e0a441f883e708c50fc6034852b08c6148427784e10b361674851845109c60e761be856d052f166c49483ad13810a46147852109de01a4295859b0b3a116c851829706950a3e29084ef0b3a06642b682518cae19320ccc069017b14ac23240699ee600f404a859b0b3a13342778521033214ac0348461017a080c34d854b0491080e2778644817b1674266819900d214ac2908f730b36118436c835480d3167426681991ee6166c1018069017a12dc2358021051d02f62908f1706a901a61018f730a4200f40348f17068602541288d4080d3080c31884530b3a13340cc81931ee61484277859b096e11ac20e88d100d20a4472d80bc852314841a88dcb073a0e0c1bf8dd484073dcc295859d099a066432f86a904060a440c984ef0ada152423c864285231e5419e42038cbe1aa42ce84cd0332064c7b9852b0a4213bc2cd83550ac23c5c101846b1232392c30e829107e200241b583508c3b00f47b980950b3a13340cb852b0e321872330d05b07260d4232fc4ef0a42167426681990b3619140d744e3a156138c7534631804235922dfc4291962041c7a388fc87270254123c423048e0e4c7a38f730ad50e4e123802f0126108c0828a8702ea10a41c986fd0d32420c3ea85bf035a20a22dfc42308521a6437e86cf0fce01921c9c247005e024c03b8105082206945438175085213f42b590a90faa0e4c3bf88288727041420881a5005e024c03b82470ad642a43ea8a4b1f7a05a40ba8429083617f4369862d047e1c7435e8064848f00bc0498a8100ee108c0828411034a2a1c0b481750852) (ReplayFast.packedGroup 6 0x1bea200c407080210346b943898fca1fbc1c487ac820b1f8450088c4809f0414027419d820a067203ec10500f90ece08283b2873b04141ce460d820a1c5a0c3c105030d182608286f88be3041438f45ef820a1d3a127c105049d17a6082879486eb04141ba45d7820a2302194c10506511756082862a8b9f04142e745b9820a18da18ec10506390ed608283b48037041400d45b3820a193a15fc105057d012608280488b53041435c4315820a0c52193c105064d0cae082832a8b2f0414492454d820a15320fbc10503ed077608281dc8b1704144584567820a203a2abc105127510ee082843a84ff041413f4553820a1e5a09fc105027d1506082881e8a7f04143f3453b820a1b92282c1050a090abe08282ae868f04141a341e1820a0782089c10502250b4e08282d2879304141e440eb820a03aa00bc105002d0a76082829c8a5f041439543f5820a0fd228ac1050f41142e082865a80bf041402f4501820a1b62276c1051251139e08285d4856704141594001820a00020e3c105038d138e0828854898304143db4241820a090225ac10509690a260828288897f041429d444d820a113225ec1050ec1014e08280528977041428544b7820a17c2257c1050b71126608285b2890f04142d4447f820a165a23cc1050aad11ae08285408633041418c4467820a425222dc1050981110e08284be886f041425e4425820a1ce220ec105090d03b608280ec87f704141fd43a1820a0e8206cc10501b110460828eb486e704141b942ad820a0ab213dc10504f5083e082820e835f04140d741a9820a06a2205c1051d1e0e8432b40bf881602fa204c1b91ed90fce0778c9a87e3418c3eb43e7820a18221e0ced91e7d0cde082853e866307640014279925608da135c8770f5639ec424426388aa162a12dc5590b4508c62d18e2684130414104422783ce000c56340f59fb238541e040bf8812069a042c021179900565ff80bf002a03d45fd4015817e005404240bfa0b62c945e68bff017e1ca43d5401597f62f341c8825b07062a84023801517f903d61c8825b00262a82042cbfb179a23a4609839104b60e0c550821917fa3edc60b406380ce3542011c1050196029c051803d07ce09cc2228023010a03d4031821d0f12276a031c03d014e0f9c13984450146008c04280f5034a018c10b822712ea276a113c105007a029c1f38273088a028c011808501ea085c118831b068214fc3bd40f5820a0fc2042c3e7088a136c0538021014a032c0518197033e02141f980f518ba3194631858f044e3b6c131838f1b66018a131c0cb007a2452113c0a3014e02941f98227004202a401e83370662098c110870f100209ac41340f587ce111426b84db014e028c1188021019602a40d28197033e1b2c00e8617006209e48058427082e097407a831b0edd0cc6082844509b6029c05180230152065c0cf803d071e018c112871f0662126433d891287e7079c4b68ac687e314fc29743e78196095c20983e707d70e4414343e79e5a032c12b8413072a1e42082c02102090c860e48734820b0414499832112f2278c16789668643272c15b8966820b041419043e3888242fa1d9c4f51e0a16e21d7c0a30bd6000a0cdc63b08aa066c1d783b31c3a20e43e6905087670c2436683af0766129434686af083e3c6c0248b6a83370ebc0cd83b38d9a1a4c40c84f719321a4c366881909ee1f3422a905110710ebe0b285ec875b10840ac40919ea202421d2cd5109da2b6a1cec5b709e218bc2f485e2833b06740ca81a501d60b74770829e83b304140ec438f8f1e33120d5c1ab07490e2e0828410870f011c3f54385820a139a1c0c105086d04d6368813486ef1b5c73b43618d621b0a1afc309000506ee0dd87b086a71abc3294045807a01121a3c75f0e4d0cc641e82248607236411240b586be02d2169c4f108cd0ace27785ee855f19ec3d9429d837e261a14bc79d18710a3626f88ee848f0cdc15940f189ea03c211cc03d008a39a464d8566846b1efc187422b8bb63e8a09ac64918e903262d380470b4901f61198237051a18aa027c01b061501162b580450386013c3c7804f008a029c2a58f0f06c20a5c38f85ab00a301d456140458042013c028804500ea252425d899309de3542022c04f00a201141158fb10f3e1ffc1a58d3c808b034c009804f03f226ac2b580a706c20a5c03e84d509ee03242c48fd90f7e3edc022830320a6111c48140c98b76356a03ec1f901a617ac070805b00ba22244d580a706c2152c08a807d0b761f2c43182a9053a239c064407d8c960d842c4824712520cc4872404f8ad6264c15782390a9608d47f5813500fa385479b82970022014426c84f705a608541a38c2907e60c3c510804e868f13dc15782390a9608d414b81351ee2192c0088e1500a21a64153868f0da211941f986630a021e7c0f442d3855e08e42a58235026a0a5c008805105a60fcc14242d389ee1364009854b046a01f470a8f371ee2192c008800d12be19fc61483f308d20f8c740804f809e118a157c2390a9608d409a82971ee2192c00880510ff630a41f9884284e3204c28a8b7b029a2fda09ac051026a3c6c34482a7052e08e40018271042a0a12138c00300261a241af846906120b7c2cb8127085d08e67e880d2822b426408a41358a9608d40088689125a0a9a028c54b037e))))) (q (q (q (ReplayFast.packedGroup 6 0xfc052806501b23da412a881b0c96191c11b826081b3006401f8065014a0d240bc85d11f46406c32382ff069202347a38fb100fb389c4624065807e178401f801902f201943b48065007e05e42e8816b0692029461c89db00f9019600c803f014a0d240b58221061e22341708319187100fe00c808d1e8e0374032834902d6057c33f8673035200fc06c80e1045903660d4803f06123eec06c8221097e341c46480211d710366023852916220362032c0dd0032019407f86cd0612039c24381170442011c7874117803203fc0468f471f8628f40b2819b1192008444540ff811a006403280e1044216547a388b9061e106c49c40e1808e1ff201fc03f1f85019600c80dd00ca02347a38e33061e14dc17081d50a821a641f481ad1059019600c808d01ba3d1c18480e701c213642b18e4d11920192073c6030bf612940b68161147a11e2070c6cd1e1a3d1c24385690a3e05946838a3d08ba41740f2828109ba11fc31840dd86de00640a58f47011a23240d2838b00d605e4010888e80d7023471b80398042193a00cc06b003200e406e80e7069205d40b5815f0cfe19cc276853f01fe06a4225811701c220dc1768608822f186473081e1023103fe073834901ba0064035867f0a7e05d401c81a500f218ac30c407980f20382073c0dd007201ac00c808d022e03fc0d2838b034a092471b83ed0a9601e42fa867d01c209bc29b80e706ba1afc183411782ba04ec3f840ff8032023407f802f02d20e4c23540ff8072006406e806b07da03fc0ca816d0c061d3418386bf0c7a3b2444b40ff9e8e060c10781a9165219c433e847f089628f4174845e81bb00e40358019011a3d1c2a280dd0d32143c252816d049209cc09c84a3085a39cc78785e881bb01ac2a286ab0d461ac401c8019011a3d1c1a4817501ba03fc30c83070c7a107415940ff80061514358802115ae28d483a8fb703da001412c40dd80423eec3a68e788073006406e86b10d461aac07f816b02be00e40d28117034a1ac4001830b05ee039c0d1802116e2354208bc27503c100e600c815f02d606a418582e100d6045c01c8290822f089c40340ff81ba00840358019011a1a641ab8e2500c50376035801906160c4c2fe86cd112e13b423f864b0a7e03741f482031c6e076c44140dd86260064185806b0bfa13b40468f4701ba05a446485c681bb01ac189830b0bfa11fc366848709da0064046851f1fda0922035c019014a01ac06e816b02f2174461c830b0626225c366840d05c203fa06ec019014a0cd2035c019014a048c4114019804200640fa40398b36155a00cc1a301ae006436786cd0cfe00e415a87908073035c01c816f069200643678021011a3d1c816860b09be07f41e4826f0166089c06e403981ae006433f86cd074e1d741638313104500660d0802101ae0d240468f470452006401c8f71128e01ac2c480dd800a2032035c0e10022003433984ed112e20dc22d83650c6d00e601c80190342008406b85d10d16077c07f4039803206ac0d0802101ae0d240468f4702e61a2433a8039121a15740d28117112e0bcc22d863680732cac46488c4803308a40d581a10042236c00180d70efa18441688021069200640fe81df059e234c3bb8b31187a2aac27f8c5f00d600e406e8fca8453068401081df044d06ae01081a1011a035c1a4816f02f606ac0efc1fd05b607d20d5c227004207f40fa877705ba0ffc21b820b0866202a0d0c021061607d2086cbd918c20b3c6bc40ff8d520c8c0d5827c81af008421740d590e20ff47c4408d837e02344d580d301aa16b41fd80a901ae03fc0bf8a5f0d0219d4144841081ff06fc04680d5014607e4069805d13560fec7188537014e22243298319004208a467340d7837e023406a80a303f2034c02e89ab07f6035c36d87410065035e2528368814b05d40ef408d81ae023408680cb014a03fc72e8ee7067d062e3e684ef1fee191419b40ff81ae0294086803d01fe0df43e6802281ff035c065808d0ca6402c3a590171eca03fc010880919d5035e0c5808b037e068406b86530bd603ac29b81d912c208543c344118042356a0c5c1bf0342035c02d808b011a10447cb81d91e8e196c0c584a508b9196e0df81a101ae022c32985eb01d6076420986850f5904360df810c8ca706fc7a386530cb6043605481a101ae19840b1817b00b602a4045808d037e17ac20880ed11be043432f466180b602a4045808d037e07647cb84110316237c24e865f9d52340426d90508cb73d1c3cf465381aa02a43cf464f8d0a0d240d6864d1e8e2322326ceb918ba1b74404461180421842117c1071e8e08bc22f4637860e1c6a01ac75b084600d230ec69f0d9e268a2f4c56b0ebe187423245558cd60eca101d05b0405147e1c981088407080c36985548407166c19b851f040503a6074802f1e4205740b48667201604740d444e189c2238c2f444e1940e13822f4c5e90cd60dca270c8e309e23fdc31b84e08c8700247cf46378a8e0dca318c1851c763be4228412580aa10247b081248c571d344ba83068c3b142c31e45d5800606fc2ea43f9a1be2c641fc461b9ec63a3a30bc69f1345183e09380c88bab034c01e856b080f008c06b440197a603e43f140cf88d600ac01780ce86f70dec1bc800f1e8640221ffc40708022f5c1ff81a687e307441f8440d8baa) (ReplayFast.packedGroup 6 0x64342866b0cee14dc153823700ca06bc808881a80cb152c27a86b10b620fc44bd403f8042006400e84f50d0a02347a3803f00ca00bc84780a51432248c1c58093034a048406b844f0d6242641e3856100f9029600c8065003a023401784f50cd619dc1c5809301ae0b9405240d78a16059440d40a58bfa099c17685610886087a03ece270689019601f86fd00420234491801d00321a147a18038807f006400e84f50cd619dc7e88ca30a961fcc29b85b712f616cc0e8853d0e6500767a388730042007403e803f014a00642098d6500ca34f420c83491386358c76e89ef1ac1020623186070101029604688ce810319ec33781ae803b0074850407d803a006403e86cf203614144c0407d8b9201f401f801d0032023436685d90ba61594040866f0c8e3ac40c283f111d2029418484990071029632385c30bb23ac410f822503ae309a040c019003a12ba03ec07d0b7e006203ec019003a023451e8fc3044a087428482d3217901960108f9a807f0064040801d003219e433681af094a023450c803f184e0894110844d10a5007600e80d717d602940468f4700fa1ac41d0857f05fd007606b80650a06006427886ab0d461ac400e85db0816110a00ec01901ae029403280d909e2007206cc4c702ea008400c808d124605243bc90dd01aa21b206bc01900ca13c4343808102e205dc3c5801902ae153c0be86231db102d60aa8e4a814b006403284f120f215f45e34065811a00640329079014a035c7198225016a2a0421640d7811a019405285890442173405ac0190b6e023437e88b90549029605280650b1214dc06e40a580ca006406b84d909f2036405280db02ea02d206dc0d9014a05bc0b180190b0a160432b90790b12036c28a885701da0fd43bc811f023a424418781dc81b7006404685850b02195c1dd87791246437206cc58902ae1bf4046856e816b00642c285810cae41e40108f47014a05ec06a80b481af00642c285810cae41e40108f470d3a16d42db80a502f605d406b84eb01a9035e2db8021016b1c946588814814b008426381770071019604680a500ca361a052c065043e02945f58a3518710196032808d1e8e08c446240a580320206343833480cb008400c808d1e8e019424e84a50d0e266c215892321ba02040ab8329033a00e2040c57f1c4e352c6b18bd5080a21b2032c6ab00320234263816302de01942c1859300d62232032c4c702de058c0468081044201944434081811a131c0b1816f00d70fec61340658442366421b80b4807f0dcc28240398102091c1588ba68033008401c801902f200fc0f940498dfa206c7e74019811a012400c88e9007e07d200cc03f003209a401c84a50b9100e6024803f003200e403280a50d9e09a4035821f044a010406b83990aae049c0fa40d781b20612052c039007e023402480a480cb00e401f808d009200642e886931e020194052c8e903e900e601c80a5003200fc06d818c8073035c01c869901ce00fc00c808d022e03fc27785071126038207fc0ff022f0f141df8e37005e423a07fc21f044a01347e140e7811a012406b88e9007e039c1a481f281cf3d1c06b808d009223a471381ad0c99035e01f8019011a01ac10f88dd044901ae02387688093012401f801900d61ac435185d10afe160c34c80e701ae3eac39081cd091e213c17840d780d600fc01085890afe02347a380d71c96389c69540d78ae206ec59985171c4e0fe4695406b8092006406b806b01fe3d6474740ff809200fc06b806b0d9e039c00c82691e8e05944bf81d10a02117a073c64b0a71035e024803f00323eb40e68f010c060d244bf406b807e02347a380d7069201ac7258fb11c4e0084695406b81ae0d2401f804900320234366849901b613b44bf85fb0bf217dc0e78a5701ce01ac27b82251f860c5a035c049007e006404690e5033e065c0358225184e05fa073c34912fe01240468f470e5e3984455806b82ea01aa06dc6cd07dd035e02486930f9a0124301803f0032035c44985290c79035e72580210735012600c80490d9e02ae2bf80c8809302ac7318049007e02347a38e2708f902ae24e86ff1dc602aa024c6810d1205e41a4803f011a3d1c74a8fb111f500fe0468f4701ae0d2406d80491f62389c010803f1019012604680db01ae23a40738349009200fc7a3880d0fea389a073c0db01ae00e6046803881bb157461c4065838e1da44c04049807e023406d80d7069205ec024807100ca1ddc06e80e70f5e3d9420740e7841610ca06ec0d7069201943bb804902f6036c01f808d1e8e037434a877707fe0f6c40640dd80e2082a024c0d700923d1c519851481af00fc06b40d981b200640b28fa9011a248c36786030d323c3448483f70902242c01084d281b7006404686cf007e3d1c06480210afa1f5440640d98d9e006406c87691d1212e206cc6cf0bda2c042d04049804200fc0468f4710b6036436680490c4e121c01f808d1e8e158c1018185069219cc27688a50afa3dc41a840d9809200fc344842e809318ec0244065807e210a024c02100320c2401f80d903fa1b340328499009217442c1817b01b50366366806500320c2404680d9053e216445c822081b300fc0fe40658c9618fa01fc08d003200fc03280dd1e8e03646e8869281bb086c10a86cd0f3613ec06c8595049503662eb8fc280cb)) (q (ReplayFast.packedGroup 6 0x32ea05fcdc31c3602fc21382cf183502fe1b3836903f6135400390551c2102f6002856a816b14cc00b852c815b0f2c42540a5822a06ba04cc2710fa5023e0df8f870cce06140808774809304440dc80550091020600b85a280d7084c0e48ebe80c33f942b0856309ba15543de40539e460cda024c3cd0529011e2c18587166616f427a82ee8077011479f4039802e0882015c47b1a55009608381bf019d007e35186b1090e3c3a00cc8b90605005e00b8047003e00940528098802f14ac015806b1226006403082170076005c023803d004200e404a808f1ee6056c7db8e7709d2187200cc03d0032012402982c3056e00ec015801f004a149c29580df0f0e0e445744053809200ec01585270a5601ac06f805280d700f400c405380422f2c1558bc8807700ac01280b50b7e1cd2015c017008e00f4010802b0f521e946308d771af209746a081b7059e2f62015c047003e0094047802b07220262015c02b002e00840478049003e079c01e809514323dcc02980bf05aa166439181f50eb210cc381821705a240ac201803b08d90126010802b004a0122030c0171dfa00741c3401f80c200ac023803d00421d9c143892318ae354c12e8d3701ee1a5c00f875080c300ac023803d00421d9c1438bcf005e2a1a029c52b007a0e4c2324017804200ac012801715b500d624f87d4802f011c0298521007a020400b86cf1cee018200bc521008e00ac02980250a5601ac7de8421084602f406b80350772005c2174035807a42a4210842303ea10bc1878035069a0a6405640d7884610840fe40bd807a10547938fbd010215f4256849b217642c40e2846f035101ae290804700a601ac040c3771ded014e05e802b0dae035c04080470a56183c2658377004a148401e808f15b63b9c1bc844100a6001c07287850f760f3444d40d7808e00ac05e852b0dae183c1bb8025007a001406b8ba11dce2b6a06bc02b017a14ac36b860f008e0ddc0648e95004a2b6c773800d094630e205dcbdd1afe0b3c632402b9e5a3a8477f8d8d1b863974004802b008e3c9c457876900d61b5c4e88bc30b4a128c1aa824880d700f4030c7d5011d00ae0238f27007a1da401283770056018443983d7011d018615d89010f3212343e0402b81761f22012c21b004a01ac0308284804b00f445c802500563f0c2eb8102804b410c10c821b008e008406b882318721d743b382c100d60e9c012872305861cec5988c5b18ca0f841d88c1718b20e0c04740d7807a1cfa030d0430436008401e802b01ae0184021854281af011c10d88af0a5600f406b408f80423174023803d0a222314543802f011e203206bcfc3118e392a06ac95b061d02d672d852b0432011c01e80b5072611941bb8c6d15b61b5c30740b59cb6086402380990ece02961c888c481330084262408f808e14844578c5d17aa0e74248406b814a01ac023803d0e7e0cd2035c305014a011c01e806b011e208c36b8098811f18bc4988305107618bc01e806b1c9602d2035c0291502023c1ac806a816b029402383051045029618284f10c5e15d204cc931060a18bc27880990d6215ec2bc80b48133032400140818a561792024c1d318b9008e01184d509e217642ef830f1c660c4c04682df05ba016c02e80490286070c658404980ba02a48058a510532130c2304023803a012401185b70c96134415482a500223de43c54023803a01240118081019a0cd2040c0810d9a1a8402480230386065404685b70bce10641ce84630a0e2092046ce331141020600e8049075a1a42024c023032a064c00e85b70cee19ac02280ef06660b7c16d88ed0eee16a42b3845111c6070c04c80cd0149008e00e803d0b6e020401186770cd60114024813f11da0232052c2211da10266069835f08c5023601e8568804716dc040801d0f1602340d2802302660c62046c3270c01020615480a7126d01f616e83190dea0c9a024c69d01520caa00ec66f0cf61a1c00e8049202601f4258808080fb19ec3438049202600f400e86850cde16dc527807d0d3a3b64046822b0c6611741e981cb1c92098c17580991e81023623184650e5a12ec52888a907a501f62ec85df08c901be5ee8bc1049a2c7a032c0d5080101263428019000a04cc1a5401d8d0a007402489a906361a14818823b0cf61a1c80985b70546003c74d8a770d0a19bc725822b0bb212bc34e8346809316dc4d4831b0cf61a14337801920620124725874d0bb218bc1e0803e809340c4141401d935204cc00cc095000b012400e8019011a3d1c032834900fa3b4403785a30006051c05283071a5600141418fb111e902962ec85d30a7641e476c80050aba104a03ec019003a0abc032406f98260abc17d406580320074768804900ca0c1c1a04065803a000c00c8ed10c5e1c52024c0190d0a19ac33b8683003a01940c28e3b00de0c2c18988970c5a176c2c98e8d147a01246d686df201101be00c86850d0601940c284f50cd610a40c3806f0ba60ecc1f3406f80321a14032801d060e0fb2032c01d00060064037807d00ca0c1c25385fe80fb006427a866b04062c44257406f803a006427a867706160c4c31682030ad101963358677063a154a01fc21f044a0104244401d8032007427a86850cd619dc341808d007e0614124854b00ca16dc71f897b01e2140c286853d00de128a032c01d0a96) (ReplayFast.packedGroup 6 0x20e0328047007a15ac401889c80cb011c01e856b000a06b41af845900c9011e02280bf0492011c05d80031c3a02fc18789ab008a18a4582803d0ad6001402d801300ba0d2c33f867308e22bdc2c58083024e0e7c1db8d5a808f02fc4d580bb008e00f42b580051c3a01140d6835f0bb60924344882b08e102fe05d8047007a15ac002800300ba025c06684e3017e0d7c22a876c817f00f42b580050006017406684e3146602ee01e856b000a1f3470e80030026017405f80bb0182025c8418a511a09030602286188177011c0018013043e02ec3bd40bf8006004c10f804701761dec01e86b10a16000c0238013043e02ec022856b024e00140fa86191256076205dc03d0f9a15ac022800300b6004c05f85db0e7a0792023c03d0f9a0114001805b002602ec10f8465017e07940238f3e817f15ac2fe850b0c6902ee232803d035a15ac002835f00cb019415080bb0c42142a05dc34b1101019601e856b000a041c70e8045035a000c02d805d07e6192c1ef86890ec617ac48f80f3061a2bac0108064817317ac06580ea8153138486885d30f8d024e28480b48123136c26b80b480ff0cdc03dc41d016901de31d8017062500b603b803d005a313c3d5402d80ee107c20b80090afa2ebc1e2819f00f61944753802d033e11dc35481a50012340c66d407b801201dc2be83c5042201ec26d84d70aa201fc19b80b480ff01dc00482110afa19a42d140779cca00ce20f80090062404c35190a7106621d2018c87507b21eaa016c5a30f4e11cc23b819f0f2601fa008c0111e5e3e8420b8031001200cc01684d91e5a0034008803100121e6c19d8f2d0711003600180cd0196146c075895b0bd610dc00682e708d100ce008879b00620cec0198071804207d2019c009002200b46598fa1082e000c7cb80711a020334065808b0bd603ac018879b067600cc3cf87ac8067004401680cb000600c402d857300660c3a016c73f002300447968147044a201a00ac7db060d00460088015006600c419d85ee802b3c9400a801100620cec016864920b63e8c2f7402d805a0054018833b0022006c796800906c606440388417100e0304417820d03fe1ada038c47708ea1aac03b90a7075100b6018833b0022006c2ea401580620cec008801b002a00cc1894015a0b600c419d801100363cb400a8005071a013c3a48806802b00240088d0100620cec00d803d002a1b8c01083971ad10056796815b040d0046018809301523cb400a8031067602440ca8011087600841c5842e80233cb400a80a900e202440ca8011044200b4018833b05b607145b88515025d02a60048f65082e115406a402d806200cc637802c812310dc6cc876c806711647b2402d80620cec7968009005a24440468388805b02540e080310012397c11e818109523e4a00acf6517c23d9420b8f251cbe00c419d8f2d0012025479784d909ae416c00285a31192081c00a80b90d750056806813d00ee0eac7ec82050c9900367f384cf09c5002600680091e5e13547de84d71eca416c792803101ae370c2d18015008603947bd80cd14a2032c14e8455084a00b40a080db0152174424140158012416c06b803303e20054803820117e900566e1803301ae002482d800d03e2168c05f88c90be20f52006c93500123cbc26a8f6508a60dfc058800d01ca3ef426b8f250062397c0488515038243142668ea901b9002601980cf0012107c0fd8f49004235c2004ce5f1b860024010810c801302ec27b836b000e0054004867f0ce60c54144844709da159c2be81ac8013005405d84f706d6001c7a48e5f019e094c004856b149611cc1bf837d08a6120c14790a88013152427b836b00120eac1db800704a6099433f85ce802b397c6e180f101be039c6e18e5f017603c406f8185002a0b3c0688b8e81bf061406f86550fa5037e06f8b1b02a61f4a078c18501e22cfc6478bb7029a1f4a078c8f101cf0b2416581a681bf05443e940bb9cbe02ea06bc0d71d4102ee0198dc3004202ea068c14f0fa5033e22084170a6102a60198dc31c3e32fc3cd82cf184500b60548043005a119c14e86250282347c2e88127122d00ce6e180cf01be07ec1b384d506d2001c1bf84410066034206fc427019e370c010880c81a3305465782cf1c25033e06780d701a2037c12d88c881bf034406cc03d1cc9034606c80cf08a624d406f80a901a2039681284d520a1037e067845314ae035c7bd8221019e114c2ac80d701be116449a84271b861dcc10282b50955036606780d7083e109c2ac8dc31e5e135406c85a301ca114c49a8a5720a21dcc1108f51040a0432072c0cf01ae15642d180d91e5e13547de84d70062107c2138dc302b6232405480e50be2010c82880db019a11540938641161607f2072c00307aa008441740df8b3e24d206ec6a30e0d036606780d7084e370c01084ab00423cbc26b84d50062033c06b841f084e15646e1858f01ba036445f83950ba21ee406dcfbd01b503762c780211e5e13547de8031019e035c2ac8dc30cb219742d1839515ce010c8288a5108a6232476a814108cd036e021905114a2114c46484670c4a347a06cc03d0c361f141e683d71146167c45d40d789e6141c72e80b5000e115481440cf83f63a847d08369000e0d9c26a837f0882033c7b280d7004235ba06bc39504be2a4a067cab9072a))) (q (q (ReplayFast.packedGroup 6 0x15ac3688dc300da008c11c8b11011200cc04585690a920f0c01d87cd0c8a06bc7a387ff0a9a0c3c22982e505c60dec0008756812b023c03bc0770065023e2b5806d1e8e02544c9824880db15ac2b48b110da21a242a4889d099a065c010870700d901de000801a80e7018c22987cd048200cc11090510821018e19e864b0a8e127c34c86031e8e00cc04a830f00c607344bf406384660a5a019c08f00e601dc1e88021007e025c0198062812f0084039807707a23d24031407780ee023c04b808f00421b5c272408f807e01cc464807702b601cc464857d011d025e5f08f48811314bc226407383f2416c0108003007a0e92014c01d011207f40fa80290f9a15ac0f18001003622741858e8500e60f52014c03d0406248c04a836106a600140b782ad09fa0a8c16e820900520232047cda90625014e36b80528117005c054408589de2c440c54083919200fa03ec4d709be15240f7407b830a026203cc507003d01d67da8fe8809f0c042f9402f809e00bc230807502d205dc31c84cc80eb013c017845c809f013c1c9406d82ce0072027c42902ea05dc0ae808f01160cc425e811b009d00be2df802f08aa0e4c04583310bdd00be2df817502ee05740b4802f1f3e042403680e901160cc40d4801b014e0a6c027406d832a01b2039c749028d01be1eb80c680db06941da4067880e034a032c021014100b6010801d09ee00b41b3405d807a02f202dc02100a7056c00e4051892612ca009c013002e019a020c8c904221f5201fc021003900ae474842e804f13c405a401d804e00fc6b5842918ba0074015403f98ba17144048c5d058a34ac2e28eb9111e343446287e10a960c6c13c80791f7605ac1934027804e317440480271d72009c2ee888f0c860412013c02717aa10c42df80410c5e16fc69582770b6e00fa013c02709e20142013c0f700a6352c00e802680a713e4028c0f718ba06c415b8d2b02b2347200ec63318ba2f541e782b71a3a16dc00e8ecf122623147fa85108083352c013cc5d06c6009c028800308d201046ad8fc30a263ef40298b65048a339c02288c480a70e140ec405186c6354201fc22f0bc9009e0d88d2a803f13bc05a4015803e19f4338868300a20054338867d00a21a24341803f004e1c3201fc1c30d061a24166849f00a611fc338867d00a24134022803d003e00fc230805b088e181c15f80ad207d00fe029803b0ce219f402886830c6a00fa02dc461088e20e441a82430261014e338867d00a2007c3418b330ef5014601e84ef162201fa00fc67d0ce2007c02884ef00f50146028849f1e921a247a386830cfa19c468285ff0976414452884cb088e093c1de8ac10509014600f86890d061194013c4230509007e00f80510d0618f43af841f004d0146341849f1e92007c31e80279a0a3fc42ff401f8ce2007c012c59b00a5007e00f8336801b1efc41840018002011c0068021007a001406c8b211ad10036001805d007a39944628eb308250006001805d004a016c000835f00a2009c7d0800c80a3070c22b805080b7009c01280010386000c02e830f00b637bc271405b808e00043148027061e070c001805d119a3b1c03e8c3880a3025c3b684e2804f009411183550686011c22983350006016c00989570022205c41c40258002000c02d805d004e032c01284590ae60c3a012c0250002009c0e1800300b6133431c806e804b0014000802711fa032c012808b0386000c77d80b9025d009e2d581c3033e028c01384a100a212da013c005000218a4001805b00ba3e84006830f119a3e7c80583390929003656a800300b6004c3ec8410800300040068ad500ca004c0e18027075e111402884db1f42294420840278b5600360018065000200340e1805b00ba01d40658667017215cc076801100da1d9477d834f099a10d436a8e4b004d01b603280110006032c009805b0386000403a80b9053a0e047cb90c51db621fc2dd841080cb00341aa8343000601740e1800100ca021407c87d280cb01b413d810301c6067c053859680030004023800d00ca0d5413040658002011c13081c3000216ac1d780511f42028c00180131f2e2b54006805b00ba0d3403284390992125c0108073063e0a246ad40739f422b5401081c300063b1c009805d007a12140fb84411ab501960e184cd0db61a7c71889a280a3128409b4001801a000c0e1805b0196014400084a10cce133404780eb0c2d0006065800d0386004c001805d06860d5404b8073198e0044000883880a3032c00680030026011c02d802500ca1b54037835500a101be065829d08c101967d080cb004a003400180130386011c02d805d20263bec3098051092e199c14e80eb065a0624089883880a300f41a180850b221fda006c0030026070c023805b00ba001436881eb00a20d2c3b1806508e2007409a8449093e3e842e0806f1586032c2718cc7064a13ec7d0864b000a000c009805d08d2003450e84df10da09b430a80210fb901be02386d1000a01940f587d3004203e4037406580a2001436881eb185a210c0288687113901460328051008e0cd2032c78b008f000c02e803d0ad6001402386d100ca122c80986831209019601e856b000a011c36881eb091600f40d6856b0f9a011c032830f0176020c09740bb8006016c022805d0e161b440e1860d05be0a340658781049d) (ReplayFast.packedGroup 6 0x21d400a843f0a3221ac3df8012801b0014001886f00360084024886b001e00040068849002220c404e84090dd21bcc53e89f080230014010800310de01243b9886a801b0014010800310de0124435800d000a006c010800310de0124435800f0002044404e802308b2009a001c01b08ae007c00887d30366000c08f8607003600140108055003a1b5c00780ab10d620c404f83cd0f1a15dc37387110032072417a82f90369007600f80010039007e00f8875000200a443b83070049007e00d8457003600140018607023e201c43b801f00130024435401f8a3a0c1c02b8021013e0f3420486e90e1201aa008c01b08ae0044015801f003b21d443b8003000a008400a801d05f20af200fc01b002200ac00f886d10ee00140dc8021001e21ac02a878d0dd21bcc094402b80360014000800f189d004600d8011100e21dc00f886d1e8e21e4360851d0259009600280210039000e00d8457000a006c001805503723d1c43c884910ee1b042e5804e8007009443a800b000500962c68001000e1f4c002802510620274424802b005a116400d402d8fa60084436810f01f6008a015c8791092006c43b845305ae21b2012c01b0006009443a8849000a00a42ad88768053115c00d40258dae02aa00fc4530035000e424801b0e9a000c22b83108007043c00281b9002204ac37787130036115c001887706420b6200dc021004a006c02d857d1b6a007a00dc00510e621dc1eb8b7f0eaa1bac3a987430d9206f4010801f00aa006c204803705f2392c04d809d10d620c415e8589129a0d6a00fc00510e6008400388790246007a00ec5190d8e00743b887831ff1007637686f70812063c7df4007800e0084000801c801300241bb40238372049200fc05500dd0006000803080330004032401580020a2a009c00104d500460008058800b1eac000c01f0002070c008800500cd004601e803f1cca00a40118001002a089400980010052070c00c8010802b070c4b88015005900a601181c300020e3c1d1802a8047008c014802b80023d4401e876b007d00a6000821c804700040f64007800e00a200dd0050eaa1bac03a4015807a00542b54019800200f401180190a6a038400d81c300cd006e010801d007a008c00c853501c20004398801b005600040194019805e008c291802100021b2c01780190bfa008c0108001007a06540cb81c319ba007439880850de200ce1f58256805f008c010803d004a070c01e83d1005b0004033402b81a6089404884e8805300242d1400f8012005c2cf400b81020026002800f0dae002427780170b3601fc001800b0c89002601680090821003e00784fd007a00fc00480411496426c0ad807d047e15f41e280b10cd23f64002810b03ca0ae41f2400f807e00240ad857d007a0104334807d0ac61b3c32480a4801300f4002800918da1cd460b903c8013003c00180170afa36a40048605000a003c01e80431f8601c2007c029002e003a014c57d00520014277859d00fe01e42a3805f00a2393c39a4029800a00a44e487348053002401080471aa100260028563001215f40148735009a1cdc25a4029801215f42b180050086000c00b8165096a018439b837508c1002600486cf007a00146368735182e010c001873f00c23f0c260816505120f4c53386710cd6110403d840f05f9009e07e886c804b399400e4023804200046a8401f8042036400e401b8b1216ba009c4f3012500460c88ead03b9003e00282248017142439a4007801e142400980070016009c2bc80108027009400f4007802e008400786cf000e3c1c27980130b49001e00b8021001e142401e85251e46235419b857f1b5a004c00e800706da15f401a4013802e187c2af40119e460dca007c00f0c760c1400286cf0b4a15ec05a84f3004215e4005804b0ba23d5436785a5007a15e42bd800b0ba239dc00e8adb006a0f8c3c2886c801f004c39a400b9d1a009a002c03b00160014019800f002e00444d784f70042011402984e480230044005800509fa003c00d84f71e0a00cc00b8db52182387404680228023004400dc00b000a13f4525802b00360084019800f002e00a401c837d082100a6005802f005210ba01dc05d001e00cc01d80aa80bb00cc3df8845001d011e27b89af1dc500e6007857d0f4600cc11a800f007a00e4540801b1f8615f43d18033002e1e9c7ee800b08ca118c4838aeb215206641474039801e011401980170afa169c00d800b000a00e452581e505b6008a022c54b1c2a17d485440238c3a092200dc023000e003c0198039009a41b4007801b006500ee010805280573f342738940804724f400780330086006e00b84108017003c005803302ca3d24367801a801700cc007801700160d541a18021003a0cbc69b401b802e01a4064400b89ee00cc0078e1d0ada3a741b584fd007215e400587a312fa0d542f1812e801f003c0418033008e006c045801920b6011402e81910b721a1477087ff1931006600080d2801f008c27a856b007601b4007845900c5003e01184f50ad601b401d84ef09b200cc7a38107059a04bc0f4800f08ae38cc0b380b70055003e36884610d8a0c2407782a304fe003c00c406d804613dc2b58f470076008434484f50da2133400e81932192059c436845908a601cc52b8e3301ea11c201dc02309ea01da011c08f012a)) (q (ReplayFast.packedGroup 2 0x343a286eb00aa000404380c4801b003c00d800310de003443b843d07ba00440a2835b06e2002c43a800500420054024855b10d621240598589018610d47ed40118036003c0c98011169a21b2008c003001a42e2007c00310de006c0028021001e005c7ee804910d5003e006887710f21b04001886f0042) (q (ReplayFast.packedGroup 1 0x14010800310de012443581b9001221d40008807000e09441498fd910610026002801b0042000c43780490011000600d80050042003c7a387d30016) (ReplayFast.packedGroup 0 0x1400088070372000c003800910ea09441498831015e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30292 : (runProg 6 (evenMask 217) (s30292,get4 s30292 0) p30292).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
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
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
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
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h32 h38 h76 h82 h86 h88 h90 h96 h100 h102 h104 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4517 u32 32) u38 38) u96 96) u102 102)
  have u81 := (R (R (R (R Z4518 u32 32) u38 38) u96 96) u102 102)
  have u33 := (R (R (R (R Z4519 u32 32) u38 38) u96 96) u102 102)
  have u97 := (R (R (R (R Z4520 u32 32) u38 38) u96 96) u102 102)
  have u12 := (R (R (R (R (R Z5003 u32 32) u38 38) u76 76) u96 96) u102 102)
  have u22 := (R (R (R (R (R Z5364 u32 32) u38 38) u86 86) u96 96) u102 102)
  have u36 := (R (R (R (R (R Z5708 u32 32) u38 38) u96 96) u100 100) u102 102)
  have good : Claims4 f s30292 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z5219,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z983,Z6442,Z983,Z983⟩,⟨Z2143,Z7124,Z2143,Z2143⟩,⟨(R u127 Z3057 127),Z7765,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5734 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u22 Z1183 22),Z6706,(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2351,(R Z7235 u82 82),Z2351,Z2351⟩,Z3219⟩,⟨⟨Z503,Z6040,Z503,Z503⟩,⟨(R u12 Z1404 12),Z6839,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u49 Z2610 49),Z7443,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3465⟩,⟨⟨Z720,(R (R Z6208 u82 82) u104 104),Z720,Z720⟩,⟨(R Z1817 u97 97),Z6982,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u127 Z2846 127),Z7567,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5283 u38 38) u102 102),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z6494,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u108 Z2174 108),Z7162,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3101,Z7852,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z5793 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1283 u81 81) u90 90),Z6737,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2387,(R Z7255 u82 82),Z2387,Z2387⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z562 u76 76),Z6096,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1481,Z6888,Z1481,Z1481⟩,⟨Z2680,(R Z7500 u88 88),Z2680,Z2680⟩,Z3620⟩,⟨⟨(R u79 Z749 79),Z6256,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1896 u33 33) u38 38),Z7035,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨(R Z2907 u88 88),Z7639,(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z4781⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5480 u38 38) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1080 22),Z6562,(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u108 Z2217 108),(R Z7191 u82 82),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u63 Z3128 63)⟩,⟨⟨Z372,Z5824,Z372,Z372⟩,⟨(R u26 Z1301 26),(R Z6763 u82 82),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7290 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z657 79),Z6130,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u22 Z1509 22),(R Z6914 u82 82),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2719 49),(R Z7518 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3716⟩,⟨⟨(R u79 Z788 79),Z6336,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2025 u104 104),(R Z7068 u88 88),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2958 113),Z7685,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R (R Z4872 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5660 u32 32) u96 96),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u22 Z1096 22),Z6628,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R (R Z7211 u82 82) u88 88),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,Z3196⟩,⟨⟨(R u1 Z426 1),Z5982,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1375,(R Z6802 u88 88),Z1375,Z1375⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R Z7400 u88 88),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3328⟩,⟨⟨Z704,(R Z6172 u82 82),Z704,Z704⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6949 u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2781,(R (R Z7539 u88 88) u104 104),Z2781,Z2781⟩,Z3805⟩,⟨⟨(R Z966 u81 81),(R Z6394 u88 88),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z2107 u33 33),Z7096,(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨Z3012,(R Z7716 u104 104),Z3012,Z3012⟩,(R (R Z5157 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5260 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z987,Z6452,Z987,Z987⟩,⟨Z2153,(R Z7130 u104 104),Z2153,Z2153⟩,⟨Z3071,(R Z7780 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z5741 u32 32) u96 96),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1189,(R Z6714 u82 82),Z1189,Z1189⟩,⟨Z2360,(R Z7239 u82 82),Z2360,Z2360⟩,Z3223⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z6050,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1429,(R Z6849 u104 104),Z1429,Z1429⟩,⟨(R u113 Z2624 113),(R Z7454 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3510⟩,⟨⟨(R u15 Z727 15),(R Z6220 u82 82),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u36 Z1824 36),Z6988,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u127 Z2852 127),Z7584,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5304,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u22 Z1025 22),Z6520,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u108 Z2178 108),Z7171,(R u108 Z2178 108),(R u108 Z2178 108)⟩,Z3108⟩,⟨⟨(R u79 Z335 79),(R (R Z5799 u38 38) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1289 26),(R Z6749 u82 82),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R Z2396 u102 102),(R Z7263 u82 82),(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u127 Z3253 127)⟩,⟨⟨(R (R u12 Z589 12) u44 44),(R Z6104 u82 82),(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,⟨Z1491,Z6899,Z1491,Z1491⟩,⟨Z2688,(R Z7504 u88 88),Z2688,Z2688⟩,Z3641⟩,⟨⟨(R u79 Z753 79),Z6290,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z7040 u82 82),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R (R Z2911 u88 88) u104 104),Z7643,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩,Z4836⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R (R Z5599 u32 32) u38 38) u96 96) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1084 22),(R Z6576 u104 104),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u108 Z2224 108),(R (R Z7195 u82 82) u104 104),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u127 Z3153 127)⟩,⟨⟨Z379,(R Z5886 u82 82),Z379,Z379⟩,⟨(R u26 Z1305 26),(R Z6779 u88 88),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u108 Z2492 108),(R (R Z7313 u88 88) u104 104),(R u108 Z2492 108),(R u108 Z2492 108)⟩,(R u63 Z3270 63)⟩,⟨⟨Z671,Z6138,Z671,Z671⟩,⟨Z1536,Z6929,Z1536,Z1536⟩,⟨(R u113 Z2732 113),(R Z7522 u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3724⟩,⟨⟨Z917,Z6348,Z917,Z917⟩,⟨(R u36 Z2035 36),(R Z7082 u88 88),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2977,(R Z7690 u104 104),Z2977,Z2977⟩,(R (R Z5064 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z5688,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1136,(R Z6644 u104 104),Z1136,Z1136⟩,⟨Z2301,(R Z7215 u82 82),Z2301,Z2301⟩,Z3203⟩,⟨⟨(R u65 Z441 65),Z5994,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1382,Z6806,Z1382,Z1382⟩,⟨(R u49 Z2545 49),(R Z7407 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3394⟩,⟨⟨Z708,(R Z6182 u82 82),Z708,Z708⟩,⟨(R (R (R Z1760 u97 97) u100 100) u102 102),(R Z6956 u88 88),(R (R (R Z1760 u97 97) u100 100) u102 102),(R (R (R Z1760 u97 97) u100 100) u102 102)⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z7550 u88 88) u104 104),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3828⟩,⟨⟨Z971,Z6408,Z971,Z971⟩,⟨Z2113,Z7104,Z2113,Z2113⟩,⟨(R Z3016 u90 90),Z7731,(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R (R Z5161 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5265 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z994,Z6460,Z994,Z994⟩,⟨(R Z2159 u44 44),(R Z7138 u104 104),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3092 u44 44),(R Z7821 u104 104),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z5747 u32 32) u96 96),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u22 Z1198 22),Z6720,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨(R Z2373 u38 38),(R Z7245 u82 82),(R Z2373 u38 38),(R Z2373 u38 38)⟩,Z3227⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z6062,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z6866 u104 104),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u113 Z2635 113),(R Z7472 u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3536⟩,⟨⟨(R u15 Z741 15),(R Z6228 u82 82),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u36 Z1831 36),(R Z6994 u104 104),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2872,Z7604,Z2872,Z2872⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z5455 u32 32) u38 38) u96 96) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1070 u81 81) u86 86),Z6534,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2182,(R Z7176 u82 82),Z2182,Z2182⟩,Z3112⟩,⟨⟨(R u79 Z344 79),(R (R Z5807 u38 38) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1293 26),(R Z6753 u82 82),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2401,(R (R Z7274 u82 82) u104 104),Z2401,Z2401⟩,(R u127 Z3257 127)⟩,⟨⟨(R u15 Z621 15),Z6112,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1496,(R (R Z6903 u82 82) u88 88),Z1496,Z1496⟩,⟨(R Z2696 u100 100),(R Z7509 u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3683⟩,⟨⟨Z758,Z6302,Z758,Z758⟩,⟨Z1977,(R Z7044 u82 82),Z1977,Z1977⟩,⟨(R u113 Z2940 113),Z7651,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R (R Z4855 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,(R (R Z5603 u32 32) u96 96),Z141,Z141⟩,⟨(R u22 Z1088 22),Z6588,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2241,(R (R Z7202 u82 82) u88 88),Z2241,Z2241⟩,(R u127 Z3164 127)⟩,⟨⟨(R Z401 u104 104),Z5960,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1341,(R Z6786 u104 104),Z1341,Z1341⟩,⟨(R u49 Z2518 49),Z7334,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R u127 Z3293 127)⟩,⟨⟨Z690,Z6148,Z690,Z690⟩,⟨(R (R Z1550 u86 86) u96 96),Z6936,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2743 113),(R Z7528 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3759⟩,⟨⟨Z950,(R Z6362 u88 88),Z950,Z950⟩,⟨Z2039,(R Z7086 u88 88),Z2039,Z2039⟩,⟨Z2986,Z7696,Z2986,Z2986⟩,(R (R Z5129 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R (R Z5720 u32 32) u38 38) u96 96) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1168,Z6668,Z1168,Z1168⟩,⟨Z2339,(R (R Z7220 u82 82) u104 104),Z2339,Z2339⟩,Z3211⟩,⟨⟨(R u65 Z450 65),Z6020,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1389,(R Z6822 u104 104),Z1389,Z1389⟩,⟨(R u113 Z2569 113),Z7423,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3433⟩,⟨⟨Z712,(R Z6190 u82 82),Z712,Z712⟩,⟨Z1765,Z6970,Z1765,Z1765⟩,⟨Z2806,(R Z7555 u88 88),Z2806,Z2806⟩,Z3832⟩,⟨⟨Z975,Z6416,Z975,Z975⟩,⟨(R Z2130 u97 97),Z7108,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u63 Z3024 63),Z7739,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z5167⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5278 u38 38) u102 102),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1006,Z6486,Z1006,Z1006⟩,⟨(R u108 Z2165 108),(R Z7155 u104 104),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3096 u44 44),(R Z7831 u104 104),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z5752 u32 32) u96 96),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1273,(R Z6731 u82 82),Z1273,Z1273⟩,⟨Z2380,(R (R Z7250 u82 82) u104 104),Z2380,Z2380⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z551 79),(R Z6076 u104 104),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1471,Z6883,Z1471,Z1471⟩,⟨(R u36 Z2664 36),(R Z7490 u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3589⟩,⟨⟨(R u79 Z745 79),Z6244,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1871,(R Z7018 u104 104),Z1871,Z1871⟩,⟨Z2884,Z7632,Z2884,Z2884⟩,(R (R Z4759 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5462 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1075 u81 81),Z6548,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2210 u44 44),(R Z7185 u82 82),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u108 Z3116 108)⟩,⟨⟨Z357,(R (R Z5812 u38 38) u102 102),Z357,Z357⟩,⟨(R u26 Z1297 26),(R Z6758 u82 82),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7279 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z646 79),Z6120,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u26 (R u22 Z1505 22) 26),(R Z6907 u82 82),(R u26 (R u22 Z1505 22) 26),(R u26 (R u22 Z1505 22) 26)⟩,⟨Z2700,(R Z7513 u88 88),Z2700,Z2700⟩,Z3701⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z6310,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨Z2016,(R Z7050 u82 82),Z2016,Z2016⟩,⟨(R u113 Z2952 113),(R Z7670 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R (R Z4868 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),(R (R Z5607 u32 32) u96 96),(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,⟨(R u22 Z1092 22),Z6600,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u108 Z2280 108),(R (R Z7206 u82 82) u88 88),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3177⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z5970,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1366,(R Z6795 u88 88),Z1366,Z1366⟩,⟨(R u113 Z2527 113),Z7367,(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R Z3316 u96 96)⟩,⟨⟨Z695,Z6164,Z695,Z695⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6944,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2753,(R Z7535 u88 88),Z2753,Z2753⟩,Z3763⟩,⟨⟨Z960,(R Z6380 u88 88),Z960,Z960⟩,⟨(R u36 Z2049 36),(R Z7091 u88 88),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3002,Z7703,Z3002,Z3002⟩,(R (R Z5144 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R (R Z5724 u32 32) u38 38) u96 96) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1177 u88 88),Z6696,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2345,(R Z7227 u82 82),Z2345,Z2345⟩,Z3215⟩,⟨⟨(R u26 (R u12 Z471 12) 26),Z6030,(R u26 (R u12 Z471 12) 26),(R u26 (R u12 Z471 12) 26)⟩,⟨Z1394,Z6830,Z1394,Z1394⟩,⟨(R u113 Z2575 113),Z7435,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3452⟩,⟨⟨Z716,(R Z6198 u82 82),Z716,Z716⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z6975 u104 104),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u127 Z2834 127),(R Z7563 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3859⟩,⟨⟨Z979,Z6428,Z979,Z979⟩,⟨(R Z2135 u97 97),Z7117,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u127 Z3049 127),(R Z7753 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z5178⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5236 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z984,Z6446,Z984,Z984⟩,⟨Z2144,Z7125,Z2144,Z2144⟩,⟨(R u127 Z3061 127),Z7766,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z244,(R (R Z5735 u32 32) u96 96),Z244,Z244⟩,⟨(R u22 Z1185 22),Z6708,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2352,(R Z7236 u82 82),Z2352,Z2352⟩,Z3220⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z6042,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u26 (R u12 Z1408 12) 26),(R Z6841 u104 104),(R u26 (R u12 Z1408 12) 26),(R u26 (R u12 Z1408 12) 26)⟩,⟨(R u113 Z2621 113),Z7444,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3498⟩,⟨⟨Z721,(R Z6210 u82 82),Z721,Z721⟩,⟨(R u36 Z1819 36),Z6983,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u127 Z2847 127),(R Z7571 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5284 u38 38) u102 102),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1021 u88 88),Z6500,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u108 Z2175 108),Z7168,(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u108 Z3105 108)⟩,⟨⟨(R u79 Z328 79),(R (R Z5795 u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1285 u81 81) u90 90),Z6746,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2390,(R Z7256 u82 82),Z2390,Z2390⟩,(R u127 Z3250 127)⟩,⟨⟨(R u12 Z579 12),Z6098,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1482,Z6889,Z1482,Z1482⟩,⟨Z2682,(R Z7501 u88 88),Z2682,Z2682⟩,Z3632⟩,⟨⟨(R u79 Z750 79),Z6260,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1911,Z7036,Z1911,Z1911⟩,⟨(R (R Z2908 u88 88) u104 104),Z7640,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,Z4782⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5481,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1081 22),Z6566,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u108 Z2218 108),(R Z7192 u82 82),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u63 Z3140 63)⟩,⟨⟨Z375,Z5843,Z375,Z375⟩,⟨(R u26 Z1302 26),(R Z6765 u88 88),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2454,(R Z7291 u82 82),Z2454,Z2454⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z658 79),Z6132,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u26 (R u22 Z1517 22) 26),(R Z6915 u82 82),(R u26 (R u22 Z1517 22) 26),(R u26 (R u22 Z1517 22) 26)⟩,⟨Z2724,(R Z7519 u88 88),Z2724,Z2724⟩,Z3719⟩,⟨⟨(R u79 Z793 79),Z6340,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2027 u104 104),Z7071,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2961,Z7686,Z2961,Z2961⟩,(R (R Z4873 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z5662 u32 32) u96 96),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u22 Z1097 22),(R Z6632 u104 104),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R (R Z7212 u82 82) u88 88),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,Z3197⟩,⟨⟨(R u65 Z434 65),Z5988,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1376,(R Z6803 u88 88),Z1376,Z1376⟩,⟨Z2541,(R Z7401 u88 88),Z2541,Z2541⟩,Z3372⟩,⟨⟨Z705,(R Z6174 u82 82),Z705,Z705⟩,⟨Z1712,(R Z6950 u88 88),Z1712,Z1712⟩,⟨Z2790,(R (R Z7546 u88 88) u104 104),Z2790,Z2790⟩,Z3813⟩,⟨⟨(R Z967 u81 81),(R Z6398 u88 88),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z2108 u33 33),Z7097,(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R Z3013 u90 90),(R Z7717 u104 104),(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R (R Z5158 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5261 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z988,Z6454,Z988,Z988⟩,⟨Z2154,Z7131,Z2154,Z2154⟩,⟨Z3073,(R Z7781 u104 104),Z3073,Z3073⟩⟩,⟨⟨Z275,(R (R Z5743 u32 32) u96 96),Z275,Z275⟩,⟨Z1192,Z6716,Z1192,Z1192⟩,⟨Z2361,(R Z7240 u82 82),Z2361,Z2361⟩,Z3224⟩,⟨⟨(R Z510 u90 90),Z6052,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),Z6853,(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2632 113),Z7458,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3512⟩,⟨⟨(R u15 Z728 15),(R Z6222 u82 82),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u36 Z1825 36),Z6989,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2855,Z7585,Z2855,Z2855⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5307,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1063,Z6524,Z1063,Z1063⟩,⟨Z2179,Z7172,Z2179,Z2179⟩,(R u108 Z3109 108)⟩,⟨⟨(R u79 Z340 79),(R (R Z5801 u38 38) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1290 26),(R (R Z6750 u82 82) u88 88),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2397,(R Z7264 u82 82),Z2397,Z2397⟩,(R u127 Z3254 127)⟩,⟨⟨(R (R u12 Z590 12) u44 44),Z6106,(R (R u12 Z590 12) u44 44),(R (R u12 Z590 12) u44 44)⟩,⟨Z1492,Z6900,Z1492,Z1492⟩,⟨Z2691,(R (R Z7505 u88 88) u104 104),Z2691,Z2691⟩,Z3658⟩,⟨⟨(R u79 Z754 79),Z6292,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z7041 u82 82),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨(R u49 Z2920 49),(R Z7645 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R (R (R (R Z4850 u32 32) u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5600 u32 32) u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u22 Z1085 22),Z6578,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u108 Z2225 108),(R Z7199 u82 82),(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u127 Z3154 127)⟩,⟨⟨Z380,Z5922,Z380,Z380⟩,⟨(R u26 Z1306 26),Z6782,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R u108 Z2493 108),(R Z7317 u88 88),(R u108 Z2493 108),(R u108 Z2493 108)⟩,(R u63 Z3272 63)⟩,⟨⟨Z684,Z6140,Z684,Z684⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R Z6932 u88 88),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2733 113),(R (R Z7524 u88 88) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3745⟩,⟨⟨(R Z941 u17 17),(R Z6350 u88 88),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u36 Z2036 36),(R Z7083 u88 88),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u26 Z2978 26),Z7693,(R u26 Z2978 26),(R u26 Z2978 26)⟩,Z5070⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R (R Z5717 u32 32) u38 38) u96 96) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1153,(R Z6650 u104 104),Z1153,Z1153⟩,⟨Z2303,(R Z7216 u82 82),Z2303,Z2303⟩,Z3208⟩,⟨⟨(R u65 Z446 65),Z5996,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1383,Z6817,Z1383,Z1383⟩,⟨(R u49 Z2549 49),(R Z7408 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3395⟩,⟨⟨Z709,(R Z6184 u82 82),Z709,Z709⟩,⟨(R (R (R Z1761 u97 97) u100 100) u102 102),(R Z6957 u88 88),(R (R (R Z1761 u97 97) u100 100) u102 102),(R (R (R Z1761 u97 97) u100 100) u102 102)⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z7551 u88 88) u104 104),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3829⟩,⟨⟨Z972,Z6410,Z972,Z972⟩,⟨Z2115,Z7105,Z2115,Z2115⟩,⟨(R Z3017 u90 90),Z7732,(R Z3017 u90 90),(R Z3017 u90 90)⟩,(R (R Z5162 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5266 u32 32) u96 96),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z995,Z6478,Z995,Z995⟩,⟨(R Z2162 u44 44),Z7144,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3093,(R Z7822 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z5748 u32 32) u96 96),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1201,Z6725,Z1201,Z1201⟩,⟨Z2375,(R Z7246 u82 82),Z2375,Z2375⟩,Z3228⟩,⟨⟨(R u15 Z525 15),Z6066,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z6867 u104 104),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2636 113),Z7486,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3572⟩,⟨⟨(R u79 Z742 79),(R Z6230 u82 82),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1834 36),Z6999,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2875,(R Z7616 u104 104),Z2875,Z2875⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5457 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1071 u81 81) u86 86),Z6536,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2187,(R Z7177 u82 82),Z2187,Z2187⟩,(R u108 Z3113 108)⟩,⟨⟨(R u79 Z346 79),(R (R Z5808 u38 38) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1294 26),(R Z6754 u82 82),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7275 u82 82) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z622 15),(R Z6114 u88 88),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1497,(R Z6904 u82 82),Z1497,Z1497⟩,⟨(R Z2697 u100 100),(R Z7510 u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3684⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z6304,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1978,(R (R Z7046 u82 82) u104 104),Z1978,Z1978⟩,⟨(R u113 Z2943 113),(R Z7653 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R (R Z4856 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),(R (R Z5604 u32 32) u96 96),(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,⟨(R u22 Z1089 22),Z6590,(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨(R u108 Z2269 108),(R (R Z7203 u82 82) u88 88),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u127 Z3165 127)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5962 u82 82),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1343,Z6790,Z1343,Z1343⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z7336 u104 104),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,(R u127 Z3295 127)⟩,⟨⟨Z691,Z6156,Z691,Z691⟩,⟨(R (R Z1551 u86 86) u90 90),Z6937,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2744 113),(R Z7529 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3760⟩,⟨⟨Z951,(R Z6366 u88 88),Z951,Z951⟩,⟨Z2040,(R Z7087 u88 88),Z2040,Z2040⟩,⟨Z2992,(R Z7698 u104 104),Z2992,Z2992⟩,(R (R (R (R Z5139 u32 32) u38 38) u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R (R Z5721 u32 32) u38 38) u96 96) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1171,Z6672,Z1171,Z1171⟩,⟨Z2342,(R Z7224 u82 82),Z2342,Z2342⟩,Z3212⟩,⟨⟨(R u65 Z452 65),Z6022,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1390,Z6826,Z1390,Z1390⟩,⟨(R u113 Z2570 113),Z7432,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3434⟩,⟨⟨Z713,(R Z6192 u82 82),Z713,Z713⟩,⟨(R u36 Z1770 36),Z6971,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u63 Z2814 63),(R Z7556 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3847⟩,⟨⟨Z976,Z6418,Z976,Z976⟩,⟨(R Z2131 u97 97),(R Z7111 u104 104),(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R u63 Z3025 63),Z7740,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z5168⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5280 u38 38) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1016,Z6488,Z1016,Z1016⟩,⟨(R u108 Z2166 108),(R Z7156 u104 104),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3097 u44 44),(R Z7832 u104 104),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z300,(R (R Z5789 u38 38) u102 102),Z300,Z300⟩,⟨Z1274,Z6733,Z1274,Z1274⟩,⟨Z2381,(R Z7251 u82 82),Z2381,Z2381⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z555 79),Z6080,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1478,(R Z6884 u82 82),Z1478,Z1478⟩,⟨(R u36 Z2666 36),(R Z7491 u88 88),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3593⟩,⟨⟨(R u79 Z746 79),Z6246,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1885,(R Z7019 u104 104),Z1885,Z1885⟩,⟨Z2886,Z7633,Z2886,Z2886⟩,(R (R Z4773 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5463 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1077 22),Z6556,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R Z2211 u44 44),(R Z7186 u82 82),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u108 Z3117 108)⟩,⟨⟨Z365,(R (R Z5813 u38 38) u102 102),Z365,Z365⟩,⟨(R u26 Z1298 26),(R Z6760 u82 82),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7280 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3262 127)⟩,⟨⟨(R u79 Z647 79),Z6124,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u26 Z1506 26),(R Z6908 u82 82),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2706 49),(R Z7514 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3703⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z6312,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨Z2019,(R Z7051 u82 82),Z2019,Z2019⟩,⟨(R u113 Z2953 113),(R Z7671 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R (R Z4869 u38 38) u102 102)⟩⟩,⟨⟨⟨Z173,Z5627,Z173,Z173⟩,⟨(R u22 Z1093 22),(R Z6604 u104 104),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R Z7207 u82 82) u88 88),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3189⟩,⟨⟨Z406,Z5972,Z406,Z406⟩,⟨Z1369,(R Z6796 u88 88),Z1369,Z1369⟩,⟨(R u113 Z2530 113),(R Z7380 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3319⟩,⟨⟨Z697,Z6166,Z697,Z697⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6945,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u22 Z2762 22),(R Z7536 u88 88),(R u22 Z2762 22),(R u22 Z2762 22)⟩,Z3765⟩,⟨⟨Z961,(R Z6388 u88 88),Z961,Z961⟩,⟨Z2050,(R Z7092 u88 88),Z2050,Z2050⟩,⟨Z3003,Z7704,Z3003,Z3003⟩,(R (R Z5145 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5728 u32 32) u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1179 u88 88),Z6698,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2347,(R Z7228 u82 82),Z2347,Z2347⟩,Z3216⟩,⟨⟨(R u12 Z472 12),Z6032,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u26 (R u12 Z1397 12) 26),(R Z6832 u104 104),(R u26 (R u12 Z1397 12) 26),(R u26 (R u12 Z1397 12) 26)⟩,⟨(R Z2593 u82 82),(R Z7437 u104 104),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3454⟩,⟨⟨Z717,(R Z6200 u82 82),Z717,Z717⟩,⟨(R (R Z1813 u97 97) u100 100),Z6978,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u127 Z2837 127),(R Z7564 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3860⟩,⟨⟨Z980,Z6434,Z980,Z980⟩,⟨Z2136,Z7118,Z2136,Z2136⟩,⟨(R u127 Z3050 127),Z7755,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z5187⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5244,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z985,Z6448,Z985,Z985⟩,⟨Z2145,Z7126,Z2145,Z2145⟩,⟨(R u127 Z3062 127),Z7767,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z247,(R (R Z5736 u32 32) u96 96),Z247,Z247⟩,⟨(R u22 Z1186 22),Z6710,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2355,(R Z7237 u82 82),Z2355,Z2355⟩,Z3221⟩,⟨⟨(R Z507 u76 76),(R Z6046 u88 88),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u26 (R u12 Z1410 12) 26),Z6845,(R u26 (R u12 Z1410 12) 26),(R u26 (R u12 Z1410 12) 26)⟩,⟨(R u113 Z2622 113),(R Z7446 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3500⟩,⟨⟨Z722,(R Z6212 u82 82),Z722,Z722⟩,⟨(R u36 Z1821 36),Z6984,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u127 Z2849 127),Z7577,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5288,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z6504,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u108 Z2176 108),Z7169,(R u108 Z2176 108),(R u108 Z2176 108)⟩,Z3106⟩,⟨⟨(R u79 Z331 79),(R (R Z5797 u38 38) u102 102),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6747,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2393,(R (R Z7258 u82 82) u104 104),Z2393,Z2393⟩,(R u127 Z3251 127)⟩,⟨⟨(R (R u12 Z587 12) u44 44),Z6100,(R (R u12 Z587 12) u44 44),(R (R u12 Z587 12) u44 44)⟩,⟨Z1483,Z6890,Z1483,Z1483⟩,⟨Z2684,(R Z7502 u88 88),Z2684,Z2684⟩,Z3635⟩,⟨⟨(R u79 Z751 79),Z6264,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1913,(R Z7038 u82 82),Z1913,Z1913⟩,⟨(R (R Z2909 u88 88) u104 104),Z7641,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,(R (R Z4802 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5488,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1082 22),Z6568,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u108 Z2219 108),(R Z7193 u82 82),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u127 Z3151 127)⟩,⟨⟨Z376,Z5878,Z376,Z376⟩,⟨(R u26 Z1303 26),Z6767,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨(R Z2477 u44 44),(R Z7292 u82 82),(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z659 79),Z6134,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u26 (R u22 Z1518 22) 26),(R Z6916 u82 82),(R u26 (R u22 Z1518 22) 26),(R u26 (R u22 Z1518 22) 26)⟩,⟨(R u113 Z2727 113),(R Z7520 u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3721⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z6344,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z2028 u104 104),Z7080,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2965,Z7687,Z2965,Z2965⟩,(R (R Z4875 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z5675 u38 38) u102 102),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1130,(R Z6640 u104 104),Z1130,Z1130⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R (R Z7213 u82 82) u88 88),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,Z3200⟩,⟨⟨(R u65 Z437 65),Z5990,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1377,(R Z6804 u88 88),Z1377,Z1377⟩,⟨(R u49 Z2543 49),(R Z7402 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3380⟩,⟨⟨Z706,(R Z6176 u82 82),Z706,Z706⟩,⟨(R (R Z1737 u33 33) u38 38),(R (R Z6952 u88 88) u104 104),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,⟨(R Z2800 u102 102),(R (R Z7548 u88 88) u104 104),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3823⟩,⟨⟨(R Z969 u81 81),Z6404,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2110,Z7098,Z2110,Z2110⟩,⟨(R Z3014 u90 90),Z7729,(R Z3014 u90 90),(R Z3014 u90 90)⟩,(R (R Z5159 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5262 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z989,Z6456,Z989,Z989⟩,⟨Z2155,Z7133,Z2155,Z2155⟩,⟨Z3082,Z7794,Z3082,Z3082⟩⟩,⟨⟨Z284,(R (R Z5744 u32 32) u96 96),Z284,Z284⟩,⟨(R u22 Z1194 22),(R Z6717 u88 88),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2364,(R (R Z7241 u82 82) u104 104),Z2364,Z2364⟩,Z3225⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z6056,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R Z1442 u90 90) u96 96),Z6854,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R u113 Z2633 113),Z7459,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3514⟩,⟨⟨(R u15 Z731 15),(R Z6224 u82 82),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u36 Z1828 36),Z6990,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2859,Z7587,Z2859,Z2859⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5310,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1064,Z6526,Z1064,Z1064⟩,⟨Z2180,(R Z7173 u82 82),Z2180,Z2180⟩,Z3110⟩,⟨⟨(R u79 Z341 79),(R (R Z5802 u38 38) u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1291 26),(R Z6751 u82 82),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R Z2398 u102 102),(R Z7270 u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u127 Z3255 127)⟩,⟨⟨(R (R u12 Z591 12) u44 44),Z6108,(R (R u12 Z591 12) u44 44),(R (R u12 Z591 12) u44 44)⟩,⟨Z1494,(R Z6901 u82 82),Z1494,Z1494⟩,⟨(R Z2694 u100 100),(R Z7506 u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3661⟩,⟨⟨(R u79 Z755 79),(R Z6294 u88 88),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z7042 u82 82),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u49 Z2921 49),Z7646,(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R (R Z4851 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5601 u32 32) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1086 22),Z6580,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2229,(R Z7200 u82 82),Z2229,Z2229⟩,(R u127 Z3162 127)⟩,⟨⟨Z390,Z5942,Z390,Z390⟩,⟨(R u26 Z1307 26),Z6783,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨(R Z2504 u104 104),(R Z7319 u88 88),(R Z2504 u104 104),(R Z2504 u104 104)⟩,(R u127 Z3291 127)⟩,⟨⟨Z688,(R Z6142 u104 104),Z688,Z688⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z6934,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2738 113),(R Z7525 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3746⟩,⟨⟨Z948,(R Z6354 u88 88),Z948,Z948⟩,⟨(R u36 Z2037 36),(R Z7084 u88 88),(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u26 Z2981 26),Z7694,(R u26 Z2981 26),(R u26 Z2981 26)⟩,(R (R Z5093 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R (R (R Z5718 u32 32) u38 38) u96 96) u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1154,Z6662,Z1154,Z1154⟩,⟨Z2327,(R Z7217 u82 82),Z2327,Z2327⟩,Z3209⟩,⟨⟨(R u65 Z447 65),Z6000,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1387,Z6818,Z1387,Z1387⟩,⟨(R u49 Z2551 49),(R Z7409 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3399⟩,⟨⟨Z710,(R Z6186 u82 82),Z710,Z710⟩,⟨(R (R Z1762 u97 97) u100 100),(R Z6958 u88 88),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7553 u88 88),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3830⟩,⟨⟨Z973,Z6412,Z973,Z973⟩,⟨Z2119,Z7106,Z2119,Z2119⟩,⟨Z3018,(R Z7734 u104 104),Z3018,Z3018⟩,(R (R Z5164 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5267 u32 32) u96 96),Z35,Z35⟩,⟨Z1004,Z6482,Z1004,Z1004⟩,⟨(R u108 Z2163 108),(R Z7152 u104 104),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z3094 u44 44),(R Z7829 u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z5749 u32 32) u96 96),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1235,Z6727,Z1235,Z1235⟩,⟨Z2377,(R Z7247 u82 82),Z2377,Z2377⟩,Z3229⟩,⟨⟨(R u15 Z531 15),Z6068,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1456,Z6878,Z1456,Z1456⟩,⟨Z2645,Z7488,Z2645,Z2645⟩,Z3575⟩,⟨⟨(R u79 Z743 79),(R Z6232 u82 82),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1837 36),(R Z7002 u104 104),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2878,(R Z7617 u104 104),Z2878,Z2878⟩,Z3883⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z5460 u32 32) u96 96),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R Z1072 u81 81) u86 86),Z6540,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2189,(R Z7178 u82 82),Z2189,Z2189⟩,(R u108 Z3114 108)⟩,⟨⟨Z349,(R (R Z5810 u38 38) u102 102),Z349,Z349⟩,⟨(R u26 Z1295 26),(R Z6755 u82 82),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7276 u82 82) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z634 15),(R Z6116 u88 88),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1499,(R Z6905 u82 82),Z1499,Z1499⟩,⟨(R Z2698 u100 100),(R Z7511 u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3686⟩,⟨⟨(R u15 Z760 15),Z6306,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2002,(R Z7047 u82 82),Z2002,Z2002⟩,⟨(R u113 Z2946 113),Z7657,(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R (R Z4857 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),(R (R Z5605 u32 32) u96 96),(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,⟨(R u22 Z1090 22),Z6592,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R u108 Z2271 108),(R (R Z7204 u82 82) u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u127 Z3166 127)⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z5964 u82 82),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1362,Z6791,Z1362,Z1362⟩,⟨(R u113 Z2525 113),Z7340,(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u127 Z3296 127)⟩,⟨⟨Z693,Z6160,Z693,Z693⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R Z6939 u104 104),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2745 113),(R Z7530 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3761⟩,⟨⟨Z952,(R Z6368 u88 88),Z952,Z952⟩,⟨(R u36 Z2047 36),(R (R Z7088 u88 88) u104 104),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2994,Z7701,Z2994,Z2994⟩,(R (R Z5141 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R (R Z5722 u32 32) u38 38) u96 96) u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1174,Z6690,Z1174,Z1174⟩,⟨Z2343,(R Z7225 u82 82),Z2343,Z2343⟩,Z3213⟩,⟨⟨Z455,Z6026,Z455,Z455⟩,⟨Z1392,Z6827,Z1392,Z1392⟩,⟨(R u113 Z2572 113),Z7433,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3437⟩,⟨⟨Z714,(R Z6194 u82 82),Z714,Z714⟩,⟨Z1808,Z6972,Z1808,Z1808⟩,⟨(R u63 Z2815 63),(R Z7561 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3854⟩,⟨⟨Z977,Z6420,Z977,Z977⟩,⟨(R Z2133 u97 97),Z7112,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨(R u63 Z3037 63),(R Z7751 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z5169⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5281 u38 38) u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z6490,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2172,(R Z7157 u104 104),Z2172,Z2172⟩,⟨Z3099,Z7839,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z5791 u38 38) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1280,(R Z6734 u88 88),Z1280,Z1280⟩,⟨Z2384,(R Z7253 u82 82),Z2384,Z2384⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z556 79),Z6088,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1479,Z6886,Z1479,Z1479⟩,⟨(R u36 Z2667 36),(R (R Z7494 u88 88) u104 104),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3595⟩,⟨⟨(R u79 Z747 79),Z6248,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z7020 u104 104),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨Z2896,Z7634,Z2896,Z2896⟩,Z4776⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5476 u38 38) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1078 22),Z6558,(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨(R Z2212 u44 44),(R (R Z7188 u82 82) u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3119⟩,⟨⟨Z366,(R (R Z5814 u38 38) u102 102),Z366,Z366⟩,⟨(R u26 Z1299 26),(R Z6761 u82 82),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7287 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z648 79),Z6126,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1507 26),(R (R Z6910 u82 82) u104 104),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2707 49),(R (R Z7515 u88 88) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3706⟩,⟨⟨(R u15 Z767 15),Z6320,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2022,(R Z7052 u82 82),Z2022,Z2022⟩,⟨(R u113 Z2955 113),(R Z7672 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R (R Z4870 u38 38) u102 102)⟩⟩,⟨⟨⟨Z179,(R (R (R (R Z5654 u32 32) u38 38) u96 96) u102 102),Z179,Z179⟩,⟨(R u22 Z1094 22),Z6608,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R (R (R Z7208 u82 82) u88 88) u104 104),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,Z3194⟩,⟨⟨(R u1 Z415 1),Z5978,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1370,(R Z6797 u88 88),Z1370,Z1370⟩,⟨(R u113 Z2531 113),Z7397,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3323⟩,⟨⟨Z702,Z6168,Z702,Z702⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6947 u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u22 Z2768 22),(R Z7537 u88 88),(R u22 Z2768 22),(R u22 Z2768 22)⟩,Z3769⟩,⟨⟨(R Z964 u81 81),(R Z6390 u88 88),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2083,(R Z7093 u88 88),Z2083,Z2083⟩,⟨Z3005,Z7710,Z3005,Z3005⟩,(R (R Z5146 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5729 u32 32) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1180 u88 88),Z6700,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2348,(R Z7229 u82 82),Z2348,Z2348⟩,Z3217⟩,⟨⟨(R u26 (R u12 Z475 12) 26),(R Z6034 u82 82),(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨(R u26 Z1398 26),Z6836,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u49 Z2597 49),Z7441,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3456⟩,⟨⟨Z718,(R Z6202 u82 82),Z718,Z718⟩,⟨(R (R Z1814 u97 97) u100 100),Z6979,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u127 Z2840 127),(R Z7565 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3861⟩,⟨⟨Z981,Z6438,Z981,Z981⟩,⟨Z2141,Z7119,Z2141,Z2141⟩,⟨(R u127 Z3051 127),Z7758,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z5211 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z5259 u32 32) u38 38) u96 96) u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z986,Z6450,Z986,Z986⟩,⟨Z2146,Z7127,Z2146,Z2146⟩,⟨(R u127 Z3063 127),(R Z7779 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u22 Z261 22),(R (R Z5737 u32 32) u96 96),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1188,Z6713,Z1188,Z1188⟩,⟨Z2358,(R Z7238 u82 82),Z2358,Z2358⟩,Z3222⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z6048 u88 88),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u12 Z1414 12),Z6846,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u113 Z2623 113),Z7450,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3506⟩,⟨⟨Z723,(R Z6218 u82 82),Z723,Z723⟩,⟨(R u36 Z1822 36),(R Z6985 u104 104),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z2850 127),(R Z7581 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5289,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,Z6512,Z1023,Z1023⟩,⟨(R u108 Z2177 108),Z7170,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u108 Z3107 108)⟩,⟨⟨(R u79 Z334 79),(R (R Z5798 u38 38) u102 102),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1287 u81 81),(R Z6748 u82 82),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R Z2395 u102 102),(R Z7262 u82 82),(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u127 Z3252 127)⟩,⟨⟨(R (R u12 Z588 12) u44 44),(R Z6102 u82 82),(R (R u12 Z588 12) u44 44),(R (R u12 Z588 12) u44 44)⟩,⟨Z1490,Z6898,Z1490,Z1490⟩,⟨Z2686,(R Z7503 u88 88),Z2686,Z2686⟩,Z3637⟩,⟨⟨(R u79 Z752 79),Z6272,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1918 u97 97) u102 102),(R (R Z7039 u82 82) u88 88),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R (R Z2910 u88 88) u104 104),Z7642,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩,(R (R Z4827 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5489,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1083 22),Z6572,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u108 Z2223 108),(R Z7194 u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u127 Z3152 127)⟩,⟨⟨Z378,Z5882,Z378,Z378⟩,⟨(R u26 Z1304 26),Z6776,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨(R Z2479 u44 44),(R Z7308 u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z660 79),Z6136,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u22 Z1520 22),Z6921,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2731 113),(R Z7521 u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3722⟩,⟨⟨(R u26 (R u22 Z875 22) 26),Z6346,(R u26 (R u22 Z875 22) 26),(R u26 (R u22 Z875 22) 26)⟩,⟨Z2029,Z7081,Z2029,Z2029⟩,⟨Z2966,Z7688,Z2966,Z2966⟩,(R (R Z5062 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z5679 u38 38) u102 102),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1135,(R Z6642 u104 104),Z1135,Z1135⟩,⟨Z2300,(R (R Z7214 u82 82) u88 88),Z2300,Z2300⟩,Z3201⟩,⟨⟨(R u65 Z440 65),Z5992,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1381,(R Z6805 u88 88),Z1381,Z1381⟩,⟨(R u49 Z2544 49),(R (R Z7404 u88 88) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3392⟩,⟨⟨Z707,(R (R Z6178 u82 82) u88 88),Z707,Z707⟩,⟨(R (R (R Z1759 u97 97) u100 100) u102 102),(R Z6955 u88 88),(R (R (R Z1759 u97 97) u100 100) u102 102),(R (R (R Z1759 u97 97) u100 100) u102 102)⟩,⟨(R Z2801 u86 86),(R (R Z7549 u88 88) u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3826⟩,⟨⟨Z970,Z6406,Z970,Z970⟩,⟨Z2112,(R Z7100 u104 104),Z2112,Z2112⟩,⟨(R Z3015 u90 90),Z7730,(R Z3015 u90 90),(R Z3015 u90 90)⟩,(R (R Z5160 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5264 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z990,Z6458,Z990,Z990⟩,⟨Z2156,Z7136,Z2156,Z2156⟩,⟨Z3086,Z7795,Z3086,Z3086⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z5745 u32 32) u96 96),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u22 Z1195 22),Z6719,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R Z2370 u38 38),(R Z7244 u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3226⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z6060,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),(R Z6865 u104 104),(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R u113 Z2634 113),(R Z7471 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3527⟩,⟨⟨(R u15 Z735 15),(R Z6226 u82 82),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u36 Z1830 36),Z6991,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2871,Z7596,Z2871,Z2871⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5432 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1069,Z6532,Z1069,Z1069⟩,⟨Z2181,(R (R Z7174 u82 82) u88 88),Z2181,Z2181⟩,(R u108 Z3111 108)⟩,⟨⟨(R u79 Z343 79),(R (R Z5803 u38 38) u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1292 26),(R Z6752 u82 82),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R Z2399 u102 102),(R (R Z7272 u82 82) u104 104),(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u127 Z3256 127)⟩,⟨⟨Z618,Z6110,Z618,Z618⟩,⟨Z1495,(R Z6902 u82 82),Z1495,Z1495⟩,⟨Z2695,(R Z7508 u88 88),Z2695,Z2695⟩,Z3680⟩,⟨⟨(R u79 Z757 79),Z6298,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1923 u97 97),(R Z7043 u82 82),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u49 Z2932 49),Z7649,(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R (R Z4852 u32 32) u96 96)⟩⟩,⟨⟨⟨Z139,(R (R Z5602 u32 32) u96 96),Z139,Z139⟩,⟨(R u22 Z1087 22),Z6586,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2235,(R Z7201 u82 82),Z2235,Z2235⟩,(R u127 Z3163 127)⟩,⟨⟨(R Z400 u88 88),Z5958,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1308 26),Z6784,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u49 Z2514 49),Z7333,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3292 127)⟩,⟨⟨Z689,(R Z6144 u104 104),Z689,Z689⟩,⟨(R (R Z1549 u90 90) u96 96),Z6935,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2739 113),(R Z7527 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3758⟩,⟨⟨Z949,(R Z6358 u88 88),Z949,Z949⟩,⟨Z2038,(R Z7085 u88 88),Z2038,Z2038⟩,⟨(R u26 Z2984 26),Z7695,(R u26 Z2984 26),(R u26 Z2984 26)⟩,(R (R Z5127 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R (R Z5719 u32 32) u38 38) u96 96) u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1167,Z6664,Z1167,Z1167⟩,⟨Z2330,(R Z7218 u82 82),Z2330,Z2330⟩,Z3210⟩,⟨⟨(R u65 Z449 65),Z6008,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1388,Z6819,Z1388,Z1388⟩,⟨(R u113 Z2568 113),(R Z7410 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3432⟩,⟨⟨Z711,(R Z6188 u82 82),Z711,Z711⟩,⟨(R (R Z1763 u97 97) u102 102),Z6960,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z7554 u88 88),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3831⟩,⟨⟨Z974,Z6414,Z974,Z974⟩,⟨Z2125,Z7107,Z2125,Z2125⟩,⟨(R u63 Z3023 63),Z7738,(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z5166⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5277 u38 38) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1005,Z6484,Z1005,Z1005⟩,⟨(R u108 Z2164 108),(R Z7154 u104 104),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3095 u44 44),(R Z7830 u104 104),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z5750 u32 32) u96 96),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u26 Z1236 26),Z6729,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2378,(R Z7248 u82 82),Z2378,Z2378⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z550 79),Z6072,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1470,Z6881,Z1470,Z1470⟩,⟨Z2647,(R Z7489 u88 88),Z2647,Z2647⟩,Z3578⟩,⟨⟨(R u79 Z744 79),Z6242,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R u36 Z1842 36) u44 44),Z7007,(R (R u36 Z1842 36) u44 44),(R (R u36 Z1842 36) u44 44)⟩,⟨Z2880,Z7631,Z2880,Z2880⟩,Z3885⟩⟩,⟨⟨⟨Z88,(R (R Z5461 u32 32) u96 96),Z88,Z88⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z6544 u104 104),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2203,(R (R Z7181 u82 82) u104 104),Z2203,Z2203⟩,Z3115⟩,⟨⟨Z353,(R (R Z5811 u38 38) u102 102),Z353,Z353⟩,⟨(R u26 Z1296 26),(R (R Z6757 u82 82) u104 104),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7277 u82 82) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z645 79),Z6118,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1500,(R Z6906 u82 82),Z1500,Z1500⟩,⟨(R Z2699 u100 100),(R Z7512 u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3697⟩,⟨⟨(R u15 Z762 15),Z6308,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2015,(R Z7049 u82 82),Z2015,Z2015⟩,⟨(R u113 Z2947 113),Z7658,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R (R Z4858 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z5606 u32 32) u96 96),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R u22 Z1091 22),Z6598,(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨(R u108 Z2274 108),(R (R Z7205 u82 82) u88 88),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3175⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z5968,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1364,(R Z6794 u88 88),Z1364,Z1364⟩,⟨(R u113 Z2526 113),Z7359,(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u127 Z3298 127)⟩,⟨⟨Z694,Z6162,Z694,Z694⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6943,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2750,(R (R Z7532 u88 88) u104 104),Z2750,Z2750⟩,Z3762⟩,⟨⟨Z953,(R (R Z6374 u88 88) u104 104),Z953,Z953⟩,⟨(R u36 Z2048 36),(R Z7089 u88 88),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2997,Z7702,Z2997,Z2997⟩,(R (R Z5143 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R (R Z5723 u32 32) u38 38) u96 96) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1176 u88 88),Z6692,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2344,(R Z7226 u82 82),Z2344,Z2344⟩,Z3214⟩,⟨⟨Z459,Z6028,Z459,Z459⟩,⟨Z1393,Z6829,Z1393,Z1393⟩,⟨(R u113 Z2573 113),Z7434,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3439⟩,⟨⟨Z715,(R Z6196 u82 82),Z715,Z715⟩,⟨Z1809,Z6973,Z1809,Z1809⟩,⟨(R u63 Z2826 63),(R Z7562 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3858⟩,⟨⟨Z978,(R Z6422 u104 104),Z978,Z978⟩,⟨(R Z2134 u97 97),Z7114,(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u127 Z3045 127),(R Z7752 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z5175⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5282 u38 38) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z6492,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u108 Z2173 108),Z7159,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u108 Z3100 108),Z7851,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z5792 u38 38) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1282 u81 81) u90 90),Z6735,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2386,(R Z7254 u82 82),Z2386,Z2386⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z557 79),Z6092,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1480,(R Z6887 u88 88),Z1480,Z1480⟩,⟨Z2678,(R Z7497 u88 88),Z2678,Z2678⟩,Z3613⟩,⟨⟨(R u79 Z748 79),Z6252,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1894 u33 33) u38 38),Z7034,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R Z2906 u104 104),(R Z7636 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z4780⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5479 u38 38) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1079 22),Z6560,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R Z2214 u44 44),(R Z7190 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u63 Z3127 63)⟩,⟨⟨Z369,(R (R Z5815 u38 38) u102 102),Z369,Z369⟩,⟨(R u26 Z1300 26),(R Z6762 u82 82),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7288 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3264⟩,⟨⟨(R u79 Z656 79),Z6128,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u22 Z1508 22),(R Z6913 u82 82),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2712 49),(R Z7516 u88 88),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3710⟩,⟨⟨(R u79 Z786 79),Z6328,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2024 u104 104),(R Z7054 u88 88),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2956 113),Z7677,(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R (R Z4871 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z5656 u32 32) u96 96),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u22 Z1095 22),Z6620,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R (R Z7209 u82 82) u88 88),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,Z3195⟩,⟨⟨(R u1 Z424 1),Z5980,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1371,(R (R Z6799 u88 88) u104 104),Z1371,Z1371⟩,⟨(R u113 Z2534 113),(R Z7399 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3324⟩,⟨⟨Z703,(R Z6170 u82 82),Z703,Z703⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6948 u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2774 u38 38),(R Z7538 u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3774⟩,⟨⟨(R Z965 u81 81),(R Z6392 u88 88),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R Z2104 u33 33),(R Z7094 u88 88),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨Z3008,(R Z7715 u104 104),Z3008,Z3008⟩,(R (R Z5147 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5730 u32 32) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1181,Z6704,Z1181,Z1181⟩,⟨Z2349,(R (R Z7231 u82 82) u104 104),Z2349,Z2349⟩,Z3218⟩,⟨⟨Z492,(R Z6036 u82 82),Z492,Z492⟩,⟨(R u12 Z1402 12),Z6837,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨(R u49 Z2598 49),Z7442,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3460⟩,⟨⟨Z719,(R Z6204 u82 82),Z719,Z719⟩,⟨(R (R Z1815 u97 97) u100 100),Z6980,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u127 Z2841 127),(R Z7566 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3862⟩,⟨⟨Z982,Z6440,Z982,Z982⟩,⟨Z2142,(R Z7121 u104 104),Z2142,Z2142⟩,⟨(R u127 Z3056 127),Z7763,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z5215⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30292 ok30292)
