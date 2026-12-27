import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s31169 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277149) (lf 9003002007648207601732) (lf 57349)) (node (lf 129205167022219) (lf 123157382332444) (lf 129205167022219) (lf 129205167022219)) (node (lf 121509793849541) (lf 1135030265225117774) (lf 121509793849541) (lf 121509793849541)) (node (lf 16443662515) (lf 9002839847275296391180) (lf 16443662515) (lf 16443662515))) (node (node (lf 1138699) (lf 13086752796) (lf 1138699) (lf 1138699)) (node (lf 103915996995733) (lf 136347495432232) (lf 103915996995733) (lf 103915996995733)) (node (lf 64327403610133) (lf 1099000914021089292) (lf 64327403610133) (lf 64327403610133)) (node (lf 9445854497302812360888) (lf 8117450179329202356244) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10134659219) (lf 927843788759089210) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150619963546) (lf 131956428636204) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778327) (lf 16375513183) (lf 778327) (lf 778327)) (node (lf 9445859000902036996286) (lf 134153036005436) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270351) (lf 138553499082876) (lf 270351) (lf 270351)) (node (lf 12027736550504854511682) (lf 1008923976758116410) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282160193960349040680) (lf 7248535640) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3162419) (lf 882806687940509752) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1335431) (lf 3244397) (lf 7248478288) (lf 1335431)) (node (lf 11745452175) (lf 927853678659469340) (lf 11745452175) (lf 11745452175)) (node (lf 113813078204559) (lf 8855419057754612645974) (lf 113813078204559) (lf 113813078204559)) (node (lf 112434676557187077582389300) (lf 891789697939456012) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 42333143965709) (lf 10939269160) (lf 42333143965709) (lf 42333143965709)) (node (lf 93696104730989123407757334) (lf 123159932780584) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1108007568553951382) (lf 122605479329812) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16846250203) (lf 11140726822) (lf 16846250203) (lf 16846250203))) (node (node (lf 12147925139) (lf 15033983040) (lf 12147925139) (lf 12147925139)) (node (lf 35738221912093) (lf 9297996781644673400884) (lf 35738221912093) (lf 35738221912093)) (node (lf 942183) (lf 103361341546556) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 13556645962) (lf 3187075) (lf 3187075))) (node (node (lf 1826971) (lf 1008901983706660880) (lf 1826971) (lf 1826971)) (node (lf 15570878660) (lf 15033073728) (lf 15570878660) (lf 15570878660)) (node (lf 16040943819) (lf 103363220307976) (lf 16040943819) (lf 16040943819)) (node (lf 3408193) (lf 8560280143281303289912) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 1098999263142838360) (lf 10000343173)) (node (lf 92487031319406406334308386) (lf 131948912214044) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1728595) (lf 107764958093380) (lf 1728595) (lf 1728595)) (node (lf 2023543) (lf 9003056020057410568204) (lf 2023543) (lf 2023543))) (node (node (lf 5301739535) (lf 119857706909740) (lf 5301739535) (lf 5301739535)) (node (lf 35737953558581) (lf 837769590141796396) (lf 35737953558581) (lf 35737953558581)) (node (lf 121510733439131) (lf 14966784056) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224719037) (lf 127554758180906) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12416376969) (lf 113262784577614) (lf 12416376969) (lf 12416376969)) (node (lf 516151) (lf 9150566944242804670516) (lf 516151) (lf 516151)) (node (lf 1990819) (lf 108858027212870) (lf 1990819) (lf 1990819)) (node (lf 3293453) (lf 14764703832) (lf 3293453) (lf 3293453))) (node (node (lf 417827) (lf 9150512881256066826256) (lf 417827) (lf 417827)) (node (lf 120410282221707) (lf 981896874993287244) (lf 120410282221707) (lf 120410282221707)) (node (lf 110016824881924623227781164) (lf 846751503984590856) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3293511) (lf 1044938474622943292) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355835527) (lf 13086916643) (lf 13355835527) (lf 13355835527)) (node (lf 8929061901273685835922) (lf 136347495268392) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8929206034056095482002) (lf 9396019212) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077753) (lf 9002758786880050085908) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 44531361882121) (lf 1135014320561684532) (lf 44531361882121) (lf 44531361882121)) (node (lf 1531963) (lf 123158993141804) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 14094426194) (lf 68725718605853) (lf 68725718605853)) (node (lf 115457138689183988937637950) (lf 111063023042616) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698111123) (lf 138551552344148) (lf 14698111123) (lf 14698111123)) (node (lf 1630403) (lf 9150503894947532996662) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 14965997648) (lf 7047274535) (lf 7047274535)) (node (lf 3522847) (lf 1098969576328855590) (lf 3522847) (lf 3522847))) (node (node (lf 8486322024707295297670) (lf 2953117724) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551710789) (lf 963883575726997582) (lf 59928551710789) (lf 59928551710789)) (node (lf 1974385) (lf 111060070252556) (lf 1974385) (lf 1974385)) (node (lf 3293521) (lf 909834882237677636) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 548869) (lf 3195235) (lf 108858899562566) (lf 548869)) (node (lf 1053944578863022218) (lf 100061195714588) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 120960038027460) (lf 981902372551442516) (lf 120960038027460) (lf 120960038027460)) (node (lf 16846315699) (lf 846753701128798220) (lf 16846315699) (lf 16846315699))) (node (node (lf 9597722763) (lf 13086916636) (lf 9597722763) (lf 9597722763)) (node (lf 134702859493557) (lf 123158993141800) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327135043605) (lf 1004393986301149204) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153058410180968632) (lf 945837291514511380) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12013723795) (lf 123158390063162) (lf 12013723795) (lf 12013723795)) (node (lf 35738222026797) (lf 9150395804158429397038) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827031) (lf 1044926379995160614) (lf 1827031) (lf 1827031)) (node (lf 8658067521) (lf 115461874925636) (lf 8658067521) (lf 8658067521))) (node (node (lf 778267) (lf 810727101253779472) (lf 778267) (lf 778267)) (node (lf 14430101703) (lf 112155823800384) (lf 14430101703) (lf 14430101703)) (node (lf 136905372803303) (lf 120953527591004) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326259) (lf 8117477220718175928376) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1597579) (lf 3375473) (lf 1098999263142838352) (lf 1597579)) (node (lf 16040452239) (lf 1080976068271767580) (lf 16040452239) (lf 16040452239)) (node (lf 999912930287337614) (lf 1117015867252473942) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 136905641320629) (lf 909804096448970764) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 81000834017446539126980612) (lf 138549404860456) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101717107859607) (lf 1135043453861691432) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549304248486510676) (lf 81371108990996) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 68727732019261) (lf 127554489745446) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 5838921751) (lf 136352529055808) (lf 5838921751) (lf 5838921751)) (node (lf 68723570810925) (lf 1116991671687970868) (lf 68723570810925) (lf 68723570810925)) (node (lf 1925349) (lf 122608700489796) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 13556875338) (lf 3285391) (lf 3285391))) (node (node (lf 1564815) (lf 7527109330774125920272) (lf 1564815) (lf 1564815)) (node (lf 15570878600) (lf 981902372551442496) (lf 15570878600) (lf 15570878600)) (node (lf 15772246187) (lf 9127460872) (lf 15772246187) (lf 15772246187)) (node (lf 3522881) (lf 7748515319844572790844) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 3375485) (lf 1099005860212736104) (lf 13221666949)) (node (lf 102816619602099) (lf 1080981565829988380) (lf 102816619602099) (lf 102816619602099)) (node (lf 63228026183699) (lf 1004384089891045384) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712130803) (lf 101165002326036) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745239183) (lf 136352529055788) (lf 11745239183) (lf 11745239183)) (node (lf 66524816023607) (lf 1116992771199516716) (lf 66524816023607) (lf 66524816023607)) (node (lf 120410684874907) (lf 13153894463) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606975676) (lf 103366038880306) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12416458889) (lf 1080977167783411747) (lf 12416458889) (lf 12416458889)) (node (lf 1564847) (lf 9298276004821570879540) (lf 1564847) (lf 1564847)) (node (lf 7852597349) (lf 1099000917913403462) (lf 7852597349) (lf 7852597349)) (node (lf 3490065) (lf 127558113624156) (lf 3490065) (lf 3490065))) (node (node (lf 1368103) (lf 1134986279256752144) (lf 1368103) (lf 1368103)) (node (lf 129206509461643) (lf 1135019264605585484) (lf 129206509461643) (lf 129206509461643)) (node (lf 7449960527) (lf 81373255860236) (lf 7449960527) (lf 7449960527)) (node (lf 3244363) (lf 8117513251714218213436) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7305658333200028598407) (lf 107212048072720) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64325255864371) (lf 98960341893160) (lf 64325255864371) (lf 64325255864371)) (node (lf 48933972369429) (lf 1004410478438940684) (lf 48933972369429) (lf 48933972369429)) (node (lf 113643749955258445950812216) (lf 7231952420594004721684) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10035389081661512728584) (lf 918841538581725238) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 103916399648939) (lf 1117005965339246636) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718491165) (lf 778328) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105567) (lf 127555697705016) (lf 2105567) (lf 2105567))) (node (node (lf 981886983751221386) (lf 1080981571400237142) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11953940565911115702338) (lf 1116992771199762486) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15638257863) (lf 115455096979538) (lf 15638257863) (lf 15638257863)) (node (lf 3162411) (lf 93464394596394) (lf 3162411) (lf 3162411))) (node (node (lf 57728185999369) (lf 138546786926620) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928551710733) (lf 1135020364117213262) (lf 59928551710733) (lf 59928551710733)) (node (lf 13577380161132323242064) (lf 120955675049996) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3277139) (lf 107758045757508) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342691) (lf 1044946171204337738) (lf 77978150488493595035746308)) (node (lf 59926403964941) (lf 1116994970222805020) (lf 59926403964941) (lf 59926403964941)) (node (lf 120960037978252) (lf 1135024762163740756) (lf 120960037978252) (lf 120960037978252)) (node (lf 68727597867123) (lf 7305793435686459179020) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11476787339) (lf 15033983004) (lf 11476787339) (lf 11476787339)) (node (lf 1098981675520925874) (lf 1135020364117164072) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 103367511432038939215151126) (lf 891794096455729172) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8255332443) (lf 9003001981259928535060) (lf 8255332443) (lf 8255332443))) (node (node (lf 14161436819) (lf 112161125400640) (lf 14161436819) (lf 14161436819)) (node (lf 33539064504349) (lf 1008923975952810030) (lf 33539064504349) (lf 33539064504349)) (node (lf 123709958095008) (lf 846774592856358962) (lf 123709958095008) (lf 123709958095008)) (node (lf 17249050873) (lf 13154222148) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319067) (lf 123154966216720) (lf 1319067) (lf 1319067)) (node (lf 14430036103) (lf 1135019264605519936) (lf 14430036103) (lf 14430036103)) (node (lf 16175145189) (lf 76974940848136) (lf 16175145189) (lf 16175145189)) (node (lf 3309881) (lf 101160975990840) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1089541) (lf 3178869) (lf 990907372917162066) (lf 1089541)) (node (lf 1425552) (lf 963883575726948380) (lf 1425552) (lf 1425552)) (node (lf 62127843434573) (lf 9298276023513268551766) (lf 62127843434573) (lf 62127843434573)) (node (lf 136905641205941) (lf 990868890010124300) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 79174300680324) (lf 10939269164) (lf 79174300680324) (lf 79174300680324)) (node (lf 135801968418983) (lf 837768490630152236) (lf 135801968418983) (lf 135801968418983)) (node (lf 189124053770324) (lf 14966636582) (lf 189124053770324) (lf 189124053770324)) (node (lf 68727329235005) (lf 103365502009386) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1761431) (lf 112163272949836) (lf 1761431) (lf 1761431)) (node (lf 12685099188) (lf 9150503893848021368884) (lf 12685099188) (lf 12685099188)) (node (lf 1925351) (lf 122608700555332) (lf 1925351) (lf 1925351)) (node (lf 3178761) (lf 14764703824) (lf 3178761) (lf 3178761))) (node (node (lf 2214830097) (lf 123154966511632) (lf 2214830097) (lf 2214830097)) (node (lf 99740291233317385855918146) (lf 136354475212864) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 68727060930605) (lf 127552476479496) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227973) (lf 9002893916859104002108) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2617319431) (lf 3506557) (lf 2617319431) (lf 2617319431)) (node (lf 133603213615283) (lf 138553498501148) (lf 133603213615283) (lf 133603213615283)) (node (lf 133605361377491) (lf 945830694914506760) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880279) (lf 9932767252) (lf 16577880279) (lf 16577880279))) (node (node (lf 11745222791) (lf 918841538044854318) (lf 11745222791) (lf 11745222791)) (node (lf 66524279119913) (lf 1116994970222805036) (lf 66524279119913) (lf 66524279119913)) (node (lf 9224371956933029609626) (lf 14966898758) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056887) (lf 11946033202) (lf 1056887) (lf 1056887))) (node (node (lf 101165137297544) (lf 119857706909780) (lf 101165137297544) (lf 101165137297544)) (node (lf 11806492703664705601568) (lf 8855274924974350483510) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852564549) (lf 122609103208522) (lf 7852564549) (lf 7852564549)) (node (lf 3293461) (lf 134155988795496) (lf 3293461) (lf 3293461))) (node (node (lf 88859811084653856798556166) (lf 9298122862643030704144) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8634004080183119200394) (lf 9298122895628379537484) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194343) (lf 666609717912698892) (lf 16175194343) (lf 16175194343)) (node (lf 3359055) (lf 1044938474623008828) (lf 3359055) (lf 3359055)))) (node (node (node (lf 9740061023700435124228) (lf 1116999919636250640) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 33538930286613) (lf 100059853537320) (lf 33538930286613) (lf 33538930286613)) (node (lf 64327135158341) (lf 945832893937762316) (lf 64327135158341) (lf 64327135158341)) (node (lf 136905775554793) (lf 7231970434992514236436) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 9731940489) (lf 123157517459510) (lf 9731940489) (lf 9731940489)) (node (lf 138001394393259) (lf 131948912214060) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103053766861) (lf 14967079004) (lf 139103053766861) (lf 139103053766861)) (node (lf 2056415) (lf 108864268189756) (lf 2056415) (lf 2056415))) (node (node (lf 51131384569877) (lf 123159933640794) (lf 51131384569877) (lf 51131384569877)) (node (lf 97926681115943859833552900) (lf 1117015865104990262) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781959) (lf 1044950569250971730) (lf 16577781959) (lf 16577781959)) (node (lf 3391789) (lf 9002893911361545863218) (lf 3391789) (lf 3391789))) (node (node (lf 58827831894059) (lf 5637505052) (lf 58827831894059) (lf 58827831894059)) (node (lf 59929625501773) (lf 9150548944137946316878) (lf 59929625501773) (lf 59929625501773)) (node (lf 140753663541480) (lf 747674509863337996) (lf 140753663541480) (lf 140753663541480)) (node (lf 3490135) (lf 945863679793578052) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335429) (lf 3309929) (lf 1044946171472969802) (lf 1335429)) (node (lf 1433647) (lf 5637668892) (lf 1433647) (lf 1433647)) (node (lf 100949364644900102929465358) (lf 136354475212884) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 68727597867061) (lf 882782498684698636) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13624500363) (lf 138551552344092) (lf 13624500363) (lf 13624500363)) (node (lf 1098981675520925844) (lf 138546787287080) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 135804116164759) (lf 122605479264276) (lf 135804116164759) (lf 135804116164759)) (node (lf 16980599003) (lf 103365233573926) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182836931262867980292) (lf 13086916672) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 68723570860061) (lf 819754093865517108) (lf 68723570860061) (lf 68723570860061)) (node (lf 843877) (lf 1099000916571226162) (lf 843877) (lf 843877)) (node (lf 17249018081) (lf 13288276038) (lf 17249018081) (lf 17249018081))) (node (node (lf 1826977) (lf 79169132527632) (lf 1826977) (lf 1826977)) (node (lf 15637995717) (lf 123159127375936) (lf 15637995717) (lf 15637995717)) (node (lf 1925227) (lf 91268592222216) (lf 1925227) (lf 1925227)) (node (lf 3506491) (lf 9002956965054864048184) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1409392645) (lf 3309941) (lf 9003002015344788996178) (lf 1409392645)) (node (lf 16107552912) (lf 1117005965339246620) (lf 16107552912) (lf 16107552912)) (node (lf 1513271052884099148) (lf 1135039062526099568) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 1135043461982863540) (lf 1044912086343942156) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 112159649513604) (lf 113260637044780) (lf 112159649513604) (lf 112159649513604)) (node (lf 9076653869361651925142) (lf 963869282075574316) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 104576584825608357357961242) (lf 12819251250) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245789) (lf 11409162282) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429642887) (lf 123158994116684) (lf 14429642887) (lf 14429642887)) (node (lf 138551150198964) (lf 123157382594612) (lf 138551150198964) (lf 138551150198964)) (node (lf 1990891) (lf 122608700719172) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 14093582418) (lf 3293449) (lf 3293449))) (node (node (lf 1843361) (lf 927820693713305616) (lf 1843361) (lf 1843361)) (node (lf 120410416455883) (lf 1008919579919499340) (lf 120410416455883) (lf 120410416455883)) (node (lf 110016824881924623630630956) (lf 9002812823478508863496) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3162439) (lf 909830484728037436) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10134560903) (lf 3408255) (lf 10134560903) (lf 10134560903)) (node (lf 6863008549520194945170) (lf 4295327784) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1089990970954113218) (lf 1044909887320743944) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577650871) (lf 9932996628) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187857) (lf 1116999921649516590) (lf 1187857) (lf 1187857)) (node (lf 136901614297269) (lf 15032909868) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725718605909) (lf 655423) (lf 68725718605909) (lf 68725718605909)) (node (lf 1007727) (lf 134152364916786) (lf 1007727) (lf 1007727))) (node (node (lf 3959660571) (lf 15033073731) (lf 3959660571) (lf 3959660571)) (node (lf 581699) (lf 100061195796534) (lf 581699) (lf 581699)) (node (lf 134155989721284) (lf 111057922941002) (lf 134155989721284) (lf 134155989721284)) (node (lf 3490077) (lf 9002893904764476096550) (lf 3490077) (lf 3490077))) (node (node (lf 819750800901554310) (lf 1080987065535823888) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388921925) (lf 1117015866581385292) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943791) (lf 101164465455116) (lf 16040943791) (lf 16040943791)) (node (lf 3178833) (lf 1044938474891575356) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9731907719) (lf 100066497314844) (lf 9731907719) (lf 9731907719)) (node (lf 11363716799950966136852) (lf 1135007169977434152) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 64327672078421) (lf 990868890211549196) (lf 64327672078421) (lf 64327672078421)) (node (lf 141303956283577) (lf 9002857866071852417044) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1543675923) (lf 1135014320695902262) (lf 1543675923) (lf 1543675923)) (node (lf 138001260044443) (lf 123159664312364) (lf 138001260044443) (lf 138001260044443)) (node (lf 138553297944780) (lf 1564780) (lf 138553297944780) (lf 138553297944780)) (node (lf 2023615) (lf 12617187388) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736280076) (lf 131956429316208) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1026932878448541828) (lf 1135009369000771642) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 1099000918718709842) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 8117414170323392626744) (lf 3359023) (lf 3359023))) (node (node (lf 90068884532267569981440010) (lf 138546786959388) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51132458639373) (lf 9150566958536455831630) (lf 51132458639373) (lf 51132458639373)) (node (lf 7718199347) (lf 828739303156154380) (lf 7718199347) (lf 7718199347)) (node (lf 3342681) (lf 990899676335767620) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 1098986069003436100) (lf 90117)) (node (lf 837765199679471754) (lf 1116991671687872540) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 112713566560397) (lf 9150666037728258162766) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577880275) (lf 7231970430594467725324) (lf 16577880275) (lf 16577880275))) (node (node (lf 2885787659) (lf 112163272884252) (lf 2885787659) (lf 2885787659)) (node (lf 134702859460787) (lf 138546787123240) (lf 134702859460787) (lf 134702859460787)) (node (lf 64327672045637) (lf 12819005460) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153058410315284664) (lf 9002893894868871446548) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10403094675) (lf 102265520816186) (lf 10403094675) (lf 10403094675)) (node (lf 9224227823600260169882) (lf 136354475212844) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778319) (lf 16376389748) (lf 778319) (lf 778319)) (node (lf 2105473) (lf 108864805060676) (lf 2105473) (lf 2105473))) (node (node (lf 516129) (lf 1117024662070427760) (lf 516129) (lf 516129)) (node (lf 12027664488512300269574) (lf 1117015865373425722) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282196222757368004648) (lf 14966161496) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3227955) (lf 8117450199120411656248) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1597575) (lf 3309933) (lf 134148203937872) (lf 1597575)) (node (lf 16040452267) (lf 112155823800348) (lf 16040452267) (lf 16040452267)) (node (lf 131405532717199) (lf 9150566962934502342742) (lf 131405532717199) (lf 131405532717199)) (node (lf 112434528969722038816768052) (lf 891789699281633292) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 42334217707533) (lf 15033720872) (lf 42334217707533) (lf 42334217707533)) (node (lf 101717107957927) (lf 131956428636200) (lf 101717107957927) (lf 101717107957927)) (node (lf 1108007568553853078) (lf 990873288258060308) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846250171) (lf 115459861659686) (lf 16846250171) (lf 16846250171))) (node (node (lf 12147925125) (lf 131952334995520) (lf 12147925125) (lf 12147925125)) (node (lf 68723839311917) (lf 918833285130879028) (lf 68723839311917) (lf 68723839311917)) (node (lf 942187) (lf 1004411581708681284) (lf 942187) (lf 942187)) (node (lf 3195139) (lf 115462277578826) (lf 3195139) (lf 3195139))) (node (node (lf 1237135) (lf 7527082309176361648144) (lf 1237135) (lf 1237135)) (node (lf 13289160840) (lf 131948912214080) (lf 13289160840) (lf 13289160840)) (node (lf 16040943787) (lf 107761266884616) (lf 16040943787) (lf 16040943787)) (node (lf 3440961) (lf 990893080339775544) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221568645) (lf 3539321) (lf 134148204101720) (lf 13221568645)) (node (lf 92487031301390908245950482) (lf 138546787287068) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 50033618231379) (lf 120959097626716) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121147479) (lf 91269397528596) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301985295) (lf 15033720876) (lf 5301985295) (lf 5301985295)) (node (lf 31339772813353) (lf 100059853537324) (lf 31339772813353) (lf 31339772813353)) (node (lf 138003542139083) (lf 12819333180) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224522429) (lf 11409391658) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10805747849) (lf 963883583041880142) (lf 10805747849) (lf 10805747849)) (node (lf 516143) (lf 1117015864970772532) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 122608834773062) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326221) (lf 15570108504) (lf 3326221) (lf 3326221))) (node (node (lf 1368227) (lf 963849490866536464) (lf 1368227) (lf 1368227)) (node (lf 129206375243915) (lf 123158993207372) (lf 129206375243915) (lf 129206375243915)) (node (lf 1957999) (lf 74774039101448) (lf 1957999) (lf 1957999)) (node (lf 3342663) (lf 103361341423676) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208417415) (lf 89619861569552) (lf 11208417415) (lf 11208417415)) (node (lf 1482805) (lf 138546786959400) (lf 1482805) (lf 1482805)) (node (lf 51133264076883) (lf 14966423564) (lf 51133264076883) (lf 51133264076883)) (node (lf 66528305946681) (lf 7231925398996240449556) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10035172900632860393480) (lf 837769597188259894) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 33539064487979) (lf 1080976068271767596) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718556749) (lf 14093639762) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105595) (lf 12348686392) (lf 2105595) (lf 2105595))) (node (node (lf 12550627467) (lf 981902379597906006) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 7896134305132256542774) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 122610311200848) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 828755795830571050) (lf 3162407) (lf 3162407))) (node (node (lf 31338833174537) (lf 4295295004) (lf 31338833174537) (lf 31338833174537)) (node (lf 42336231399437) (lf 981897974504915022) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856946281) (lf 9395896332) (lf 62129856946281) (lf 62129856946281)) (node (lf 3342673) (lf 7748542345840383574084) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 90119) (lf 3228003) (lf 1098987168514834502) (lf 90119)) (node (lf 8633913991695749628042) (lf 1116992771199516700) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 990904631520952460) (lf 123159664312404) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16309182643) (lf 846753701665669132) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403029131) (lf 117660831105052) (lf 10403029131) (lf 10403029131)) (node (lf 134702591025301) (lf 1117004865827602472) (lf 134702591025301) (lf 134702591025301)) (node (lf 1761367) (lf 846758100181942292) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 8117513229723985657876) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 1080966176089964602) (lf 14161207443) (lf 14161207443)) (node (lf 35738222026781) (lf 1008918478394589230) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827023) (lf 1099000915765919782) (lf 1827023) (lf 1827023)) (node (lf 8658034801) (lf 13154058308) (lf 8658034801) (lf 8658034801))) (node (node (lf 188431) (lf 918813493921284112) (lf 188431) (lf 188431)) (node (lf 15503843527) (lf 963882476215304256) (lf 15503843527) (lf 15503843527)) (node (lf 16175145191) (lf 122610311331932) (lf 16175145191) (lf 16175145191)) (node (lf 3424565) (lf 8560199078488010473528) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335443) (lf 3457393) (lf 127550597431376) (lf 1335443)) (node (lf 131403384971407) (lf 1117004865827602460) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071978770998050958) (lf 1135030265761988694) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 139104664576181) (lf 909804097791148044) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 81000834017453136196747268) (lf 98966985670700) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 135802102669479) (lf 837765192095219756) (lf 135802102669479) (lf 135802102669479)) (node (lf 189121973370964) (lf 122605479493652) (lf 189121973370964) (lf 189121973370964)) (node (lf 70926889492541) (lf 11140956198) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1237139) (lf 138549404860480) (lf 1237139) (lf 1237139)) (node (lf 68723570810909) (lf 1135006070465888308) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990885) (lf 945863680263340100) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 134153975529546) (lf 3293443) (lf 3293443))) (node (node (lf 1826959) (lf 837748701165731856) (lf 1826959) (lf 1826959)) (node (lf 15570862216) (lf 123159664312384) (lf 15570862216) (lf 15570862216)) (node (lf 1126030764498567338) (lf 115457848393736) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3547567) (lf 882808886963765308) (lf 3547567) (lf 3547567)))) (node (node (node (lf 882786900221427845) (lf 3391869) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 100617462112403) (lf 123159932780572) (lf 100617462112403) (lf 100617462112403)) (node (lf 102158438020456222141603906) (lf 12818907144) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130791) (lf 103364025614356) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892722831) (lf 138549404860460) (lf 13892722831) (lf 13892722831)) (node (lf 66524279136297) (lf 102258876825644) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029675210) (lf 13154902084) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606779068) (lf 107764085456946) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 828750302433935496) (lf 1117005970372755534) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11806208975238779568160) (lf 837769590544482358) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047258181) (lf 122609103142986) (lf 7047258181) (lf 7047258181)) (node (lf 3522833) (lf 14764834908) (lf 3522833) (lf 3522833))) (node (node (lf 30239724216359) (lf 1008923973939544080) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314768011) (lf 1008923977966075980) (lf 129207314768011) (lf 129207314768011)) (node (lf 7449927759) (lf 6789068428839538032652) (lf 7449927759) (lf 7449927759)) (node (lf 3293515) (lf 8560235109484052758588) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1122313) (lf 963877532305375248) (lf 1122313) (lf 1122313)) (node (lf 33538661834773) (lf 918833285130780712) (lf 33538661834773) (lf 33538661834773)) (node (lf 51132995625029) (lf 1004411577950584844) (lf 51132995625029) (lf 51132995625029)) (node (lf 113643491687329514818043960) (lf 7748461254658811691028) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10035389081661512712200) (lf 927841589735833654) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 103916399648923) (lf 1135020364117164076) (lf 103916399648923) (lf 103916399648923)) (node (lf 12839492372788973043788) (lf 1826904) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 2105535) (lf 12348915768) (lf 2105535) (lf 2105535))) (node (node (lf 15944730714125) (lf 1117010368419266646) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953868503918561476612) (lf 8043744286519220420662) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15638257831) (lf 122609640079442) (lf 15638257831) (lf 15638257831)) (node (lf 3244331) (lf 7231970451485188653106) (lf 3244331) (lf 3244331))) (node (node (lf 1333122668064743432) (lf 98959536521244) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 51132727140421) (lf 8043744299713359953998) (lf 51132727140421) (lf 51132727140421)) (node (lf 13577380161132323209296) (lf 127552744914956) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3293523) (lf 990899676335702084) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1106053) (lf 3178857) (lf 111057922818122) (lf 1106053)) (node (lf 59927477723149) (lf 1135009369000722460) (lf 59927477723149) (lf 59927477723149)) (node (lf 1695823) (lf 123159932780628) (lf 1695823) (lf 1695823)) (node (lf 66528306159701) (lf 7453367388276404027404) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13624270987) (lf 131952334995484) (lf 13624270987) (lf 13624270987)) (node (lf 9002857885867424759956) (lf 117653516222504) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103367511432038389123694614) (lf 1004411578487455764) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8255135803) (lf 93469628776486) (lf 8255135803) (lf 8255135803))) (node (node (lf 7748434236364146507923) (lf 112163272884288) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570860085) (lf 1008926174976098350) (lf 68723570860085) (lf 68723570860085)) (node (lf 1153045214564941984) (lf 1004410480989077554) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050865) (lf 134153572876356) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319063) (lf 79167790317584) (lf 1319063) (lf 1319063)) (node (lf 15503777927) (lf 113255335444544) (lf 15503777927) (lf 15503777927)) (node (lf 16712016101) (lf 630578719991365640) (lf 16712016101) (lf 16712016101)) (node (lf 3359035) (lf 1044936275599687736) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 3195253) (lf 115455969394770) (lf 872488965)) (node (lf 1966254) (lf 981897974504865820) (lf 1966254) (lf 1966254)) (node (lf 44535523155985) (lf 1080987070501879898) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104664461493) (lf 76973062357004) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 918813498284261508) (lf 13086752812) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 135801968418967) (lf 98960341893164) (lf 135801968418967) (lf 135801968418967)) (node (lf 1794139) (lf 12819185706) (lf 1794139) (lf 1794139)) (node (lf 68726792364093) (lf 107763548586026) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12282159251) (lf 963882483530252364) (lf 12282159251) (lf 12282159251)) (node (lf 138551150198964) (lf 9298077846437966217268) (lf 138551150198964) (lf 138551150198964)) (node (lf 1990887) (lf 990899676537126980) (lf 1990887) (lf 1990887)) (node (lf 3211529) (lf 15570108496) (lf 3211529) (lf 3211529))) (node (node (lf 4362346525) (lf 1008918476381323280) (lf 4362346525) (lf 4362346525)) (node (lf 99739700883462732043010058) (lf 138553498501184) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129722466349) (lf 9127690248) (lf 62129722466349) (lf 62129722466349)) (node (lf 3260741) (lf 891816085681651772) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764803079) (lf 3539325) (lf 4764803079) (lf 4764803079)) (node (lf 102816619585683) (lf 98959536521256) (lf 102816619585683) (lf 102816619585683)) (node (lf 120410953375891) (lf 1004418174752014344) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880247) (lf 115458653700116) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892706439) (lf 107214061338670) (lf 13892706439) (lf 13892706439)) (node (lf 66524816023593) (lf 1135009369000722476) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956382669815962) (lf 13557555274) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056879) (lf 11946098738) (lf 1056879) (lf 1056879))) (node (node (lf 101165808402568) (lf 119859854393428) (lf 101165808402568) (lf 101165808402568)) (node (lf 11806492703664705568800) (lf 9150422830154240180278) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443580645) (lf 990902975072010314) (lf 16443580645) (lf 16443580645)) (node (lf 3326229) (lf 16375513196) (lf 3326229) (lf 3326229))) (node (node (lf 88859811120682653817520134) (lf 1008926172962832400) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8634058123378647646346) (lf 1008926176989364300) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194319) (lf 91268860657676) (lf 16175194319) (lf 16175194319)) (node (lf 3457359) (lf 1098981670956761148) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1188972292462395396) (lf 1135014318145765392) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 64325524332597) (lf 918834384642424872) (lf 64325524332597) (lf 64325524332597)) (node (lf 46734814781461) (lf 1004418175020449804) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775554745) (lf 846758099175309332) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10805715085) (lf 123158390030390) (lf 10805715085) (lf 10805715085)) (node (lf 138001394393243) (lf 136347495596076) (lf 138001394393243) (lf 138001394393243)) (node (lf 139103322218701) (lf 15570821224) (lf 139103322218701) (lf 139103322218701)) (node (lf 2056383) (lf 111063291478076) (lf 2056383) (lf 2056383))) (node (node (lf 51131384569869) (lf 1117012567442522202) (lf 51131384569869) (lf 51131384569869)) (node (lf 15369609413) (lf 102260219052090) (lf 15369609413) (lf 15369609413)) (node (lf 16577781927) (lf 115455969452114) (lf 16577781927) (lf 16577781927)) (node (lf 3440941) (lf 97862441107506) (lf 3440941) (lf 3440941))) (node (node (lf 90068884532267570048622626) (lf 15032746012) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 51132727140365) (lf 9298122896727891165262) (lf 51132727140365) (lf 51132727140365)) (node (lf 1990771) (lf 8117369110137863028748) (lf 1990771) (lf 1990771)) (node (lf 3178841) (lf 8117513256112264724548) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1597573) (lf 3342697) (lf 115454627168336) (lf 1597573)) (node (lf 11142328850567594852366) (lf 15032909852) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100949364644900102929432590) (lf 138553498501204) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 66528305913909) (lf 8117450174931155845132) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7453250302387237781643) (lf 10939105320) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1499191) (lf 981902372551442472) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 945837291984273428) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980598971) (lf 107763280150566) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182981046450943836164) (lf 117660831105088) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35738221977645) (lf 837768491032854580) (lf 35738221977645) (lf 35738221977645)) (node (lf 876645) (lf 1004410481391730744) (lf 876645) (lf 876645)) (node (lf 17248952545) (lf 127556637229126) (lf 17248952545) (lf 17248952545))) (node (node (lf 1269911) (lf 918813493921415184) (lf 1269911) (lf 1269911)) (node (lf 13356277897) (lf 1117005965339246656) (lf 13356277897) (lf 13356277897)) (node (lf 7315742795) (lf 93467615510536) (lf 7315742795) (lf 7315742795)) (node (lf 3522875) (lf 990893079266000952) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 1098993765584830546) (lf 4630618117)) (node (lf 1966224) (lf 1135020364117164060) (lf 1966224) (lf 1966224)) (node (lf 1513254010252525584) (lf 1135043460572610680) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 1117027414004498612) (lf 76973062422540) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 112159850864772) (lf 10939433004) (lf 112159850864772) (lf 112159850864772)) (node (lf 9076653869361651826838) (lf 123157382332460) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357895706) (lf 11946156082) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245757) (lf 115460130095146) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14429905047) (lf 1080976073842098252) (lf 14429905047) (lf 14429905047)) (node (lf 16912982196) (lf 1116991671688134708) (lf 16912982196) (lf 16912982196)) (node (lf 1925315) (lf 1099000917779185732) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 120960372670546) (lf 3326217) (lf 3326217))) (node (node (lf 15100813457) (lf 7896134284241535614992) (lf 15100813457) (lf 15100813457)) (node (lf 129206509478091) (lf 9150512914241415659596) (lf 129206509478091) (lf 129206509478091)) (node (lf 110016382146554406048989228) (lf 7231952413996934955016) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3211591) (lf 909830486070214716) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208302727) (lf 3473791) (lf 11208302727) (lf 11208302727)) (node (lf 8929061901273753084066) (lf 113254932512808) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 981902380672499858) (lf 74774039224328) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9150697582724241866934) (lf 134150351650836) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9346855575561) (lf 1135014320159031342) (lf 9346855575561) (lf 9346855575561)) (node (lf 16711622839) (lf 136347495432236) (lf 16711622839) (lf 16711622839)) (node (lf 51133398294557) (lf 1564752) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007711) (lf 103366441533496) (lf 1007711) (lf 1007711))) (node (node (lf 6107144219) (lf 15033983060) (lf 6107144219) (lf 6107144219)) (node (lf 614467) (lf 123157516648502) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 122609103372362) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 891803991590617126) (lf 3522845) (lf 3522845))) (node (node (lf 1035927981531652258) (lf 1117015862554853392) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51132727140427) (lf 1135030265090900044) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040911055) (lf 103363488743436) (lf 16040911055) (lf 16040911055)) (node (lf 3211601) (lf 9003056046445689634876) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1122439) (lf 107214597963804) (lf 1122439) (lf 1122439)) (node (lf 103916265447603) (lf 123157785034792) (lf 103916265447603) (lf 103916265447603)) (node (lf 51133264076821) (lf 1044912086343999500) (lf 51133264076821) (lf 51133264076821)) (node (lf 136905641238713) (lf 882786896194338836) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3422724115) (lf 102265520652346) (lf 3422724115) (lf 3422724115)) (node (lf 7010609527555859234970) (lf 1117010363385823276) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138553499295948) (lf 884831) (lf 138553499295948) (lf 138553499295948)) (node (lf 1958111) (lf 120958896275516) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663780156267462668) (lf 136354475565176) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630279) (lf 1008919578711539770) (lf 1630279) (lf 1630279)) (node (lf 62129454243881) (lf 120952655151192) (lf 62129454243881) (lf 62129454243881)) (node (lf 3408175) (lf 8560136028093227171896) (lf 3408175) (lf 3408175))) (node (node (lf 102816082649227) (lf 837768490630152220) (lf 102816082649227) (lf 102816082649227)) (node (lf 59928551661581) (lf 9298140911126400680014) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577896691) (lf 8117396131735627300876) (lf 16577896691) (lf 16577896691)) (node (lf 3391835) (lf 107759388000324) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 909835983628353606) (lf 155653)) (node (lf 1053944579064422562) (lf 1135006070465789980) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 121509793849485) (lf 9298239990318203011150) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577880243) (lf 7305757406889440149516) (lf 16577880243) (lf 16577880243))) (node (node (lf 5033271307) (lf 113260637044764) (lf 5033271307) (lf 5033271307)) (node (lf 134702322573461) (lf 927853678659469352) (lf 134702322573461) (lf 134702322573461)) (node (lf 51132995510293) (lf 9932890132) (lf 51132995510293) (lf 51132995510293)) (node (lf 1121531563521933496) (lf 81369766690836) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12013707411) (lf 981886984287633466) (lf 12013707411) (lf 12013707411)) (node (lf 1548349) (lf 138553498501164) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 882796792805621798) (lf 1843423) (lf 1843423)) (node (lf 8658067577) (lf 111063828348996) (lf 8658067577) (lf 8658067577))) (node (node (lf 778273) (lf 1135039060579942512) (lf 778273) (lf 778273)) (node (lf 12027736546106338197510) (lf 1135030263882940474) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196226605860044840) (lf 134155384815704) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3277107) (lf 9002893914660080746552) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1204363) (lf 3342701) (lf 1044956066809086032) (lf 1204363)) (node (lf 11745419407) (lf 963882476215304220) (lf 11745419407) (lf 11745419407)) (node (lf 131405532684431) (lf 9298140915524447191126) (lf 131405532684431) (lf 131405532684431)) (node (lf 112434676543674628493180980) (lf 909804095912099852) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 42334217805837) (lf 15033983016) (lf 42334217805837) (lf 42334217805837)) (node (lf 101717107957911) (lf 136354475212840) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798001593970114710) (lf 1004423673115541524) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 11140792358) (lf 16846119099) (lf 16846119099))) (node (node (lf 98966046916740) (lf 131954482479168) (lf 98966046916740) (lf 98966046916740)) (node (lf 68723839311901) (lf 98961684168756) (lf 68723839311901) (lf 68723839311901)) (node (lf 106994141370981130044981282) (lf 909834883244310596) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 13556711498) (lf 3219847) (lf 3219847))) (node (node (lf 1564823) (lf 1008905282241593360) (lf 1564823) (lf 1564823)) (node (lf 127556637982856) (lf 136347495596096) (lf 127556637982856) (lf 127556637982856)) (node (lf 16846250187) (lf 108860778528776) (lf 16846250187) (lf 16846250187)) (node (lf 3473729) (lf 9003002001051137835064) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 9003056064037875679324) (lf 10000375941)) (node (lf 92487031319405306755432466) (lf 981902372551442460) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 63227623530515) (lf 12818677855) (lf 63227623530515) (lf 63227623530515)) (node (lf 8121147447) (lf 93468420816916) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956875) (lf 15033983020) (lf 9731956875) (lf 9731956875)) (node (lf 66524279136309) (lf 918834384642424876) (lf 66524279136309) (lf 66524279136309)) (node (lf 121510733373595) (lf 12617244732) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104664395965) (lf 134151828045866) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12416458901) (lf 123159128072270) (lf 12416458901) (lf 12416458901)) (node (lf 1564859) (lf 1135030263480287284) (lf 1564859) (lf 1564859)) (node (lf 1876069) (lf 990900776048754758) (lf 1876069) (lf 1876069)) (node (lf 3375377) (lf 884824) (lf 3375377) (lf 3375377))) (node (node (lf 1400995) (lf 981863889644453904) (lf 1400995) (lf 1400995)) (node (lf 129207314800843) (lf 1080976068271833164) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584211023) (lf 1098953083654373384) (lf 7584211023) (lf 7584211023)) (node (lf 3162443) (lf 1098981670956695612) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355901063) (lf 89619861864464) (lf 13355901063) (lf 13355901063)) (node (lf 33538930286643) (lf 123156979630120) (lf 33538930286643) (lf 33538930286643)) (node (lf 48933972369477) (lf 846753702135431180) (lf 48933972369477) (lf 48933972369477)) (node (lf 66527500640313) (lf 7748434233061047418900) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10035389073414974177288) (lf 100066497396790) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 94905178124558541550665754) (lf 1117004865827602476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51132995575837) (lf 14966997074) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105591) (lf 12348751928) (lf 2105591) (lf 2105591))) (node (node (lf 14698111115) (lf 123159664943190) (lf 14698111115) (lf 14698111115)) (node (lf 1728707) (lf 1008919578443104310) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 14966161488) (lf 16040927463) (lf 16040927463)) (node (lf 3309863) (lf 8117414162626811232298) (lf 3309863) (lf 3309863))) (node (node (lf 57728185999399) (lf 112155286634524) (lf 57728185999399) (lf 57728185999399)) (node (lf 59929625469003) (lf 123159127425102) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129722695761) (lf 115458116829196) (lf 62129722695761) (lf 62129722695761)) (node (lf 3162451) (lf 8560199085085080240196) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 155655) (lf 3260771) (lf 8117513257211776352326) (lf 155655)) (node (lf 33538124898317) (lf 102258876825628) (lf 33538124898317) (lf 33538124898317)) (node (lf 112713499443340) (lf 1080981565829988436) (lf 112713499443340) (lf 112713499443340)) (node (lf 9224480056519836713138) (lf 8117414146134136815628) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11476770955) (lf 119857706909724) (lf 11476770955) (lf 11476770955)) (node (lf 134702859460757) (lf 123159127375912) (lf 134702859460757) (lf 134702859460757)) (node (lf 48934106587207) (lf 882786897200971796) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615707) (lf 9002956945263654748180) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013756563) (lf 1135009371618508858) (lf 12013756563) (lf 12013756563)) (node (lf 68723839311931) (lf 1008919577906233390) (lf 68723839311931) (lf 68723839311931)) (node (lf 141302345474209) (lf 1004410480452206634) (lf 141302345474209) (lf 141302345474209)) (node (lf 8658034753) (lf 120959433146436) (lf 8658034753) (lf 8658034753))) (node (node (lf 778263) (lf 79170474573840) (lf 778263) (lf 778263)) (node (lf 13893165191) (lf 123158993141824) (lf 13893165191) (lf 13893165191)) (node (lf 16712016103) (lf 127550597431391) (lf 16712016103) (lf 16712016103)) (node (lf 3424567) (lf 909828287046959160) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3482023) (lf 1099005860212703312) (lf 1597587)) (node (lf 8781505959233624260750) (lf 1135019264605519900) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978770998018190) (lf 9150666042126304673878) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 139104933028069) (lf 9002920912068589207564) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 112709673787531) (lf 100066497314860) (lf 112709673787531) (lf 112709673787531)) (node (lf 135802102669463) (lf 1116988373152940076) (lf 135802102669463) (lf 135802102669463)) (node (lf 1549304248486510676) (lf 1099000914557960212) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 68727329366109) (lf 134151559610406) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1237127) (lf 138551552344128) (lf 1237127) (lf 1237127)) (node (lf 68723570745373) (lf 918833285667848244) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876163) (lf 1004418178778546244) (lf 1876163) (lf 1876163)) (node (lf 3318163) (lf 14093533264) (lf 3318163) (lf 3318163))) (node (node (lf 8191210140627507527822) (lf 1008908580776525840) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663051) (lf 1080981565829988416) (lf 1663051) (lf 1663051)) (node (lf 68726792478797) (lf 9127526408) (lf 68726792478797) (lf 68726792478797)) (node (lf 3178821) (lf 8117450201319434911804) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 133602945179827) (lf 131956428636188) (lf 133602945179827) (lf 133602945179827)) (node (lf 102158438002440724053245970) (lf 14966390792) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130775) (lf 107762072190996) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745222795) (lf 138551552344108) (lf 11745222795) (lf 11745222795)) (node (lf 35737953542185) (lf 102260219002924) (lf 35737953542185) (lf 35737953542185)) (node (lf 8191345281055680184474) (lf 13154115652) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1139548161054572732) (lf 108863597101106) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 87970997764232) (lf 1135020368882270286) (lf 87970997764232) (lf 87970997764232)) (node (lf 11806492703664705601592) (lf 7527109351664846848054) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7852630117) (lf 1004418179181199434) (lf 7852630117) (lf 7852630117)) (node (lf 3178773) (lf 134155183489116) (lf 3178773) (lf 3178773))) (node (node (lf 56628540203047) (lf 8855401004873196158992) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058124478226456770) (lf 8855401037858544992332) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7449731119) (lf 666609716033650700) (lf 7449731119) (lf 7449731119)) (node (lf 3342667) (lf 9002956967253887303740) (lf 3342667) (lf 3342667)))) (node (node (node (lf 22541129293831) (lf 123156242235408) (lf 22541129293831) (lf 22541129293831)) (node (lf 64325524299827) (lf 123157382332456) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327672045651) (lf 1004413776973873164) (lf 64327672045651) (lf 64327672045651)) (node (lf 113643749955258445145505848) (lf 8117396136133673811988) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 9731956877) (lf 107214598209590) (lf 9731956877) (lf 9731956877)) (node (lf 138001394393267) (lf 119852807913516) (lf 138001394393267) (lf 138001394393267)) (node (lf 123709890977997) (lf 14765514844) (lf 123709890977997) (lf 123709890977997)) (node (lf 2056439) (lf 134152767569976) (lf 2056439) (lf 2056439))) (node (node (lf 33537050976269) (lf 1135024766928781398) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940561512599404548) (lf 1008923976489680950) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911047) (lf 990907373118521426) (lf 16040911047) (lf 16040911047)) (node (lf 3309867) (lf 7748479285549995622450) (lf 3309867) (lf 3309867))) (node (node (lf 1400875) (lf 102258474057756) (lf 1400875) (lf 1400875)) (node (lf 59928820162629) (lf 1008923978100293710) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175194345) (lf 9396125708) (lf 16175194345) (lf 16175194345)) (node (lf 3342675) (lf 107759387934788) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1138821) (lf 3211625) (lf 945866979670638666) (lf 1138821)) (node (lf 1351112876580225036) (lf 112155286831132) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 44535523139655) (lf 1117012562409111636) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727597867109) (lf 882782498147827724) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11476885643) (lf 136352529055772) (lf 11476885643) (lf 11476885643)) (node (lf 1098979476296319124) (lf 15033073704) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 135804116164807) (lf 909808494965243924) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599027) (lf 97867675353126) (lf 16980599027) (lf 16980599027))) (node (node (lf 1220629) (lf 113260637044800) (lf 1220629) (lf 1220629)) (node (lf 33539064438813) (lf 6863008549512073887796) (lf 33539064438813) (lf 33539064438813)) (node (lf 1153045214564941984) (lf 122607492530226) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050849) (lf 111063962566726) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319055) (lf 123154966315024) (lf 1319055) (lf 1319055)) (node (lf 127008023109831) (lf 963883575726948416) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712081641) (lf 81372987424776) (lf 16712081641) (lf 16712081641)) (node (lf 3391803) (lf 1098979471933440056) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 3228021) (lf 1098993765584666706) (lf 1409359877)) (node (lf 16107552912) (lf 123159127375900) (lf 16107552912) (lf 16107552912)) (node (lf 62127843434513) (lf 1117015867520909402) (lf 62127843434513) (lf 62127843434513)) (node (lf 1135043461982863588) (lf 945832894810177548) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 918813498284261508) (lf 112161125400620) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7010591510958326464662) (lf 918833285130780716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398278219) (lf 11409285162) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658288700) (lf 108863060230186) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14429642899) (lf 981896882039767116) (lf 14429642899) (lf 14429642899)) (node (lf 138551150198964) (lf 1008919578308886580) (lf 138551150198964) (lf 138551150198964)) (node (lf 1892547) (lf 1044942872669577284) (lf 1892547) (lf 1892547)) (node (lf 3227913) (lf 884816) (lf 3227913) (lf 3227913))) (node (node (lf 4362346513) (lf 9150503874056812068880) (lf 4362346513) (lf 4362346513)) (node (lf 99740291179273090748661770) (lf 927853679062138956) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68726792233005) (lf 134149546344456) (lf 68726792233005) (lf 68726792233005)) (node (lf 3293509) (lf 891816086218522684) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4765048839) (lf 3359103) (lf 4765048839) (lf 4765048839)) (node (lf 133603213631667) (lf 100059182366760) (lf 133603213631667) (lf 133603213631667)) (node (lf 133605092909203) (lf 74773166751752) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781975) (lf 9932832788) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892968591) (lf 123156980588590) (lf 13892968591) (lf 13892968591)) (node (lf 11511308765289750364200) (lf 112155286831148) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1810525) (lf 13556768842) (lf 1810525) (lf 1810525)) (node (lf 1056863) (lf 127555295051826) (lf 1056863) (lf 1056863))) (node (node (lf 101165808386184) (lf 15033073699) (lf 101165808386184) (lf 101165808386184)) (node (lf 1597507) (lf 9297996782744185028662) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 1004423676739420234) (lf 15638241477) (lf 15638241477)) (node (lf 3391773) (lf 846767996659007526) (lf 3391773) (lf 3391773))) (node (node (lf 100617059360903) (lf 8855419019271705673744) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478159274122) (lf 8855419052257054507084) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194287) (lf 93467883945996) (lf 16175194287) (lf 16175194287)) (node (lf 3490127) (lf 990895279363031100) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1188972292932182022) (lf 10939072540) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 64325255864341) (lf 123157516566568) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135158293) (lf 76972190007308) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775456441) (lf 7748479269057321205780) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 720655664502898824) (lf 1116992774085738550) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 102816351084699) (lf 138546787287084) (lf 102816351084699) (lf 102816351084699)) (node (lf 123160135155916) (lf 15570108511) (lf 123160135155916) (lf 123160135155916)) (node (lf 2023663) (lf 12617121852) (lf 2023663) (lf 2023663))) (node (node (lf 85835946946058649289785356) (lf 1135026965952036954) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 13758931077) (lf 123157785083962) (lf 13758931077) (lf 13758931077)) (node (lf 15503777959) (lf 122609640243282) (lf 15503777959) (lf 15503777959)) (node (lf 3457325) (lf 9002956961756329164850) (lf 3457325) (lf 3457325))) (node (node (lf 90068884478223274941366282) (lf 131948911886364) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928820162573) (lf 1008926177123582030) (lf 59928820162573) (lf 59928820162573)) (node (lf 7852679251) (lf 6936804511016068513804) (lf 7852679251) (lf 7852679251)) (node (lf 3211609) (lf 945863681135755332) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1138823) (lf 3178861) (lf 120952453791824) (lf 1138823)) (node (lf 11142328850567594819598) (lf 136347495432220) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100949364644899552838074382) (lf 1135039055815114836) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 68727329169461) (lf 882782500026875916) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1155085) (lf 100066497314856) (lf 1155085) (lf 1155085)) (node (lf 31339772796967) (lf 123159664312360) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553951430) (lf 1004418175557320724) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16846315739) (lf 108862791794726) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182981059645083369476) (lf 119859854393408) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35738221977629) (lf 837768492375031860) (lf 35738221977629) (lf 35738221977629)) (node (lf 942181) (lf 882808887433527356) (lf 942181) (lf 942181)) (node (lf 1157563659344281824) (lf 13288439878) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 1269903) (lf 123154966347792) (lf 1269903) (lf 1269903)) (node (lf 15637995657) (lf 1135020364117164096) (lf 15637995657) (lf 15637995657)) (node (lf 7315742763) (lf 97865662087176) (lf 7315742763) (lf 7315742763)) (node (lf 3350935) (lf 101162318233656) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3375481) (lf 1044956066809086040) (lf 4630683653)) (node (lf 1466419) (lf 117653516222492) (lf 1466419) (lf 1466419)) (node (lf 12396716465226540220432) (lf 105013293342740) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1135041812513980596) (lf 1098955282677694476) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1171471) (lf 117658683621420) (lf 1171471) (lf 1171471)) (node (lf 9076653868811560468630) (lf 1116991671687872556) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439179) (lf 14966734898) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067049149) (lf 11409227818) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10134659209) (lf 1117004870861127756) (lf 10134659209) (lf 10134659209)) (node (lf 532543) (lf 1008923976355463220) (lf 532543) (lf 532543)) (node (lf 1925283) (lf 122608834707526) (lf 1925283) (lf 1925283)) (node (lf 3178765) (lf 14093746258) (lf 3178765) (lf 3178765))) (node (node (lf 319523) (lf 8043708236831480463376) (lf 319523) (lf 319523)) (node (lf 113813212455051) (lf 9298086866831360507980) (lf 113813212455051) (lf 113813212455051)) (node (lf 110016824881924623630434348) (lf 828737104132898824) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3227975) (lf 103359999246396) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355786375) (lf 3506559) (lf 13355786375) (lf 13355786375)) (node (lf 8929043885775664726162) (lf 5637505064) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1089988771729391762) (lf 666609717040283660) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2039929) (lf 7231871355800711905300) (lf 2039929) (lf 2039929))) (node (node (lf 44531361898509) (lf 107214463991860) (lf 44531361898509) (lf 44531361898509)) (node (lf 16711622837) (lf 138546787123244) (lf 16711622837) (lf 16711622837)) (node (lf 68725718605901) (lf 778320) (lf 68725718605901) (lf 68725718605901)) (node (lf 974943) (lf 107764488110136) (lf 974943) (lf 974943))) (node (node (lf 6107389979) (lf 131954482479188) (lf 6107389979) (lf 6107389979)) (node (lf 680003) (lf 1116992771199598646) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 1099000918181838922) (lf 7986815079) (lf 7986815079)) (node (lf 3440927) (lf 91265371340838) (lf 3440927) (lf 3440927))) (node (node (lf 1035923583015338118) (lf 1135030261064368144) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 59928820162635) (lf 9150666036628746534988) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040911023) (lf 107761535320076) (lf 16040911023) (lf 16040911023)) (node (lf 3244369) (lf 7453376426261984362564) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1122437) (lf 102265520603164) (lf 1122437) (lf 1122437)) (node (lf 101716973740181) (lf 112155286831144) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327403610181) (lf 76973062479884) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303956185273) (lf 7748515297854340235284) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5570207763) (lf 107214866481210) (lf 5570207763) (lf 5570207763)) (node (lf 9224227824150620029098) (lf 123159932780588) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826911) (lf 1826924) (lf 1826911) (lf 1826911)) (node (lf 1958079) (lf 127555966140476) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663781805736230924) (lf 136354475827320) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 56630687948871) (lf 981886979388637242) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642281) (lf 122610311200856) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457327) (lf 9002857885863061717048) (lf 3457327) (lf 3457327))) (node (node (lf 129205167055019) (lf 98960341893148) (lf 129205167055019) (lf 129205167055019)) (node (lf 59929625468941) (lf 1080987069696573518) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846332147) (lf 8560117989505461846028) (lf 16846332147) (lf 16846332147)) (node (lf 3490139) (lf 1098986069003272260) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 286725) (lf 3162467) (lf 108857557385286) (lf 286725)) (node (lf 1053937981793255562) (lf 918834384642424860) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 121509793800333) (lf 9298276019115222040654) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846315731) (lf 7453331359479384997900) (lf 16846315731) (lf 16846315731))) (node (node (lf 5033517067) (lf 113262784528412) (lf 5033517067) (lf 5033517067)) (node (lf 103916265447573) (lf 963882476215304232) (lf 103916265447573) (lf 103916265447573)) (node (lf 64327672045589) (lf 14966489108) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153058410315186360) (lf 990873288056635412) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14161191059) (lf 123157785894970) (lf 14161191059) (lf 14161191059)) (node (lf 35738222026805) (lf 1135043453861691436) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827035) (lf 91265841168422) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 13153992772) (lf 8658067569) (lf 8658067569))) (node (node (lf 221199) (lf 1135043458626453624) (lf 221199) (lf 221199)) (node (lf 12027736550504384708614) (lf 927853678659469376) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282196226605860028456) (lf 1044956066809110620) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3309875) (lf 909828285704781880) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1335435) (lf 3285391) (lf 120953527566416) (lf 1335435)) (node (lf 16040452263) (lf 123158993141788) (lf 16040452263) (lf 16040452263)) (node (lf 1071978770998051014) (lf 1080987070233444438) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104933028083) (lf 7748542315054057996300) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 80999653353768227677749252) (lf 136350381572136) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 135802102669491) (lf 138553498501160) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526426882133) (lf 1044916484390510612) (lf 66526426882133) (lf 66526426882133)) (node (lf 2072701) (lf 120957419880486) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 136350381572160) (lf 1237015) (lf 1237015)) (node (lf 33538661785629) (lf 123157382430772) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892581) (lf 1004413780731969604) (lf 1892581) (lf 1892581)) (node (lf 3252619) (lf 127556905664586) (lf 3252619) (lf 3252619))) (node (node (lf 1826967) (lf 9150395787665754980368) (lf 1826967) (lf 1826967)) (node (lf 127556637982856) (lf 138546787287104) (lf 127556637982856) (lf 127556637982856)) (node (lf 16846250155) (lf 111059801817096) (lf 16846250155) (lf 16846250155)) (node (lf 3506497) (lf 7305793462074738245692) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 1098999263142969436) (lf 13221601413)) (node (lf 92487031319406406267060242) (lf 123159664312348) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 63228026216531) (lf 666607518017028104) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986667575) (lf 97866467393556) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956871) (lf 136350381572140) (lf 9731956871) (lf 9731956871)) (node (lf 35737953558569) (lf 123157516566572) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003407855819) (lf 14966816828) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606975708) (lf 101167015591986) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12416360585) (lf 123159128334414) (lf 12416360585) (lf 12416360585)) (node (lf 1564855) (lf 9150666023434607001652) (lf 1564855) (lf 1564855)) (node (lf 7315726437) (lf 1044943972181205062) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 16375513176) (lf 3457297) (lf 3457297))) (node (node (lf 1466531) (lf 123154966675472) (lf 1466531) (lf 1466531)) (node (lf 120410416439435) (lf 1117004865827668044) (lf 120410416439435) (lf 120410416439435)) (node (lf 7584210991) (lf 9002956938666584981512) (lf 7584210991) (lf 7584210991)) (node (lf 3195211) (lf 945859281747066940) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13356032135) (lf 918841536031588368) (lf 13356032135) (lf 13356032135)) (node (lf 31339638579221) (lf 819754091852234792) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327403610195) (lf 882782499154460684) (lf 64327403610195) (lf 64327403610195)) (node (lf 113643749955258445950943288) (lf 6936804515414115024916) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10035389081661512728588) (lf 107214598045750) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 94905178124558541550600218) (lf 123159127375916) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718556701) (lf 1564760) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105583) (lf 120958627840056) (lf 2105583) (lf 2105583))) (node (node (lf 14698373275) (lf 123159665205334) (lf 14698373275) (lf 14698373275)) (node (lf 1613893) (lf 123157516812342) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 134155384815696) (lf 16577798375) (lf 16577798375)) (node (lf 3424553) (lf 846770195682263082) (lf 3424553) (lf 3424553))) (node (node (lf 57727112241161) (lf 15032713244) (lf 57727112241161) (lf 57727112241161)) (node (lf 51132458688525) (lf 1080977167783460942) (lf 51132458688525) (lf 51132458688525)) (node (lf 13577380161132323242088) (lf 9395961868) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3195219) (lf 909834884116725828) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 155659) (lf 3309923) (lf 111056580640842) (lf 155659)) (node (lf 59927477723179) (lf 123157785034780) (lf 59927477723179) (lf 59927477723179)) (node (lf 120960038027404) (lf 1117010363385823316) (lf 120960038027404) (lf 120960038027404)) (node (lf 2007157) (lf 846753703007846412) (lf 2007157) (lf 2007157))) (node (node (lf 13624254603) (lf 15033720860) (lf 13624254603) (lf 13624254603)) (node (lf 846777897163571348) (lf 1117005965339246632) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 65426915254343) (lf 1004410478975811604) (lf 65426915254343) (lf 65426915254343)) (node (lf 8389615675) (lf 990873288056700948) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161240211) (lf 1135014320964337722) (lf 14161240211) (lf 14161240211)) (node (lf 33539064504365) (lf 123156979941422) (lf 33539064504365) (lf 33539064504365)) (node (lf 140752589668572) (lf 1099000916034355242) (lf 140752589668572) (lf 140752589668572)) (node (lf 8657969217) (lf 127556503011396) (lf 8657969217) (lf 8657969217))) (node (node (lf 86441664369572614215221262) (lf 981863889643995152) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15503909063) (lf 1117004865827602496) (lf 15503909063) (lf 15503909063)) (node (lf 136905372803301) (lf 134155384815724) (lf 136905372803301) (lf 136905372803301)) (node (lf 3178809) (lf 9002920936257845018680) (lf 3178809) (lf 3178809)))) (node (node (node (lf 7158066364012550996100) (lf 3539313) (lf 134148204101712) (lf 7158066364012550996100)) (node (lf 16174669969) (lf 113255335444508) (lf 16174669969) (lf 16174669969)) (node (lf 8781650092016033906830) (lf 9298239994716249522262) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104933028021) (lf 76971720179724) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 112709673787525) (lf 102265520603180) (lf 112709673787525) (lf 112709673787525)) (node (lf 100617327796375) (lf 819754091852234796) (lf 100617327796375) (lf 100617327796375)) (node (lf 189124053770326) (lf 12819152934) (lf 189124053770326) (lf 189124053770326)) (node (lf 68727329366077) (lf 101166478721066) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1499287) (lf 927853686511222860) (lf 1499287) (lf 1499287)) (node (lf 139100906021045) (lf 1008918478797242420) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876131) (lf 107758515585092) (lf 1876131) (lf 1876131)) (node (lf 3326211) (lf 720976) (lf 3326211) (lf 3326211))) (node (node (lf 1318945) (lf 79170474868752) (lf 1318945) (lf 1318945)) (node (lf 50033081294923) (lf 123159932780608) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930637) (lf 120955406614536) (lf 68727060930637) (lf 68727060930637)) (node (lf 3195205) (lf 882808888305942588) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1543577607) (lf 3441021) (lf 1543577607) (lf 1543577607)) (node (lf 102816485367955) (lf 136354475212828) (lf 102816485367955) (lf 102816485367955)) (node (lf 102158438020455122562727954) (lf 846751503112175624) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130743) (lf 108861583835156) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892706443) (lf 107214061174830) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023605) (lf 123157785034796) (lf 66524816023605) (lf 66524816023605)) (node (lf 9224371956933029675162) (lf 14966882372) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609204125884) (lf 111062620389426) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 101165808402580) (lf 117660831105108) (lf 101165808402580) (lf 101165808402580)) (node (lf 96718788228421268288241696) (lf 837769591886659638) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693637) (lf 111057050468426) (lf 7315693637) (lf 7315693637)) (node (lf 3277077) (lf 15570141288) (lf 3277077) (lf 3277077))) (node (node (lf 56628540137479) (lf 9150548910053085855760) (lf 56628540137479) (lf 56628540137479)) (node (lf 8043708269824413548682) (lf 9150548943038434689100) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194347) (lf 666609716570521612) (lf 16175194347) (lf 16175194347)) (node (lf 3490125) (lf 990895278289256508) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1188959098322862084) (lf 123158389719056) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 64324987412501) (lf 1135006070465789992) (lf 64324987412501) (lf 64324987412501)) (node (lf 51132995624981) (lf 122604942393356) (lf 51132995624981) (lf 51132995624981)) (node (lf 113643749955257345633878072) (lf 9002839851673342902292) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 9731956873) (lf 981884785264377910) (lf 9731956873) (lf 9731956873)) (node (lf 103916399583387) (lf 15033073708) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103322218715) (lf 14764728412) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056431) (lf 107764756545596) (lf 2056431) (lf 2056431))) (node (node (lf 51129237020685) (lf 123159933378650) (lf 51129237020685) (lf 51129237020685)) (node (lf 11953940565910645915652) (lf 1008926175512969270) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911015) (lf 1004423677276291154) (lf 16040911015) (lf 16040911015)) (node (lf 3326251) (lf 7748515314347014651954) (lf 3326251) (lf 3326251))) (node (node (lf 32438747504683) (lf 4295327772) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535388872717) (lf 8855401038958056620110) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248952553) (lf 134149814779916) (lf 17248952553) (lf 17248952553)) (node (lf 3424599) (lf 1098986069003206724) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204357) (lf 3260777) (lf 111057922883658) (lf 1204357)) (node (lf 11068532865973856059404) (lf 113254932676636) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 61028331806795) (lf 131956428636244) (lf 61028331806795) (lf 61028331806795)) (node (lf 68727597867093) (lf 7748515293456293724172) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13624369291) (lf 138549404860444) (lf 13624369291) (lf 13624369291)) (node (lf 1098981675319574676) (lf 136347495596072) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 118211661586583) (lf 1004413777510744084) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599019) (lf 101166210285606) (lf 16980599019) (lf 16980599019))) (node (node (lf 46732801187861) (lf 113262784528448) (lf 46732801187861) (lf 46732801187861)) (node (lf 68723570860077) (lf 819754092523339828) (lf 68723570860077) (lf 68723570860077)) (node (lf 140752589668512) (lf 1004418177570586674) (lf 140752589668512) (lf 140752589668512)) (node (lf 17249018097) (lf 13288210502) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564833) (lf 810727101253910544) (lf 1564833) (lf 1564833)) (node (lf 8486466157489704943750) (lf 981897974504865856) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664621465828) (lf 8559955857719852957704) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3473723) (lf 945857082723811384) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630585349) (lf 3277173) (lf 990907373990936658) (lf 4630585349)) (node (lf 16107552912) (lf 1080977167783411740) (lf 16107552912) (lf 16107552912)) (node (lf 62127843418129) (lf 1135030266030424154) (lf 62127843418129) (lf 62127843418129)) (node (lf 9298276040563618513076) (lf 990868890010189836) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 112159850864778) (lf 112163272884268) (lf 112159850864778) (lf 112159850864778)) (node (lf 9076653869361651925158) (lf 98961684070444) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 50033349713947) (lf 14966669354) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792889672121417788) (lf 111062083518506) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12282159239) (lf 123158993854540) (lf 12282159239) (lf 12282159239)) (node (lf 16912982202) (lf 9150512901047276126260) (lf 16912982202) (lf 16912982202)) (node (lf 1892515) (lf 107759388057668) (lf 1892515) (lf 1892515)) (node (lf 3260681) (lf 16375513168) (lf 3260681) (lf 3260681))) (node (node (lf 1319057) (lf 9298077826646756917264) (lf 1319057) (lf 1319057)) (node (lf 99740291233316286277107722) (lf 8043708269816829296716) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 110016824881924623630630988) (lf 7748434226463977652232) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3342661) (lf 891816087560699964) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (node (lf 133603213598867) (lf 102258474057768) (lf 133603213598867) (lf 133603213598867)) (node (lf 133605361344659) (lf 990866691188293640) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577781943) (lf 120956211920916) (lf 16577781943) (lf 16577781943))) (node (node (lf 7600842263877932630150) (lf 123158389964846) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416639157) (lf 5637668908) (lf 12416639157) (lf 12416639157)) (node (lf 51133398294605) (lf 14966931530) (lf 51133398294605) (lf 51133398294605)) (node (lf 1007735) (lf 11946262578) (lf 1007735) (lf 1007735))) (node (node (lf 1269787) (lf 15033720916) (lf 1269787) (lf 1269787)) (node (lf 565315) (lf 918834384642506806) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 1044946171204460618) (lf 16443547845) (lf 16443547845)) (node (lf 3473693) (lf 882796792335859750) (lf 3473693) (lf 3473693))) (node (node (lf 127005875364007) (lf 9150566924451595370512) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679437) (lf 1080987069562355788) (lf 1679437) (lf 1679437)) (node (lf 16040943823) (lf 97865930522636) (lf 16040943823) (lf 16040943823)) (node (lf 3539279) (lf 9003002003250161090620) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1188972292932182020) (lf 10939105308) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 64325524299797) (lf 1116992771199516712) (lf 64325524299797) (lf 64325524299797)) (node (lf 51133264076869) (lf 122604942458892) (lf 51133264076869) (lf 51133264076869)) (node (lf 141303956283625) (lf 846758099712180244) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1204243) (lf 1135007172595253302) (lf 1204243) (lf 1204243)) (node (lf 138001260109995) (lf 981902372551442476) (lf 138001260109995) (lf 138001260109995)) (node (lf 138553499295962) (lf 15571083368) (lf 138553499295962) (lf 138553499295962)) (node (lf 2023647) (lf 115461338054716) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663781805736280084) (lf 131956429054064) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15369543813) (lf 1116994970222854202) (lf 15369543813) (lf 15369543813)) (node (lf 9076870068535266164902) (lf 1098993770618060882) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506477) (lf 846777890921480248) (lf 3506477) (lf 3506477))) (node (node (lf 90068884532266470469812234) (lf 136347495268380) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 59929625468997) (lf 8855419053356566134862) (lf 59929625468997) (lf 59929625468997)) (node (lf 7852679219) (lf 7453313345080875483148) (lf 7852679219) (lf 7852679219)) (node (lf 3277145) (lf 9002956971651933814852) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 127550328864848) (lf 1204359)) (node (lf 11745452199) (lf 138546787123228) (lf 11745452199) (lf 11745452199)) (node (lf 131405532717255) (lf 1008926177660452950) (lf 131405532717255) (lf 131405532717255)) (node (lf 112434676557187077582389332) (lf 7453376395475658784780) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 24740957921293) (lf 102265520603176) (lf 24740957921293) (lf 24740957921293)) (node (lf 93696104730989123407855638) (lf 1080981565829988392) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 999917328870719638) (lf 81370236518420) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846315707) (lf 111061815083046) (lf 16846315707) (lf 16846315707))) (node (node (lf 83418980840616371454885892) (lf 15033720896) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 68723839311925) (lf 9150422829054728552500) (lf 68723839311925) (lf 68723839311925)) (node (lf 876647) (lf 990895278490615868) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 134153707094086) (lf 3162371) (lf 3162371))) (node (node (lf 1564827) (lf 1116971880478507024) (lf 1564827) (lf 1564827)) (node (lf 15637979273) (lf 117653516222528) (lf 15637979273) (lf 15637979273)) (node (lf 7181262891) (lf 101164197019656) (lf 7181262891) (lf 7181262891)) (node (lf 3375425) (lf 1098979471933505592) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9463472261) (lf 3424633) (lf 120953527566424) (lf 9463472261)) (node (lf 32439284441139) (lf 15033073692) (lf 32439284441139) (lf 32439284441139)) (node (lf 1513271052884082704) (lf 105015977697340) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 1135043461982748852) (lf 990868891083964428) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 3154255887) (lf 117660831105068) (lf 3154255887) (lf 3154255887)) (node (lf 1515577) (lf 1135006070465789996) (lf 1515577) (lf 1515577)) (node (lf 138003542139091) (lf 12819300408) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224719069) (lf 120957688315946) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12416376981) (lf 1135019269370642508) (lf 12416376981) (lf 12416376981)) (node (lf 516155) (lf 8855401024664405458996) (lf 516155) (lf 516155)) (node (lf 1990851) (lf 1004418178912763974) (lf 1990851) (lf 1990851)) (node (lf 3195149) (lf 134154512400466) (lf 3195149) (lf 3195149))) (node (node (lf 352291) (lf 1008919575892967440) (lf 352291) (lf 352291)) (node (lf 129207314784459) (lf 963882476215369804) (lf 129207314784459) (lf 129207314784459)) (node (lf 110016824868412175078228012) (lf 846751502105542664) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3260743) (lf 990895278289190972) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208351879) (lf 3539327) (lf 11208351879) (lf 11208351879)) (node (lf 8929061900174174208146) (lf 15032746024) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1089990970752647314) (lf 12818939916) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528306077785) (lf 747678907909849108) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 18143082815497) (lf 123158390014004) (lf 18143082815497) (lf 18143082815497)) (node (lf 136351858475188) (lf 112155823800364) (lf 136351858475188) (lf 136351858475188)) (node (lf 51133398229021) (lf 1826896) (lf 51133398229021) (lf 51133398229021)) (node (lf 909407) (lf 108863999754296) (lf 909407) (lf 909407))) (node (node (lf 12550627475) (lf 136352529055828) (lf 12550627475) (lf 12550627475)) (node (lf 1614019) (lf 1008918478931460150) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 122609640030288) (lf 7047274567) (lf 7047274567)) (node (lf 3490079) (lf 1098969576328790054) (lf 3490079) (lf 3490079))) (node (node (lf 1035927981061849222) (lf 9150666003643397701648) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535388921869) (lf 9298276018015710412876) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040714415) (lf 108861046964236) (lf 16040714415) (lf 16040714415)) (node (lf 3260753) (lf 891820485607211076) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1187977) (lf 10939269148) (lf 1187977) (lf 1187977)) (node (lf 134702591025331) (lf 15032909864) (lf 134702591025331) (lf 134702591025331)) (node (lf 48933972254741) (lf 122604942622732) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153058410315284712) (lf 882786896731209748) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5570453523) (lf 918841538850160698) (lf 5570453523) (lf 5570453523)) (node (lf 9224227824150620029082) (lf 1117012562409111596) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778331) (lf 16376127604) (lf 778331) (lf 778331)) (node (lf 1827007) (lf 12617351228) (lf 1827007) (lf 1827007))) (node (node (lf 270363) (lf 138553498820732) (lf 270363) (lf 270363)) (node (lf 47834057990151) (lf 123157785247802) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282196226605860044900) (lf 127550328922200) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522863) (lf 7748515317645549535288) (lf 3522863) (lf 3522863))) (node (node (lf 129204361715851) (lf 918833285130780700) (lf 129204361715851) (lf 129204361715851)) (node (lf 100344827939107644646129676) (lf 1117015866715603022) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16443662547) (lf 828739304498331660) (lf 16443662547) (lf 16443662547)) (node (lf 3539291) (lf 990899677409542212) (lf 3539291) (lf 3539291)))))))
set_option maxRecDepth 524288 in
private def p31169 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x90a8c4c1470755461e311836f0f6a20e28c2c0fb15a1460e1108091040d46068888838a2ff06e40a943a780b6019c1d3517d80ce15d41cb517b81a20334017436f86ae0dba8bcc53500463f827abc3470c9e04bc15c4e89a2ce17c272fce5f08ce120423e8e7c9cbf397c23a84711cfd397e74484891fe111761b2845c9cbb39747ab84891cbd3976240847d1cb945de0989158a2eb06cc185917382b205da3adc7ab0eb545c60ae8693088612e28b7c07f22db06dc0a5516b8d360bf28b4c4a71539459e2e885cf0a8545961a3812f056920fe420883ea2c715ac2cb51618a86165c05d90c0a2bf089c2f68232a2bb1e043d6515b9d063ff42348ff6a2171b9437686c695a30d5c01e811d22160dba22ec60b08b928465688a1d14220c244fb51598a1219541c784a2a2af142453b91410caa128a8aac1b9029d1176088845ca2a7136c61a51518e26430489e854296ef0d8c2d4854295a32ddc56d830b15a1453e022908a8a2714140dc87150a254256023909485ff0d1417f514d8322066c0a5476f8f3a1dba1bcc40106f1452e083845ea29311a4675514799e233942318ceaa28b098401781fb02c60c028a1c6e70d95450602d81dea27f141c2848458a27b15cc2b78700848707041214b77862a0c845bb4afb95f6110c57f513986ca041c22e5137a26e44e289dc69b05fd44e67e484691f9d44de23d846f02e23f1a860c713218144d61b2845ca267206439cc8030e7144c60db8152a25f04bc15d512d838615ac0ed4301868a0c02895c5a901320822894c5dd0bb2150a893c48d09590dae1ab836a8a2f1c6c28b512593b6027c52751238ed21cf2890c6ed0dc61a1a88fc7070d69447609884a0a23700ec88a51198322066c0a65117837e021c0fb51158a9e0dc23dac8030f69444e0c8819b02a544464018750a21f17bc2f68700a21b1b1431c510b8f6e1d4e3ce875294ef15d453b5109822e05da215c505019610aa883c5c7068602fc10d51058e120d3a881c35707da153c1b651018106208287fc54d0d5e16fa87ec5f7090203ec08e824321f71e043a650f981761c4438050f786c2142c2848396a1eb19d433e8700a1e7120408e50f1810e07d23c0c8450f0143be87785b10b662f6a877cae10b5e2c12876c1b721d7032c07a50e99dba078c74d50e79e2215347894fed9d4a078c772415582aa3fb42a8902e82ab15342a78fee82a305440c98154a1cb0444230429f86820a7a871c03706da438603790df8e661eba86ec03706d9436e1b0806101aa0e5a0eec1c300ce089c0ee50d9854629da80ecfe907ee407286bcfe907f638ba86ac08f079d1de642b8778a1a7065c0d480f48eab21343aa50138262054a0c5c645031502ee34b86950a8502de05b801501753f860e181dc9c67023c1e84a77838629da712ce251fda38547f04e259c4a0f8c1f08e329c4b404c1fd8e24a1a3154c33d8596a19f061c07350cd82b612ea70ac3e907c23852834c50b01aa41a2865c08f07a543268648fed07f238ca864c3f707fa38527f5ce31204e0fec7f5418b8682072c2e3821d03160a82863c1b701ea053404790c5808a040401750c3868a1a8c860c5cf0e0142fe28383450d4a1c0285ec60b0222097285dc5fb0a86192c31d50b984de122407d811ea16f158c02a8386a16b06dc07a4733908e1cca859c05300e542c610c80d904691a2634d87008d0b1a243728684a15f1c4c363482180660fd407080a88e4f1ec42f28727104216ea856c7210f5942ae2cd85baa15300fc07880b4a14f167410885baa14b0bbc0d650a386da16fc850c7b1213f20ec410509d8d5e1892394c729106e189284dc65902760ae23e2c7c5108a1eb284cc143027a06b284bc551007a12241b85095880e0de2849c659027612823a7c8270e9d42463e288450e79423e33886770e01423634c84cea11702340585089838a366a843c5050a2d42061ee80028b830d8c84045bd8ad60aa403181de8a37170428d85bca10b0514841c13f035942062d4809907a141ee35182fc800f001c002907aa0ff023410f82068203040c08081aca0fb1e044228830a0d3177c2155055841e3afa367ceb7041e3bca366c6cd0dc61b3a004c1c7050a4152001c009000641a283dc5f7048541e6285842aa0df083c83747c190061f0283bc8450f891ee61af83788e431c843dc50759e6e41961af9064a0e716742cd8eb68ed321143b450718f761f1a837c007000616740fa506d826206b23f4c7290fd141ae0048001102b157c1c247258e4a20523c2c7290f091eee39287baa0d3166c1da50678e5a1db2832c55706f11f2e0198de28f070414092472d8e5a1f2a3b1c8450ec51dae3c1883b0ed5418e2b08582a0c3041c0924747905a1d1a82fc135027200ba82ec137026600ba540c12d025600ba53bc06703bd29c628383b908550d4619e83508c7f09f4082825c81c7027c07146398c7e14ac31c42c5858a0b3c16082cd14ed0b161628b5d05862a02162c2c505a229c282bc30f16e54156082860104b9414e829905720a9416e7718ef504ca3b4282bd0571e01414e829827304ca3b6282cc935088624ca82bc2691d91415676d90539dda09b476350518dd61ba402f80630359412e023904aa09f01140924e8b88ca11dc745504da09a413c0198dc8a09f3654826c03500723642825c40306f1) (ReplayFast.packedGroup 6 0x1d2419291f301ce433c58480c109d2138459b8b3123662d02903d18d1f7d47be0ac831923dd47960ab815b23c948162ff9138a407155c31d520186f6106a8ffc6e50dda1b2a412c743104947f63288700a3f71a7c17f86058c0a1c028fcc5cd043547de3518300a3eb05641858178a37f0c948df51f3817e039a8f8c15923df1a3c173506d8a1241b28f6c70923d70d448f4c6b723cf20dc3d051e589a22d028f1c725103d478638a84f32331477e34983af0975477682e82baa3b71a9426951d9825e0ae28ebc045016547561a891a301cd095e34f815f04ae0c0a8e9c82f0bd146de2d7870709d2056c34683af0d6e46dc25d51d18eb6214a8e7c15d0d260b9a3abc1790eae039a8e6c15d097520161d683b9100a2d028e5c195034605328e4c56b2389471e1c58542a38b016c7f050cfa19e05e28e1c5d50be147062b58fe0a37f1c241a84b3b89aa13b45a08b3b02b61a3425c817708ea1ad28dec71b22a146868d08b428833171420c51bb833a03d28d0d1a10e2a0cea8dcc15b09c21a3425d51b78f3a21428dac07f21d946ce1dc9068a3630ee48d7c1670d4a13428d6c6f5094546ae0d991a98e1e0d428d3c5fb0c75469603f80f4a3471d243d351a1a2a22d0a8cfc115029946760659190a337023c05c482f8f5220ba8ccc1bb0a29465e0ad868d088612e22f5c5c50bd546362738b3aa30f173410e51718ad645023abc7470ead456e34684b8a2af068c0a951518372421a8a2c7b50ebd44be3b78760a237104420683b909ed016602b805903594456395875e831f063c4074fed9fda36b23a5c0e70bd21d2c41751058ba610b2880c551230d43f64138524a1e7174c2f850f18712128a402c68d1009438e06080e8a1bb0444305825ea19b004c00f8124a1931ad42a686b6a18f0d8c86350c18692463285cc1c322a1428e0e39144a0ff01140584feb86ae428a70ac347225d217e0e090fc90bb0d5c871418b8596062a42dc1c322ad216672f915a90af00d4879484da1923faa071c1b101c5212e27f9170908f0fec88d46978d2e43021bcc36306f1211619e910490830d5c88a483b86ae4372416c59f21e120561089100900b13fc866480386b220523fec3dd1c291eae01e90b8870f071483f4353867a0d4a10dc343043507ce0df81f283ef06fc0fb41f9837e07e20fac1bf03e90e061ac838086830d641c342a186820a820e9c1bd03a507460de81d0843b0d0c10e43b586b60ed2123c1c1048d09160e0824484830704120434f867a0d3a1a6c33d06990d2e19e834a86db0d5c1b6436986ae0da21b8c35706e111361ae844c87070d641c1438586b20e12225c35d089512ee27f84ba8833140c20c475d8f561d723d4c7ab0f511e6e3d5879a8eff1eac3bf474b8f561d2a0c7c805031d1d6640287588f9f20143e747d5900a1f523cec8050ff91d26402874880231e7400847438f3a1d0a39dc79d0e751e263ce87888e57200c39547e190061f823a0c8030e811fae40187ea905720b441547d3905a1f4a3bec82d0ef91dd641687748f1721043c547ef90821fba41bc84d10951fee42687fa8f2b21343ca4771909a1dc2406c85710191f4642b87d08f27215c3c94827904e20da400c82710011fde41387f68fbb20ec3ee47c990761f223fac8470fe91f6e42387da900f2114403471f908a1c7a3f2c8450fc91b8642d86e090ab217c370481190b21b82407c85d0dc1203642a86e08a4b2034292480b90161492404c8090a49201e40385248ec32044292475f901e14920c7c75f031d1d763b0818e8e5f1d740c740118e5e0042395c72b00211c8e39180108e3f1c7c008519588220f4a8c9c0490f710b9619f82e485cf0cfc17344b989fe12e2248c5010921124e2808492883b140c20e441b8a06106a1d9c35b07650ede1ad83b687630d6c1d8444f86ba113a745c47f1d15460e0e29182a2d70d148b5508d8a0e423228bc5050a2d450e3779142a283070c8a0509586be425288ec50922392dde0e28b76a2770d1489d514b86ca452a86cc57521b1445e2cf9116a1ab0d8c86a50e58c164392865c3632195425e1ab90969c670d8c71950b786b242da83dc34520f508b61a4822c885f142c2174203838a080a103c1c5040d08160e28204a0970d8c82544cb8a0e132a1eac36307a90f3e1b183ce879b0d8c1e6463f838e18fa214c50b0851109e2858426885b142c21642b7868e0ada15dc34705750af61a382bc88b30d9422c4303868a0c0a17ec34505f90bee1a282fa83bf070c0ef41db8386076a0f0c1c303c108260e2820884b3071c12c425d838e0972230c36508c1116e1b2845a83b3070c0ec44a58a121292251c5090945128628484a0856b0d1c15a42b9868e0ae2130c1c704c1096e0e3825a84bf071c12f420b838a082a1cbc361072d0f461b183d087a70d8c1e9445f86ca117a24ec5090939127e284849ea323174c53844d38a0e134a267c507099d133628384cc89a3141c26845118a0a1442287c5050a1d14562828514a2fb0d848be4f5785b63d5a89fc365227d44ae0e2912aa127142484950bd838e42f284dc347213516f60e185bca31f01248324f6188ce36aa7acc5e51dc507762ba81dc9cc339747308f6108fe3d628c6c1070202447486d475190061d4408e476790821d9a3f8c8050fe11e36420878ca3171a945a0507da0fa)) (q (ReplayFast.packedGroup 6 0x98c41a8cff050a0a0c6418d7708e6320c661926f196633e42ce820f258600f41a283710f6e1ec43a9909f023e16fc192831916e5432e3db8753023920d667c927719c217d49608c5f1642098c6658471106a4a8c6418345068e098400b802521961894353909d2431432e41c87b5212e0f5c05c483599f214e41058cb324ee3384238859d106a00149548c830502330c357820f258a1ed49618370906b14e41058cb30b3a49dc67084710bea098c94c8c830502330c357820f0c4a4b1441a87eb213e113c87f84b307ae432a94cc53924ee338423885f504c64a6441c86250d4e4b2294cc5f525314b261a286af24330cdc6614b21a4ee0d141a382592432096c07b860116424b1e1a28330a5331ed494c83d7212d4b1641185bf25870fb466d529988e61fac3da844f212e12cc865c3e12196334a590ccff19c2332c6418cc325322c8467c52998de61bac3644b21891200f41a282770d5e42745908b2b10720c2c94c52c199964afe2a78cf8a57b16742dd52bb802e00940594d7781ee35da84ec4750bea4272105c3450692082a3a5c5af0e95495e25a83b6995f1bf43758caf24ad4ae62af92b78bca160295ac071210344cc2c0506b882a4204838906aa567157c2c052b1a0e20ed2957c5ff22694ab607e811ca55717fc2a14d7781fa0d141a3927704c218046bb52a981f603f465c927719c14a9e3e0875ea51708149458202a54b03fc38f52a3868a0d1c950c10504c14a7e1638b68a30b12248c2529d8a7218da105c08d04154a6e1a283490b5202641054b3b9676160a947c59d100d32be9478caea533444408f52978b3e0ed294ac0130f7146068c08856a52315241379290a52711343f4c7e90f7d4a462fb927ea51f0d1c1a4912ca51b165433f528b8a6200740f05289803a02ca943c55523254a1625e90caa507021c2cf83b6a5030214055527f8cbe1204311527d8aae425293dc3191595495e1a49256a4f317fc31a5277868a0d1c93ac1110c160982939c55524e3011c3dc526f868a0d2492e47878bee03ec3c382c924d549b62fb80fb0f0e0b2c935c11d2302188a934c60104b5499e1858b20a4cb20940555263810602aa930c9fd13f60c34502525f8cbe144a92ec08d0405496e2af8053068149662fc80ff08991e1e12187510f0d495e2f88232a4ab17fc8a5525380b607622f4c5c70bd1494619f868f1019493e22a84a48c0b1824302524d8d1e1ada925c71b233149260dd8516a48f1d3408e52458336134a8e3d079085a0f148e3524382620532920c0930112103286fc051006e01cc86f836aa47f059c35284cea47b0314063802ea41706e438a920aa477038c8d1d1a306a50b960ac868f05c947c632b82bc8c8f06ec84342a18c8e04a415050ef865a07bc8f850c5811a07148624c39987243bc580523989c2136c60d4c39a1de30e42da8bd69b9f05c40b98dcea46f092c8ec45eb8afa17aa91ac13b094948ce32186688217043c08581aca46347640978281029d48be4ed843317fd269e10385d7134d48b62ef80d508590a7e094829ea4570c240f791cea4530b9c1a892278f2a1e82912c6010c7544260ad84db2211433e0d887490eb2433a911c03f0161486e90d816104b1488602881d2a43742f490d825aa43f169c104521d8d1a1ada7d5cfab02ed486e30484cea433041412c52178276128a907c1310945481e1b2836309990a7e323829ea3f70f040b284d0a3cb0ee48f251f58252191c0c751e58dc61b9c26891a1833a41e28c6d1d102f13eae3ac8798969304c48784b478f3a1e625a1c15b09712d060ce84d096771c944044b378e561db2598c7250f5d2ca61c4842c963f0d148fd4059808201640174abd8712109a501c39d02991a567e98e7709123eaa289c5130d2a2d0c402c1bb0a211a569038695100a2d1a4d3c5a920f120168de8b428d2b20145988a03165206cc5a491bf0f421dc4384832509aa144c34a91a1086216bc5a18b3723d606ec345868f0d1a2c7c5a08167060207b403f90eb013a085c55e480594062ca40d98b49064a483c5a14513900a269c2898b42934f201434a89a716762cc490b8b42967713cc5a14805934e2ca450191a116920c9459d88051662028427480b71c1920164d38b3b168620145a3918b8e36143a402cb3b14062ca40d991bf0f4e1d643ce8695086a2cdc90c809d231a0c940d9880502f247d40ad91e523162c7a90cca03231a1a5421a8b371676280c59481b3237e1e9c3ce8805081d2cee5a18a03165206cc8df87a1106e1e9c3ac879d0e120c9434a8b3b1662485e21b91bd168d484e53b83a8a40f48545a146959686481c38a8695242603cc8435213957a484c5988a03014a468470483211651485638a9150a427481c34a91e11685484629485390c75481e5018b49240e2cc45a491a1157a0cb42da8fc2a40f484450191a1157a0cb49035211940648440d98b28a423280c5a18abd065a2ca4907d1bf0e121e9c3d0879d0eb220dc59d51d58e261b2a584c38907411a5655e89a72342280c04f8b09169247545a3871316520c8470480b7168613cc36586cd0dde1a542f8920d8aa618ea8eacb0916922af44d38a03013e06c459483210e1e47540c3920916861354289520b89e61452584cabd134e280c04f8b09165148261a8817923e71d643d34b09934e06c48df87a70eb2) (ReplayFast.packedGroup 6 0x27467b86fb0dd214142f285f1088e25242068bd6929333dc2f285470a0a1424283850b19a245f41cd84f719623134353856103ce16dc8f18580888f17942cd835b0a8e1424283850b0abe10546258bef12922fdc396875f088e339260ac14719812f06143833a93ab15842af8613996245f4668444999ee325c2248613191e152c01d83e306da1eb483b8c99082a312c655461386b633dc97f86fb0dd21424283850b19320f7c20a89d5195617c42a3859b0bca312c4a48bf717de1f1c83b872d06e61c9440e875f17ce15fc2db85f3088e184c32e86a7227e18d474649d58a0a142c5dc4449992e33dc64989d51782323c655850b0a1245f4644839b189201440f3803321ee32740de808506b64bfc2a3859b0892204c95b8c9888931c7c2248806978332ac64b8cf707c60d9c04e86fb0dd214142f88c99081a17945eb49d599262f04647839b1892027467b86fb03561ba40cc8507193203d465585f101c217944ea4bc199ee02142a5803b07c60db43d69077182a0eda1f3c3e71782489465252ff8a12142c2b0855f191245f464952f78cfe197c60c5225995a33dc37485050dee328433f865f260130562cd8caa97830f9c5e092ff25ee30524ddc41501c226ea60ad2a90dd21bdc283867f244a4c0c25a846318294c0e2828d79260311e460c4c5398a60e6c69f52258a0e36146b5846d24494bde5e083e725fe4aa4282850725ee36146bc92f388c64bca97bccf70cbe35ac23692f6a5ff33dc6ae930125fe197c6a853018dd21bdc33f52ff9aba4aa46a6846d25f7141460c52f9a55234b2979c4b51825489625a8c1497ab041412f4bc19aaa4be49548d6f19ee1bec37485090a0e362c1f48d630be217945ea8bcd08862f121f3ccf725e64bec6788cd725461bc41f392fd199e152c01d8bc106da1ec49128d74978311ac5e052fd813a102a912c7c924494bee8c792f9813a103a97bc4b525eb14142838c12a5e7325c65292a3193a027437892f3081e2f02979d2a3193a118c65052f1896a113a977c601020a0a1412f52258b36489467252ed8a0a141c27a52eb891a302a974c40521a94b9e02a8563070943de284850708b644fc00f853321ed26f63e48c4a93771424283850b1376110c4de472f8fde1cba02ec05d21ed4b962828507080e13d2394c7290f654b8e29c8460a5c3141460d52df8a0e142c96ec0990b520f5296dc60104bd4b6620092d0a5af1b1427b52d58d4e13da969c01d01614b46283850b079e0f3400a85290f714b3e413861ea59b0ba419952cb8a12141c87252c985d20cc2963c6cb05121b1a8fcc0c323f14b163fa87aea5871bec37485f0a34b06ac28285090332142c5f68c27086a46944e552c1a3ce1ad295fc827102d4aa6284850725354a8e2ff913ea537041c22d50e586ca439294cc07f04754a163528167060120e62a8883110721e043da800706dd47ae384868d23d544ee197913aa4ff1c5c34346898e261a2287dc0fb0bee09bc08e90fb04892cc659885808b0719940f28582a37706448dd52778a9249fa92bc2e1041148d602a81d0a44b02141f39256a43314e410449b9882a26e2904c2e9225535de38b867f19ff1bd42f84bc1888213545e04ced8d32132a5e0c4cb096a0f9c5e04ce7840e33862988fe099a716a41e94ccb843e3f8265cc08507d202a2625c0850b36312a659c55f00a60e12641c2a303bd317e2b0922098970fa41da4b73854609725b4c131093d2d7637686e516ab18cc3644b538cb248d25a8c39700ba0eaa5a7c28524492d3602281251697009405c4b21897a452a58ac2890c712b4e0d99208889f03fc2fc844e958303ec08c4a09801e091241ac7a91085082e105883518be282465c4aab880a4a123b0c2450f121d82504ca091985295e3d4835294171c341a94a09995e0d141a3834924de32cc1718a0915822aac0e58a569413083c67c4751864a2b4a105c8351996082c65f8cb9258e28241a282870512320c19b8cff0bee154401e80fb04c61a9c312c6250ea220e2504d2c7050e0a24641848919fd082e62f8a091416082c1a283369417082c65c8caf053a0d141a38cc324de32cc1718b4b16aa0c8c560420b841632e4657829d057e0d141a38b2119862c54148862f16a62d741858a0a962b0994657829d068a0d1c58a8b1706122aba590d2c704c62d34146862f1641281e0f18c4a841732e4657829d068a1974503826304ca09a41338cc319fe320c19a820b0d8a33842358cec940f19745908cb9195e0a745038b4d99fe11f46734a07841633842328ce68de714a429c86348417011467c86f30dd6067c08385ff08be082c67684d1253632cc50386cb051a4182503c345068e18e41468cc30d660b8c5aa420b8bfe041c22f804519f20d1437e86eb068e12f40928cd3051a0f846618a0709e2336c31a85290aa6082c67985f1196617941718b50940f0d141a38a0716ae0c2c5a64b21997232bc14e82bf068a0d1c6418473091212146708cff19da17fc59086c519860a3c58a863b05c614a41058cb296430afc1a28639066e0a3a504d2bf14112c6625a844e941332e45908a09068a098c1328331198528266418caf053a0afc37583470df2282467f868319ce198c5b44a09868a0d1c58c8b59169e0a34661830b14112c8665c80fb04ce2b4241ad2772582332c62f8ce11642))) (q (q (ReplayFast.packedGroup 6 0xba9ecc25706614f5e009801d01714f5609d93b105794f4e3309040a7a3168c1025109863a44229e7cb5107414f363ea87a6a79706cc18e834e829704840a5424d85ae0932422c1b3064a211441a93bc9563140c8ef86930ff527b60c984a0856f0adc4f5830b15610ade18e830713d904de15c82b7026e3f829e3c6ef0dea09549e382bca73b139c9ce53c9a63e10322dfc1c10b7d4f1e0cd8302a78b070c0e382b6a787168c95b5251a4a21a3c18c88490d694f0628091970d1a1fee3fd8810a77f15942cb4fab85ca0c640ac8faaa627176c98953bd8e0a185c33453bb803600a405c53b9865627ba9dbc167066d4ed614386c8a7670d941b0849ca763071c1b2860b0a85231646188c50a854ebe09782db2261093612691d885b31b9c37a862905b21a0a9d6c69302ba12e29d5d05f09454ea622884f48da308f4306466f8bfe18ea335c66f0da219aa9d3c30d0d1e4e9630b86b49533186c30c8a98a74702441034bdf97be186c59953a189a6066c252539f8d1a056c9cec6b523a347440bb539b8c3a144a586c32513e52c2e585843316194e66012801f01ad4e5e09d82bc892304a424853959e6e39441378ed0a44b014c92d922500e14e4e0cd82bc8e471ccc391539189a2132c0b09134a71f452c88e513380a644cc959538d852a093c19b538b85ea06b29c4c10d03594e1e0b3815f08bd48d62b19234a70b04349b3538383660c9442253818ff61e820bec15b231a48720bdc17b02fe05f25aac6ef0dce2d529bfc2e9066d4df603181dea6f7101c05c5379811602c29bbd0dd05794dd69a98f1107de37b29b9c4f10d8d4dc607d9114a6df059c181536d80ce3f829b5c34f26d320d4336536785d6097a969c01325a54d9679b82691da11f063b287c1216d4d8e04580b8a6c30bbc104535f820a0972899d13300e14d7655b8af50c322bca9adc02501614d660858460a28b451484b5357880a38ca9aac7b5266d4d4e1f683f51bb94d4678383fb1bc52c1e30e861b160d4d3e084825ca69b00dc02881d125aa01c29a5c03f01694d262fb910096632cc41b649e395060cb44f1411f823e003c055534781f6358a9a2ca6313c20c9452c5343803a081a2dfc35d0b7d48ee0da923aa4db09d4936478784ea1e1a7f5c54f1fd54cae328932a99131534644509d84ee4272918c2d72461217e137885ea68311f4997533f81e2488a58cc46f163141f6137907c8d130d1434452b98a8e4ae28efc15d23bd465e26d919683eb08440fa51ab864246aa62fc1e718bd493e328924e85cb0c6417251bf836646fa99ec1b92025211e1ab8846905b06fc416533b8196441299cd339267624341858896a6770c34192887ca67323ec495831910fd39860e18e60a66f152c41d5335808e4cce201919a83eb020c2ce81f4a66311fc1b7532f8aa20dba996c4bd07a54cae2a0853f20be00bc1c884a2a65304040925327877a033c21452178cb2485a992c5650ace1c02991c60104fe18ea665c56b19954c8637a86ef0c1a459a98fc5a107a9018603081aca63b030c2e6841c9da739541358ed2a637181412f53178a16032c0d64c298a0230a2989c5d70a854c4627683b923ca14540c8819509a21bbc83c441b818210d42e2841aa34b180431a50f7811a08226c5c7110cfd35f634d8249065e0bfc0cd82b49adf11a4240847f262634ea687cd5d25be343a6b1c5f70485325e1378cbc97ef184c2bc931117ee325c63b83e72292358c2bc83e71afa05bc2828a3e9ac71bec374850b0af24b646a88d830be2362c6b04c9797ee4c4495186130df61ba42858579192e358c6398d6f07ce4b648a48d4d1aea17c46af8d8b882a17945f34d638c262fdc2bc848d1ac604541f392c3234a31ba6b1c613091a14142848c872292302a64bc613192e118c2468d558a0a14246054c9797ee4a8c282857918e60f9c0b79149147d2fde98892a317ee184c93e90f70df61ba4284850b0af217c464b8d631ade35546c593078bca10542468bee992f1bec37485790be214142859317192e4c6c6a693071abd4c6e284848d08c612d460685e51a954c5e98b86fb0dd215e42f885050a0e35d46af93198bca30ca98bc5090a0e12342318c0897ef4c4493e90f72546184c283850b0af235446be8d6b096a4b0c6c18d610bca10545fb4b1981fa2c6298ac48d24b14c4e9518d2ca623184c1bd857907414c3e3008636a61b321c9548ce4a61732f41358cc6a613178411d53078bca10545fe507d81f617dc83e9290a60b4a8c6725149a29233ac67284812546340a981c6c909ed26ee07a89ba8c2714242858612a6030a8c16f52ff822a06640d3814ca5cf03f4234811ca4af1e040e08807048a166492b52d58ec61cc24eac5090a16275295bc08d040d4a3e0a38c4ca44b1cec3e151e38546096a8a3c5070a16023c1ea50f78a0e142c20190d48e4f1c9c1b64cab88ce303a652c721216d32760df8547251d325e6ad84b51ae916fe07f85f90ec10f9e6438cfd07ce33dc37d86e90a0a16fc95491470be2337c2f28c169927138460945bfa5be32dc96c8ccf07f600ec2a3836d0b3a08441fd85be99131ab430f4c49882a4b9a2dfc5050a0e16fa4a4c39b19a116fe3d8909f25aa16fa0e8c56100a2079c0e844498a960db21f3c3e719f9111e282850725ad0f9e66b8cdf07d2166c1f384492552) (ReplayFast.packedGroup 6 0x2b5c82b8b24a6d3083c77e5229a6d20d4a8e9c6ef0dc617c28d4c58b0b2202ea3bdc13b242e424c92793768437163c2c480ba82ff0c240f7870f0b8e05fc10d8181030e48a20bfc77b0ef21e543cf82e702fe46a25fbcbf719ed1d7e0dc872d8e32421a222c70f23a60d32008c35d076a1f343968011088a1d7a9fac0fd01f63dba5c2cb8527e950665508aa709c2279a998c035266142762a6909ca6db1a6ca0c5341806e4d02126c6530499493e2ba936c96c304d4927476183821d825abc5df0ba608ca539ca7316c22d5c5c74b61858e0b4c5b04b5785962d5a715cf4303ca3a926fbc3f507ba37da712ce251c27384c71554798b6e42841b454778b6e1f6c40f5475a7aa3bfaa39c03f28e1517ea2f8f34a8e310148cd546f88622512a36cddd04223acaa35c7670f454f56a3593d49fcf16841e64e2b9c560f7c1f78fe69c5738741ec8e2aa8d7084c1078dd4a7ab51846ed4e8da7aa424a72fc141035900ae03f802a90b3216472f847f08ca3a32a33c05b2889329626f8c1296e332943d6402b805650245b89130a8bb51747a253b5a8ce3baa5b8c02b28122dc40db814c96e31bbc373828b27692d6e5ad82c705a62dc29bdd37b1b5d15be2b781da8bcf179ca07512f8b3e44bc4165469849245aaa33ceaf04223762a2fcde304223ae256ad45b28be509a562cad5058e2b12a32ca5914c20b2452a4a73951629f41648a72a8c73bac6d981e31d55518610882131d61517e108943ea8b7516c6c8545d9d7a08446f3545b8422366a709c7fd07ea0fb4709545987ea0f747145123902a448c0fa544ba89636caa0ed4092261283e507941c905f09fc14591192275179e41785e696b72ec41658b5aa8af29fc53a82c915495156a058a34a52f021c94b545388d211ec81c545183c63ab288ac055222950fe6f581e71ba54dee7a481e71d4d3cee79d8e5708ea3d32963ca8122d900ae01586fd0dde1bec37a80ed01e6443ca1f835f26f6514493e943324964b1c75488a2a8a3011c37e86ef0df61b9c363840726c606b437386ef0d8e101c9eb85d302624fcc1d4544d9e4e079c74f544b9d56079c7a7544780a2014c74e537b808e0d7c2ea86ef0dce070ca229433003a4dec363543f8dde1bd437e86fb221e0eaa735ce691cde11c4735541185a60b2c56153a981fa11cc5684565806e4d22015c6ef0dce00ac2b286338d9249f4365456580560d7c37386470c661594315862f05060a249df94468acb00ac31986ef0dce4254363402b8dce18cc377944d0c66512c19786330dce191c37786f50d8e0eac2b285970d0609ec143940707464ea405680af09e208cc37386ef0d8e0324079943f282200ac2a0845f12ae513e42c8e5f1e7e11947a354118dfa1bbc37d86f5005e504489453a9a8264f5c9dd83a304661bbc37a85df22524fcc9d4860ca89b1b24a25c62f277e0eaaa23d44d1d52228ca234ea99d5236c46cc81e51b3d3aa6a2581e903c63aa2a26c6f5038615bc894813703b5512e74b81e71dd151262a7854b1e9d511e8948232a88b15bc7f054439e6a0f8479051018ade089c7f04b55806e4402319c6330a521bf437786fb0dce1b1c07680f30466177c9ab8b5506e6155402393d726c606b432383a909ea4fcc24b84d2a69b079c9a65441a88212242398f98a8833e1423a8f7e96ab1b9c37786330d8e08cc2ef80f301da2d5419783a3287e4fcc9218287202550fe37e86fb003a007c03293d7035a50f627881689b6f17d42fb8db69697005c5a5543b9e1e3a6c0f38da2a873368477e81e71d3150de145814ca86718cca1950b98dfa1bbc37d86f522f242e2a1ac6ef0dce1b245aa94338c56459aa0dc30b283550c6169866aa85f0b74341542d9dc636a40f18ea0a857410c6d45429850e0532a13cec103ce3a4a821cf3303ce3a8281dca8102a540ce232847d1b8d400e8198ffb2006119c7fa5033a066119423e903aa067410c2389032a7ff182c9ff5425851e1b1414a54238a9e439aa0ed41d1435508618589088ab318cc2ac541f8dde1b9c3648b55283d4b1e37786e7258d507e3159312a83b2dd418a8ad8a3e705dc8f991a8a83705645694f8d9bfe0f7c7c65419865e0c02a0bc7970efa47e2335c70d0cd60d4aa0ac10b08b5504e00c802701715046085860ca81f1c3c1a94a0fa816283c18489f28bcf1c3c2f3540d8e1e179c41791a8a8170c841858acea813064c0d180f4a80f0d841af83a2970b2e141868325141d2e165c2830b14a147468e886b6a80b066c0d1809b150119ae41a866a83a701540e95159a2b2150a189c3110626287a9fcc70d27f1500e26b8ab0a80310cc5fe5233906a48ca7c9cf930cbe3e5280fcf912046198480f53ff8222117a9fec38d00d14a260099288a7431bbc37a93a0a7f706cc9b553f98e0a2eca9b3c6fd0df61bd415e81ad26ce4e2637e86fb02124e229fbc70d069d4fd650d8b7506322eca9f9c56d072d4fc6300825ca7df032c214536b8e1a4daa9f6c0c700d14fae03181e09eb7014c0288f5aa7574ecc9d553e9860e0c7418f8a12a7cf13a42708bd2a79706cc18e93cb02eb47cc0ba41e18dfa1bbc37d86e703c14f962d083d0a7c7022c04481aca7a3011c05850a58dfa1bec9e893a321494f86009801501ad4f7e08682eb04b14f762d18206a7b702540d641e1a27a07820a5ca810296)) (q (ReplayFast.packedGroup 6 0x47a424f849d29ae066c0c981a5026a33a426983cb00b12dbe5b78d7ea3d301f42818be50a022fb409891e898f3140c4a389450d321a74600858d18f147a6680811f0876254464283a10a02140c5f68947128a128ca4386e50dda1bd46748bff0c2e30046838bb923d212f403f8e13211616aa8f4c5031a022ffc30b86c71801341e1df94da990b140c2808bed07360e7c0218d7f17ca1ee423c8d8709e23004098948718f3185c5ff4c33a626109c21683c50346487c2a14c09a48a1282589c19d0842134a4a8c50309fe14045898951183e2fd464289ed893e12740d186f50859254627f850112a2530c28084ff242a25446128c091a01254690a8b131a02254468389ed071231e24f6c72d0c9a27b24a8d215162634044a884a1093a064c3968c32869f47a41a74c33871230ca4a8c50309fe1b9437a9087032a254483c8be292a32c4c37290870326127c1b0850f0caa19343289215023e340427f8c3309f22544a734b1389fe1404589932727d6485461253eb9626140427f93271a02454438c8c231813185c6045327962634046838389264e1d7c6195327a42a2c4a683c1b90e5a421c37286e70e2a128ca478c329a0b0c940508ad29867140c27f8c7917c52dbe23e8d34962713fc60984ff0a062fd4642922d1626140460f921716de047c680932717a6524c619843713a64fbc065842d0dea168425183d327d600543dc8aa10396341c23e8d04a927321428184ff17ea140460f85d3220a524c0d18c3521e2185c61b84f522154c9e27f850317ea32149168b130a02307c90b8b6f12de0d9499394e90346417c09c842d06ea07841d18041154239760e58e5ca9d3487c87886f50ca2109ca73c3bb0a85535ea6b8d2b0912326aa6bc47129ad539621384290dea538e0d184a4a9c3109c21486ef033a134aa6fc501184e14049f78b4129bb272c27884371795536e2788408a9b31a6426954d788ea32325a0c42708521bbc5a051a18996133437791a0a3b7059c8ed54d589fe304aa69c501181553062818501298153464e184371819533e5e78bd10c2e2efa63cc50309fe31e29d0d3a1084d1a7634e86a10a8553362e99078a99716bc6c454c98952531e69983ed1b1112a61f584a8a98b032c21654c38ebe308aa60cbe117e2185c5f954b993a2185c4e7441f8dea107c2524cfb8f5a1f94244844b1ae531f61f78c7c99d3159c3288542999b2ef430b8bba98f32fe430b8bfa8fbf087c92744af87ae0fc41fa87b9008e31e221dcd0119f617946748503087610e43ef87f7095d10ee67d8d010876333467d83f518c20f5c08f9270887715241f6843b19d14b1602187b8a41346d44e54feb98aa12046234cf5994612046bd4cef88f2121c64f4ce38fba1ef266ac3f318f9321628184ff0a02307c1c48bf48f571c5432344eb8502049208fc11f1a021eac2758cfb0bca3214662c50307ba52e465dc439196b1f6c3e34c85a66a3352590c7170be12bde38b864d0cfd12be32f8501095d200639c807689d7140c67d8c610bca0fd421c87df0fee14042758ce88f57047c2aa8cf489d7197c257411f823e3332254c3f11a6d10ee280847d0cbe0da496284a88767140c27f83b2823f340467d83ed0a8a047c3d694c306d1047e3f2811f08e2112a08fccfb07da41dca5c852b0a8a047c21d836909d61eca21dc47d090610ea275c8010fee140425584eb087735ec6b48b211a9d047e67d83ed20ee52e4a6085290a8a140c66a8ce3190a122484b803d08761edc3d987af0ea61d0c40087db087213ac67784bd15563184a6287ab198a05b41098277023d1eae84b87b70ea600f457b809f04221eac65a920919752bde7f58af70b3a32d2a62c5e10ed214a42d88af7196a07d410c823495ef13fc2808099040e0f54a458af689d713fc27554c1a982530e23e8ce8a98303642a2843b07da33ea225c4ff0a0217d4225443b8a0610eca4e8368a97f023c01744eb8d5a13aaa5ec7e50fe552ee3fb87be950f02240479078950b140c2808a8507122a1aa5cc50309fe166c1d854b780e21cec3f143b3810a0ecaa5ac107005d45661af837322b152ce3328586a963130422f845b295f1944907407980f244c21dbc59b076d52b60198070a9570e6420093ee8b731abc2a685b8a25f06fc89754a98c4e18b498954a7868e193c3804cd38132334a2c7c1b90a2116262c785890a85529600c80270169487e32a84a285e30bc490f54a38c0a096a470d4a312c2261c30d88e0a9474e6c4af861911b94e6e30b939aa943181c3018700978f1944380860709492cb65e48b2d0c322f1aa4fc56b03bd52763ee87b0a93717f42fd8700a46706d4386923306a552660d8832d013e05e2a4bc69b0605461e2ca85f09f3f06d418483508187030c8c347558eaa1e841a54f978c9619242a140e9836a03a27c0cf971f3e11c47c0549585b63852a49c64d29230e24878948f834610b28d1c59524fd424665c9091189503a68d180e8a91b16342c980baa9170e2491654898c4e362aa43c64d094552161928ad280ef01dc0008074a9071c642874a998ae21c0254bca99152d520638c8514952f144c54b861d155151fe0e1822ca8fb06d41a8547ba5820d429e6d3cd06a14dde8d180e6a0af06d43354b2586c60d7c2044b1d8bfe1162566cb25163a2adc1838acc963b0c6c1848b1c964b) (ReplayFast.packedGroup 6 0x34042818ccd08960ec42d785b315d50ec62818d0100b21c6438a811f0e36112c21d83b1173a301c54886df030a0b4c2f343b18a06340402c87190e2a047c4a884ed199a1c6c225843b0761112e602861718050ece1ee83ed1a490ec636f8503030a185c2d78b9b14720e56192940c823f047c1c1c6e70dca524216cc5330a6e0e54619411f80b2254468085030a02047c16c86e70e321c6c38a8bf1186230b49888bcf086e16bc4e781bb0856144425e8d731956360216cd15100b1047e02c8951023e3404281850107060ec430b82d90a1e421c277819517e60ecc83c42d99a020ec430b838300b2254408f85030a021c6c38a8bf326222f4416c842b0767176c64243b18a0614045f0895100b24c441c1843b1a021b6c0c481850daa14045cf8bbf22a21c6c38a8c0d182210dc2d789c3019606ec215842d0a2212f426a8d8d1b0228f41cc839d064a34dc62d91d119f64d021c1c65d00b2254468085010dce143c32384ed09de533ca6085d329a20b6632e8617297210dc617405992a234041c183b10766321402c8b5720f10166280838300b20e244b2838b08960d941d9811f1a0213f40d4842505b244e43018497167a186c30e8c2921f230aa24bc2d90706033c2808059071225942258365071a041c091802e85b3068c0ca83b300b2340421d83b114062dba02cc44b06ca0e0c680895107620ecc642906908762dbc08f84fd0a020e8c5a084270852130437a86fd0ba606540d180cf21e2537c4b28b1118564c4c30b861d08ae30a459e805905b22a748b88e5d16d9112e680895107620ecc642838329c234044a883b1076632141c191a109aa535c08a843b16de047c280836107120e341c5839d12ca1a7458984d320f205940b08a470ba600bc24b8c27008a30ac8dd94dc87670e0c280844b0765125e2808965030a476c83c8b810dea4c4c3688faa87670ecc1c185010f910ece1c18951023e14041b284970706140422543b18706254408f850107620ecc225835f0a02125e605845112ae30ca1d9c501070610ec1d88d010766125c1cc87c993da302a24bc5010752112e1c48c0a8767140c280839b073e48b46a38d7108961f9c3dd8381216e156c8e28d08876310ec68083b107660e7c9f543b19a02047c4a883830bb60ec41af843b0f9231541cc842727de10a437a84970346033c06990f10706174c1af8951023e14044b29313184e115c017843706ea2f2a62acd7f0902329a3e4c5db06be140402481070f721f245a08389071a2594017869d23f51f2608380490a0213c409287c9226a30ac301861718520b7434286830732314637384268f930e245a486f5084d125e280886d13960e242288c328767340408f89510706176c21d8501092e468484a9193076631542338d710f92314262ac383087614046bf8c550f930e64a5580e113da272a2edc3b90f7201246778cf5097a125e24b848108ea35a224bcc9f08ce326a1d9cc7108ce31d21d8c35f0706254408f85010a6614dc1c585db1866109c21683b901962f2c3dc89cb008610dc1d4858b184d0e0ea05849718b20e64281811f087625442808bed128a251c63c924517ca340427f869d291e11442a185990766350462a8d4f00a60e0c3de87c907620f746c043b38a06047c4a88d01092e31e45f28c5908f20ecc7f58c7b18ad0ece281811f087625442808bed128a251c24b924517ca340424084790d3a523c22885430b3231641cc84ff0766354c6a28cf500a60e0c02487bd0f721f241eb83b08767140c08f850112a2340424b924518b20e6484a8c7b18ba324464a83df0766014c838838298f7140c8c984f123e6300262cc503023e10ec4a88c79092e49145f28d011afe31646ab84790902361c6539095232631ec2788d8d01c200cc6008cc50b624242a47c4d30336127c1cc93eb9afe119c6b852458a0649145f2529582c200ba922c49718f2140c4a389450a022fb44a8843b023e340494a8d7f0752119c1c8838f248a35c294ac11f092e140c4a389450a022fb44a88d0127d61144a058543248a0efc94a540b8a02140c8bb8beca7d7125c1cc85030a022da45f6524588a6114425e8543079600bc0248cef19e9125e28189511a022f9424b8c85990a11f423c84671a6612f46954c859a5e11c42418d69097a35ea24bc5031a0231e45f28c85092e300430b861d17fe2cd48f4c2dd02a1125e6428503023e254463c83ab074615a42808bed128e25148f484510a86125424b84fd1a0e2ee40a68197036e4faa642c503128e31e41d183ab0ad2251408f850117da25448f484510a86125424b84531a021a7427e8c85002a059426891f31802341c51a812517722e64922942f05ae18fc14391612276502c61f542f8a0613f40a99131032e4fae4df8697086e2ff2922c711285d47ce26a81150a062f940c481850c2e2ffc2ca8bfd146a2e6419291f2990b140c4a38c79074625142808bed12a247a42298d0107222f940179245180218746425327865a2b9a922c5010a062fb44a891e908a625144a38c7907460e440178045075615a408f84510a86341c7128bb8a3d3140c680811f12a231e41d583a30ad214045f6839117ca25144a3869d29ae134c0cd816502c21284017864d17fe186c642c123166931e6680811f087625446428503128e25142808bed09fa2f945b7839d18f2)))) (q (q (q (ReplayFast.packedGroup 6 0x1804372860f0db613fc0c286d50a020b646128ba91846163c26a87e70a1a0afc16491d916d51f9e27f8501064a2912286c6b523ce4fda0d4c49709fe047c37286e700b217fc2808c1f071206a224bc0590bfe047c37386e30dca140425483b9092e133c0cd850d0fce128451c8c0b148e13946b6846908ca328c8c78d328fcf143408f86e30dce01642ff84a90772125c267819d085a14041c48bca8a1b047c37180590bfe125c26781910a21125e08f80590d7e1b8c37385ff09520ee424b84fa8953109c5899078892f0b6408f80590d7e13542ff86e703121b54280871b2622125c213842d019612a42868bad179a292468289cc8a1b016430786db030a1b5428084c7144a2e2c192835123ce447a263c0590a0210dc2d7841f138512a64e88c2f086e2f4224bd311023e016435f871b0e3218e428682d90bfe150429f85330dd61b9c37184fd0a022c4c83c84c5078e06b41268a81024601f40a8828921a24df41d584a90fce1794263849718211f9e280841f28962a4a263c0590a0217942d78497177d12a65d68a49185e2a7c1929438892f17fc8c78399194e35fc2348d70883f10ec6c08d73231e11a465442d9823e01642ff86e5223906a6a71842c823f0164254811f0bfe06a41c494e48353016408f85ff095206a4098841e835313f424b411f8952016408f85570aa62c2208fc4a90fce0b648a8811f09fa255c0d442d986ca0d8c1b093a083534c4c16c8c330d3a150c1e290790352131c38047e7a2a2047ca6a44a9a2a2047ca69444b97520b4c54d423f87ea0fbc69b418b8592211208fd151047e197408f80590a02112c0c58a470a0230ac27e84e7188625442808c2b09fe307c36d8189030a309c25494cb179512a6615860f077246c48d08b810bfe0c6431a84a90aae4bf20c5c11f0a02112c61584ff183e016430786db031206140c585570aa643cc61384fb09aa0ee42068a47013a12a41828319170217f60b391db08ba280a254d18d223d062e26a823f0cba01642258639023e140461584ff183e183c36d86350bfa17fc2548bcb077246cc26991db1622291c0ce8b8123220c64613911f109e2124126878d0ef22db40c58a9c8953112c1eb84fa889713fc280811f183e016427e86990fce27b42788bcb08960ec42549079084e06a40658b13293644d400b92bb0ab31ee471244a98a0213fc60f84f117960ec452380590fce1a644b289672626507c2ff8b3d09a6045c0b08abd209e463c712444b8a02047c27f8c1f00b21f9c4f684f11796291c25485570aa6156459e8117157a43cc6138b4d089512a627f8501023e307c02c823f0cba1f9c4f684c509e22f2c523869915d62af48c78b4f05fe2e042548b3d062234741f68d20895313fc2808c1f078a1a644b2896700b218aca0f84a90a852bae27f8501023e307c1e280590fce27b42788bcb148e1a644b28967022e2cf4315941f0a8612a4825844b184e162c2f844a989fe140460f84fd0da212a499285710be210b461380cb086e272a55ec05919520fd41f68c5d24fa32324f6c4ff0a02307c34c86ca8fcf13fc2808c1f0d32016436287e707722f2ca648557209612bc66a8d888fcf4e442ff91a0847f047c02c860f0db613fc27e8189030a1b542809151183e259c4b28c29148e1f9c59e8117047e0c149ce8c2b0d3252a4313862d0d8a2af49c89205078a30f44f64abd8d3252a4313862d0d8a42349c8819f078a27b685d87008847062436a82bf02924f2c0708c46847f4544280811f148e1f9c59e8117185213fc60f805909fa27b461f8c8b240a08fc7ab8423020a06dc0a1904f1396313c0708c64847f13fc2808c1f16da0024688823f17022a460b38a038d4a0bfa211c64f1eae04bc3008bd502ce476c85f8423035927b618e8baa8fcf4544280811f148e30a402c862f18561f9c1928baa8fcf047c8a88c290a02291c02c862f1856139c3f389670c522594318931309fe307c30786db0daa1ad468f885309f61ea41dc90790196272ca3e8baa8fcf140402c862f1856183c36d86d5060a1ad442987a9237e2eaa2edc7a906a1112e28084372411047e2ed81950346047c22590870fcd25462e9949b094a18d23f3c4ff186a1934878444b823e176c0d1819500b2183c36e84ff030a1b54225897112de0e2454894e913da1f9c92a8579029e0afc1a98bae8fcf0e8496283a8894b154c2f8444b8bb60654843411f8bb6065484385db023e25442528a03098e109c25e83c50caa193432c81a909fa0164a4d87e708962a462ab855307411f9e02c860f0dba061436a87e7003214bc4bd88f10f720e8448f857905920d4e1a98a3d906a199a3f3c36300b21f9c6194a3980b235ec1f583f31a5e31d42ab904a9407047c2ed84a513da131e3768495162512960d481a309fa1c041c484a5098e109a4a8c11f07722af23f3c55729911f2629785410c691b7e4ca8437154512a627e84a90da21c0426194c68da331041f68c448bcf17fc88e45db823e2ca224bd49b0bfe17ec0d284a088970d8c2ff84bd0a86143c49b443b9a6e360423284771ae612f46c443b387da179469a43b180b2155c1cac3b31ab20f6469b411f8dea2d2202cc05922a201642c7895100b2047c38a871b08761b7c281818509da0ec45c98be917ce28bc5da85af07290ec64a8805909da047c38a871b0e32) (ReplayFast.packedGroup 6 0x2eea1d8c529023e0ec49ab841e86a7125c0d48423023e140c51d84a90a22145c2768a37145e0d4c51044a9837206a224bc1a90846047c02c86db0a06061436a8501092e12a45ca8a31095f2fcc5f0860f09ce0c943af863917e2093428682c916c512a602c85fb0bcd125e0d48059087706e416c44238e2a13bc28743b3899e1b8c28742d9a10e144439686bf0c6906a608f80590a0613fc2808bf517da25144a3849707220b641ce8131076612842fd864d241a06a40b28123223106a6281811f00b206a42808bed092e0e3c16c8399146a04c41d984a10bf6193431a920d173225144a38ce917ca13fc5fa869d09a6133c5bb83bf08764db43628bb907da2dec1858d1c87671404281811f17da01640d48497071e0b641cc839d0262251c4a284ff17ea13f42ff84950a860ecc90686351a0e2ee4a17828b029a065c8b043b38a02140c08f8bed00b206a424b838f05b20e6451a839d026213fc5fa8947128a1a7427e81890daa165433d8bfd2262404c4df8b99032e10dc8478bb90b42341c204840d1802135404e948485b31404281811f17da0ecc32680590bce140c08f8be50a022fb41d9864d035213fc5fa8947128a125c1c7869d072228d402c860f0db606240c286d5223a114c211811509520eac02482d8895304545f28a35128e2514307804105b30594092862f050a0a3416c8c0088471404281811f17da13fc5fa83b30c9a44742298945092e0e3c0d489470a862f9434e8391146a016430786db0daa12a4211839b00fa00bc1e584d109aa12bc3178c01173246fc19292c0895f140c08f89450a022fb424b838f0352251c2a18be5146a13fc5fa8059166a18f408b8d07157a2ee2211c5010a06047c5f68131146a47a40a68151166a06dc08b8b99084626fa254c16500fa44621d9c4970a02140c08f8bed072206a44a3894509fe2fd402c83b30322066c0b284a90c7601f40919242895317fc2fd84a08767140c08f81a909fe2fd44a389450a022fb424b838f0d3a016425784cf076613c431a85fb22390ece0d4811f0a0613fc5fa8947128a14045f68497071e1a7425784d3099e1b4400a8be500b213ec1e886bf0a720ecc254863a895f1b44281811f17ca06a427f8bf5128e25142808bed092e0e3c34e8a3500b217fc2a186dd09a20efc5dc84e5299212bc6c446dd80b206a42ff863b0c6a140c08f84ff17ea12f42788bb909520eac01f8e128da3140c08f81a909fe2fd44a389450a022fb424b838f0d3a0e4402c86dd0da20eaa20fc41f18fa34da1d9c503023e2ee427f8bf527ca17c41d98bfc8dbb1ee436e84cf06f2134a36ec5ff08a618d401784f123f51b460d4811f0a0613fc5fa8947128a14045f68497071e1a741c8805909fa0e6c03f89bf0dba17fc22984950c6a18ec2a1802f1a0e0f2c5dc84d1086e1afc3628bfd0da250d438046dd80fe125c1cd85010a06047c5f68be5035213fc5fa8947128a0e3c34e8059099e134c88e85fb0c6a150c27883cb08762ee4059841e82cb059494a44c7807e52fa24bc11f0a0614045f68059092e17ec9074497823e140c0d48947128a14045f684ff17ea016424b8131241e127ca4386e50c6a18ec25491770dda114c3dc854309e20efc8fd840f0d9600bc1448079016112a6280850317da04c451a83750092010c0238bb9029a05440db8b99137e20bc14480a128aa319224bc11f0a0614045f680590c1e1b740c286d50742485c2bc8b650262521c5468bff0596199c4218a57173110ae326920e883f0fd41f68c66847f125c2f841a98352047c28184ff17ea01642ab823f29922ee41e085030aa6155c5dc8411267e0eaa11fc1a900b214a408f850309fe2fd430786db030a1b5426a935718c208fc5dc84f1146a30045cc832528f508fe02c8557047d06a602c8557023e140c27f8bf50c1e1b6c0c481850daa0ec45dc8409081a1354278809d146a3004993918d0d69047e08f838303510b669ce82ff170906a616c81a9023e1b9c37180590856107c8f283b90d7e41e42548635032a068c9028679029d107e2158501083e25944b382d90352047c37380591796125c61384371396032c8e344978e2e1c4c31a442b883e140408f80590aae1b540c482d9092e2f2ca6486bf18560ec4605842b0875125e8f283b909aa1afc2068a4718560274a428baa885716d457c441f85b24c4408f87150e3206a402c860f0db6061436a8501108a107c2158b8b17a2163c26a8635144a155c2a9844b864a14341d082d3150910ae42282d92622047c38a871b0e3206a402c85010c6a155c2a983b10856304461783b3876610ea215c059299212f430786db0312061436a8501085610ec2d783ed14922eb46958d2f064a11a49ce442ba99212f42808c0d075601fc263441f908a0b64988811f0e2a1c6c38c86e700b214046168c31179e10dc2d789cf037610ac28884bd083e303a1a9c5af08760ec216cc11f0fce0d4c16c81a909fe140422582bf092d25461698aa08fcf047c27f85010fcd0d4e08f84ff0a020d4c3f3c383183d0d4e16c8501023e1c6c27f884518422ea41a980590fce154c6c6857d153521161c1811e86a7016430786dd030a1b542f283528fcf047c38a82d90cba06a431a8058892f1b9409881b9271e053a16cc11f070613fc2808c1f0e32308a0d4c11f03521c5438c849700b2)) (q (ReplayFast.packedGroup 6 0x2312275c4eb06be0d8c38c892896d71c241a64859813e2b4a275c53f0a5a0d945b5846508fe13ac362863d051a0a0c73244eb96d611f4232802d06be006c1b2885909d63dd25b5c02d06be006c1b28b6b10b213ac1af83651ede119c7b84b6b8a7e14b41af83650d8a18f414682831cc611a47b7494b83421c02496c28d06751e1e01c87868ed703fc17182450ed6445a3e2c41516d61f146254929881a24c2492c4ef184a13cc82c492198022ff248ec5950741246e2cd83e10b7524660f38ea4922f171c2e2891391a210bc49748fd8b8e17144a5842f11b123e6856836e91cf1bb4371868283a7158c0e948cf8dda1b22459c8f916a625b2396c72d124122062788c3c90230d841b193ee8e5b30bc39687ab12591e561b1836529b11cb644089250046233c1a1872d184224a447387051226248447e891710221e5487788b2922f13fc281891d2622245a47ec8fd184a246a47ecc2112521c144898023119e0d0c473836506c623f48ed891d27822462492c36306ca1a3c60f49138046233c1b083630b86173421389168e5b244c0c1c35f06c64eec712417d86c20d8c603402398b224b40118c5d18b62494217891706c20d8c45983370b623edc7dd84151f85008e62e8c59125a316c4928707085e245c2e28503110200b4011802906be006c1b1836523b6247434684e1236e1cb445985b1243a2124206809d02fa24840c1880d11ce30b262ecc59125a220419688b298b708bc6174c59a42a2482277c4ef1879315e1af83630819315615581de989f0d841b285010a062da44a14c4791e62d4c4b34c4596a623a238cc3630e31310e2d8924c988325f43858978987f512c9bd86b3287121ee43d8b53111530f61b1836519d930ce44884e712b5239e1b083650c8a190c4738b53123530be617891300520d7c00d8363016b02d47124c318e2e461a617c02906be006c1b180b1081930b63af8928985300a41af801b06c602c42054c2586c20d945b44c238632493224bc497074110be2ef842e98431d7c4904c1f91fa1a348ed891c885f0d841b180d5085d30761af8365182340c47fc84712081302677d90551e95301e2e9842691db23b45a9894e980b4b6c86e810d21192bde2ca8af698030c9451b4bfd946e4fa49334bfb89ce289a5fcd35326a12fce5f98e5b04da391a5f9c26b04ee3b625f8d49d08792fae7f4902309123a125f1c09707a92f861b0838f25562c225efc6591d192f462ff863c855f0abc9c54bcf8e221a1a5e6c4bd09ed2efe834843a976b0fb41ee8f04975f14a494e4bad953e2eae0889092975304d45844b9d8122024c2d54b9b8dea1b9c34343c9819e0f225cbd4491e22151c7874b958c4e18b42a146958d2a2e54738847d1cf12e5623f84811f612e4e1a480cd012e06b25c5c32b16f12e067bf84671f092dee74184791d012dbe04c840c96db15c4326839696d70fbc01d836c96c70fb45b14b65872e14c41ea4b6387ba3f925a6c26b1da92d0e2198b98968346941474b3588662a32585c03d06d911561b0838f026a11524d0cb0b13412cb62fb824488ab128422a85429653152c2b08b3094133ba432f8eec83ef0b8c50481f687930f2483c4b178ba64fca589c0cb29992c460988b098c9a1282575c2cb162d17a621b85e8957b04bc9be4a9f8cb24e5a54ec4bd27fd2a6e1c494c480e70144039443b887645f2039c1e300e52a5e10c81f48987169426183d2952702642d48206950b528422f4a5785c20cda524c4bd08bd29161318a969477193ca4a4a39894e19b251bd26127d20c4c5064a33880e464a0e7c781037a17dc07d88070e3e073c6b14a31807a432a517c50923f9280e302826093db414c289474b8e0e1d2a4e8c5f501fa49aa4e7c2251fc1126e24d839683030104a5a40eb843e33841c340e581ca060407549cd832e06940a649c38e12056c2708ad292cb321c64b8d029223076c0ec853126852116101809127b520bea208e6a8fcf2cb49cd8bde8e5b244c488802e8e330d7c71246dd87e60fc470e43b387da0eca36dc2131bb11b569d984a1035a041c91e46d18a9e152c2a890488bcf0fbc1fd8f348bbb435c1fa83ed1c31144681583df203114362869459201e0fa4717450da04238ec1ef901689fb16cc2da8c1c895f14c4294859689533ed47de84151f71125e29a852d0b2d112e0e2947e8877424c53b424b84960ad2211d46d1e2102ae01c816d0155107e2b0858087670d9c42683ef07d638fa1d8c1bf01061c7a1cac1bd22290d4e1cf8cf685b3100c0d4c0470165062626d8b42830b0d242ee8700823f0a34144814e80b306a402c818906a60614276811e830b108c2ab85110a1e064438c92790765047e0d48353084601640c48557023e1b6c28181850daa140416c8b95146212bc21d42d980b206242ab81a906a61ee400a811f0952421c16c86e50dc614e42ff83d118110d4e0d49215031201642ab83b109fe140c08f81a90a022fac27c84f30372421c39686e50bce18d20c4c1a9023e016430786db0a0613fc0c481850daa14041a98beb172e0ec426a839517f606e43968bf917c628cc192939d0a1a045415f813122a90e560d4811f0a0613fc2798bb7072a435420f43b18b1e06a21a9c1a903720d4c02c84970aa606a4211811f0c1e1b6c28181850daa144439684d509da0ec45c38bbd0896) (ReplayFast.packedGroup 6 0x21a442c85ba831f0c64382868f02b20cfc42a92510eb61ea43cd861502f222cc9c1878705c9063618c868f02b20cfc1af83630b9a21543ad885102f102fe1d7848f063202d4382868f0166056419f8355085e20440be88d310d225740d880bf0b8e063c0c6885524a21d6c3bf879b0c2a05e44599107043a0b94041803901f207c40e79246831f0d841b1836512b64c44a7284270a02170c0c743af8a7e14b40148635016a185c0738f4683131c8c03740b3805202cc34788bf127d02ce01480b3031213a42728960831324fc2738930816700a405a88bf127e24c438283190c2e1ad442488530f261ea48df802311a243bc45b4029831202cc3ca88810052006c03f80b92375062605984ef112202d40c482e78e1a1cb20c4c72d061602cc61e84d50f2a055c277886f0a7e14b429d853510b223120c1c7fb109502ce1d787150a1e0ebc205874b02ba1a4c05a84d50166060c49d888302fa24bc0c488d1116e0c540f7941705cd06262058883004608bc386830b10ce216445b4183875e102c0c140b389aa0ebc205874b016a0d841b1870b0312123c05985c30b8a109c4a0448f816a0d841b28894816724c434984ff067e00a41af801b06c20d8c407880d15621e744148941239a10bc9f788d310d202cc3fe85e8831302d438584d5075e102c3a5869309fe0cfc1b0836306ca0624441848f0fe2203c558879d110e212ca72888a8fe30d841b185c30b8a109c4434189875e102c3a580b506be0d8c9dd8e2508161a4c27f833f03121c2c1b08365122e203c3218645188a24ca0c4c79d124a06223a5c3af00520d7c00d8363081624d405c8e2488170d7c1b184f312d2102a1d7c9710fe21d2c49c872d016a1c344ad84d70a7e14b429d853502fa251c8ef88710ffe17343d488d7118a3e7c1d747f1816a0574170835f06c6102420684d511220274396870d11fe2b4a3a5c97912e2310419f80b506c20d9427f869312c6256c3a5880f0f3a1fc44798b5312ce110c46447f189fe31043a580b512c6203c3f8895b01ce124446ccc2512cd23260c488908923110c24848958c8619144764871867e02d44b1940312b502d605a897c90a302742064343a49630a205ad1bd00520d7c00d8363068624f405a88510f56261a428c53f0a5a1a9c31a836512be0d0c1af893d18b2260a1a1c87109e622544c388c9065a2e0401188d9068621c4279898709da25cc34684ff129e225426a898311fa257c1b088c90b62487442888490f3a20348cb8641241e25aa5c0c87109e6261c27689730d1a225426a8983064a06cc46485b123d921c6592887092d300a400d91e1016121c64c1895f0052006c49e89690e2a13bc8cc8973112a02cc43884d7014210dc71849698a7e14b431a893d1306257c1af8365130e138c2d790371ffe11c4823487b86c20d94321887a92c70d841b286430c8a311a4a7c7070e0a260a280c50109fe258a275c0c1017e13aa45fc3d7030522ce18c917290f71914459448f86c20d94321864510f5039e61280e71702520c4ad894f130230cc4b489790e9622fc3838191091e481c4b84969923a2e024a7c0e71702520c4ad8891129e00b41af801b06ca30f44b8844309b63fcc4b4847d024a18bc81c48bf81ce2e04a41874b12b622444a7802d00360d8c1b28c33117e1c1c4b4812505ba123c4b892070996066c473811f17fa11947e4448f81ce2e04a41833d1122253c1b0836508864f04247900c9703039c2c78c2d129f253c44580e70a7e14b41b1836512ce06e428a872d29021c0c3718715036625ac265896d0c6a258c19284e70c2e514c9cf496981ce0d7c1b289439d163a042348ff29253118c73e40e781ce00a400d89290161244e19289c291ff508444848e9970211f42328f988ed717e43b544198336053a1f1d127091a03fc2fc94bd0899039e07383e308310cf619e83430046235a435d1db12111d2e2e285c709d7251c21788d68833315c49c921501ce315c8de83e3127e13ac11e892910ce24ec48b870709f21064280836306ca476c47f893111060cfc0ac868f094e06c449e8f5723ea23a220cc0c1017e244a1f1c35f06c20d941f1841910d60fa44a18e1687c70d841b2874b183e0f8c71a848d1c45250e2468e1090d70d7c1b0836306ca300220cc3fb07c210623a5c35f06c20d947fa848d1fbd10661b0836306ca387c2468e2681cf309407343af845e21ba073c88b12ce0d841b191bd12d224a44358c571266039c4a18c5122a1039e21a81b101421714060874b01ce25b43a284ef0fa2258c1d7841892530d7c1b0892889d730942758c21111531662d79002985f3f342328fb0985b256c253897c984313ac6108890923b0d7c1b0891c98433084253888898431d7c44a4c1f86c20d8c1b29015091a4012275cc2109d6197424bc35f06c246f424b48bf864a1cb2275cc2509d630bc4a78c1f117e1cb260fc02d06be006c1b28c1f185a3ea47b58e7108ce04941428fb0985f308461781b90ebe1cb419289870e2a421a617cc2109d62ff4616875f12bd30b6016801b06ca30b2610cc2509d600b400d836512ce30845fe895b185b307c232847d1eda39d47e682850249308629f852d0a7614d438c872c917f0c8445f4c1f86be0d94234847f1f5130067f1848d1fb92ff61af836106ca3ea42468fa6925301fc1d147198642))) (q (q (ReplayFast.packedGroup 6 0xbf437180e70b1213fc26a91990cd319a444744ff838e071417d868b013a00b431185890e12055c30a81c315a613fc43a468b85ca188c2c48709038e071417d819105fa1b8c34580e70c2a4f5434791ed0d6e06cc42988750f520b1c5b5468f8e12135428a84cd0f4220dc347469385ca188c2c48709038e071417d819105fa1b8c34580e70c2a009c00c80b10bd24f543d088370d6e135428a868f911e1adc334c4e112dd188e29f88e50c2a070c74c802d0396228230ac58905ca0c8c196887e8b130b9449585890642225a2c4c2e5005a22a42c481cb11ee14fc29e890c8c231e9c1a545e98e1251f48df88628bb700b410c823085cb0b9443b45c3825e0af2266c1c703860d3415f84cd11450b9646188cb0b864ce40168219038e22c44578709237e1a3c3d3879f0f421d643c9883705ca1734118924b09aa45d435a811504de183c14b88aa8b9b00b410c82328b8f139c48145c39196170c43b45c58efe1ffa2e1c5c3064a22c22e1c02d0b8616240e5889a8b8714fc456458983863a622bbc1ef1d25156610794268a7f071c0e181c505fa0bec37693928a7b0714277452f83de227a281c1c51d6113fe0e58e9889df07bc75844cd858e459447844459c563b9205ec2d7038e070c8b2402d805a1334451402d888a00b411784cd10da111401681c3045e17540e2822d033a06540d184cd017a247c46181c7004e006428180b1111e027c277859528ea25ec1698dd9029a12465e0828706a3525c19840bd805a01ac22281c3038a133448f81b51186175411680bd0a06223c07187470f4a0d44381870d230e25ea247c7130be100b626684ff0a5e00b40e294a528be230a016c4cd088a13fc29784910ab225dc24789450b8a0c1429e802707a2247c29f88c3057e00b22acc4ff099a24da297c4cd126e13344bb84cd088a123ca374491888a14f4247802709fe0f4429781c3003208ec2bb942b01e21564248457789fe14f4222848f004e0f4411d853f0192112c37786e7099a14dc86886c918723cd229fc1c3285a14fc078839f1c4a124229fcf3303863b8c0f28ea081d30304074453b9da23b8c1338e5089ff08ec26684ff0a7625dc22284cd0a7e230c26685b112fd14fe29f85031dfd14fe07383368a7713fc27884450192112c01580e70dde1b9c19886ca89ff1114266853f013a140c29d896f09fe223a29dc57712ee1334387896f0a76223a2bbc4cd123d14fe22280c9253242d227fc4db12ad133622284cd09fd14ee0ad8ad28a070c142818535116221fc18a88fa8a6b14d443b830b115d14d6184832110f914b60da940e89ff13fc2224503838e071417d82fd033a1bbc22544ff89fe08ea280c4ed07a913fe0e181c50baa08b40ca851689df070c275d43f1b211336064844b092f1b9c8a84491838a517c45a448f81aa177c2254445846646f446a44438e0e310a073c16701cd10be2ec822c88171c3407443af8036086c887439584a60c0a1b2c5f71072188a1b1c03d0aa249b21b0c01b0e2e1654744435f843e08ca1aac08f23ad0d0e8b48a94867f192c2bb433d863e28b2186c01b0d3e1a8c2c442e79b6e36e42fc8dc6843b158c1ca41f188fa119c7f941cf88f211dc2318ff6831f136c2738c36831b0c6459541839c123efc0b78e7282fb06cc0d889b081cf071c0e286a5060502d626984cd0d3213ea059cedf1dc21054771402d8b661112014c7172519006e014891d003500a694c94068047516c6d9401b80360d841af849700fe0e942bc872d112206cc05a896301ce14fc296853b0a6a2294169871926d5006e014817d1102125c05a80e701660cf44b1886f112225c427588d902b606c427f801b11e61244094872e8037125c43780b501ce1cb400d82bf05ae237c30d9232803700a4011849712121cb400d832f0305006e24b80b50a7e00b4296835f00360d9431d812511be0b3c41741838052008c24b89091afa51a410f917882fb125c45f8938817f18543089144805300a4059c49712b500a624b802900460d8c1b280b2805300a429f852d0c6a039c0be80bf08d630720bec53f0a5a18d40738483183902fe0738365206900a6073835f06ca00a47f840b390d613da014c53f0a5a18d401480e706be3ff2014c023016a0d8c1b28617121e476c4ba8443031d008e059872d061a02d401188890c2e14fc29680290c6a02fc0738fd2817f00a452b40b3804600a444c4023805202fc4c080b5005202cc05f817d05ce008a0bec36306ca1a2c349897509da132a011c0b5067e00a405980bf12c2063443d836106c60d94011894d085e05f498888db130a539428089750b8e060c4b64023816a00a405980bf12c2063443d815903e226141a184ed12ea073c46d8023045e0c2c43988591199073e281833f0b9a203c3ce81ce83e3140c05a833f005202cc05f8961031a21ec2e2880f0f3a2c942768975039f212c0c7cc2512d906361b1836509aa136c4ba818d130102fe1b18365017e135461984e109ce254c0c6d207099606443718514817f0c6405a87050d1e00a407383af091e02fc47088dd0d6a213c41f8669059e1cb205fc263017e06cc39640bf817e313c1d78941091e0c6405a8705016606344698023031e17142e485cb0bb60ebc4ae802310c20c6405a87050d1e02cc1eb815906aa214c35a90c918461844405822f213e) (ReplayFast.packedGroup 6 0x17d42fb913f1a2d21ce07a823a87f3135437886e907f21b1c43943f98a0e142458e85050a0e0fe45e98ae110f6318c43c92df19fa084465b487b8a0a141c1fc8bd30a16435443cccd7096a339243bcd51096a35aa43ac5090a0e4aa49658b1d12c921ce1fc85050a0e2f4c5ed84d9178521c62a48d0290df17d42fb886d9a5a4b2c68943f987f221b41f883e51a9521b66ad83db1ac90fe6283850b21aa4b441fc8d3907fa31a21fcc3f707f231fa435c2db0c9e28ec343856b238a3f84866815090d302540a48e5e8c6310d460b46298c6218a40bb486797be493c90b4865969e28ec00448638aa2120c1fb86ad0e522102430c26104ba09ec94247c58f8a04d424f4855880a02da429c69926e51fee1088f5289c313843fd484fa37a213a428c0bd1135213e05e88a2909708540a648498aa618f2030c06500c120e62c9858d02ed20be05090ce9053059c352923f08ba0bfa408c1c9227a15ac5fb480f8556196a405cf0104de3b223fec0d3005d1fee0ad915b27024e0a3f8c43513291f1624e92170ca209723e0c4031c6614a4825400d8002003408e479ba54e0e123ccc0bd114114de29b856b0ad201a401742f98d3a0be40b44587815a03d22c2c7c103a514662c385190b091e5e2b68a988037006c5ca418180360602263c01b098d1a7600d869c8f2b006c6744165803605923c3c01b2919086e00d821a8eff006c7cb477d803647723b8c01b29511d6e00d91a88e97006c81d474780364b1a397c01b28651cb600d94348e47006ca02414b8036052a38cc01b26251c3e00d93208e0f006c91e468f80364312345c01b225115de00d91668ae3006c8514543803643e21c1c01b217502ee00d80ba8543006c82e421580362a020bfc01b20bd00be00d802e82ef006c2a140e78706454205ec1ef017a00b410c8235237a230a05ec0bd03de039c16388b081cf07bc10a817f01b2039c05e815d060a00b4458857710ee00ac0d9834b0f461e7c3c687790542030c45e8a9b1171039e0ae8305005a0cbc07388771196230445881b3237e138448991eb02b61e9c3cf87590f3a1de40bb91b9018600e484840bd83de071c0e188ad017a15c2311cb9b186115de19b815c842b08542bb40bd83de02f22e6c5d3186115de01681cb03de071c0e188ad0ae345940f788ab02ba0c1415f82db1162231c386833110ee0d3407387a711821d6425d88ba803307bc0138019042a15c405c920b118508560f7802d039602f605e88ac83df0574182802d02fe176c2e682bf05ba0a1c14482d70c4602740788577039607bc47a88e50e1a0d343d08771042915de0138019017200b40e181c50aee071c0e18e951c863ab46cc803521f6121c73084071d4d188e01685cd0bb605fc0e181c50c46072c349462385ae0b7415f815d060a00b40f788f511ca1c341a6879f0ef247e48da88ea8b9b00b431181cb0e0e17340e1802d0c46072c2ed80f11d523a5c16382cb0b2a249a311c1c7038645942ed817f038a07bc749807f0d1507be0ae8305005a07bc471868f01ce21e4477862311c91c1e0e181c50d27374c3498eaa8d6f153c42e417f838a071c0ae802d043208c4198833b292e06840ce819b068a06dc00c817f01e24ca40a6417f82ba00b410c823106760cc40e281c702fe525a35acdd30d270844749468f82ba238c19788f68d1b03ec2fb87608d17071475781e3211119a6a138d9a8c9300ac247462383661384489821123d518566578cf303ca32fa2f4c5950c9a49fa2ebcdeb1d8208447a7419f833e252a0f8c47903e1171e2a787c48ae30cec0ae439582be0e5224dc571093501e6096807885b3023c16c424b8266092a2c4c649291114fe19794688793175c1e4453d80b2337229ac01b043200b48bd45038baa42e227fc5a3214913be38493a6862713946524307860e0c4a266c0d327f912ee0d991088887165490642e58a9e16da0bfc07f2375032e065907882bb057490a88c302fe071c0e2815d22d600b40f7890682ff05fc0e381c502ba45ac17288b082ff071c0e2815d22d605fc47d82e58a6a140a0bfc17f062a140a0bfc503061221fa0aec02d043208c40ae84d509fe1624172802d02fe492c22181ef0b8e21f2221c2e509fe18542c481c51ece16c44858893124647bc91391be82ff13fc172802d123e241c0f784430b12057433484bb09fe18540bf82e48977185417281c5282651d2221c6150b120b940e28f670b6225da0bfc02d0e1213343cf87790f2647e48ce890121de22120aec4ff0c2a0b94016815d0a7a21f20aec4ff0c2a1624172802d038a057447d81ef02b243bc7b287990f2e1e4c3ac877d109252642218865124605fc311415d82ba13fc30a858905ca00b40e291bf0f3e1e4c87784bb27aa504c77d84ed120d12ee30a8efe82ff185417281c500322c4ca38947482bb0b942c4861509fe13bc016887f111a21f434681ef245605740bf87990f2e1e4c449879d0efa1e7c25d91f90bd20eb4589888489df13fc30a82e5005a071429f84ef120914fe27f86150b120b94016868d02b614fc47d81ef21de1e643cb87930eb21e743be8849293212ec2218865075a248c5898623a3f2245229fc15b0c2a162417281c50e1206cc3458ad289ff18542c482e5038a039c29f862309fe23bc43c81b309c2270c345d46123d513fe34981c7038a)) (q (ReplayFast.packedGroup 6 0x31a496f8d0d010616740df81990a0a14240a38c8f0072302c69181a1002234ec437848d06fa0dfc9b8886c90eb14142858be48023333c1fc8cf125460664285839b008649f42ab92ed06f20f5c1cf8cf717ee4b0c4ea81bd10ea0f9c01c888510f2350c6c18d511ac201542cd85470bca021420a801117cd22160cc806b18a635346af8d750f7b312420a89bd0f7921e60cc839b19a206641fc8cf1073e4a8c1cd927d0086155c1bc8cf7258621d41f3803917ee017444387c30ea64b9a43ac5090a1631dc63f8c6d18de31cc9838c6a8333066415f88788dff153c67e46f181c20fbc42e450787f233c4283850b25d1066667581991899069e2fc82448333330437f887507f233c437881a70dd214140cc8507029a0a1c145930290eb0174289887500ba14142848883894e2cf243ac05d0a0a2ce2438c3a30ad2165a408c52b0b2d1bfe32e86ff0cf62042435cd6f10d634ec6568465255235e2435cd6f08fa119c97c8c8e902301741fc8cf11a06220c97f8c87255233942338b55199e4b9443546ff834e1ba40cc86f70cfe467c40844478aa222520d5c5330c7506861ab83591a4501760d381990342053408a826300ba06ac082904f024a004c6688c6311220f9a02ecceb10ea017428285091a06339423392ea834306840a38c8710ea33946758447073a1bfc2468cd08dff21d467284691aa9111e374805d0dee19fc67b8d0319d6197c02e887519ca340c23a92fa86df179467e41ab835632f202ec05d07f2111c678405d83421bfc4428ceb035632f4438881110ea33945fb8cf700ba11a4282850925d6252202eccfd0a8e3394675846913aa333c447803d06de01743d785270e4a4c8c66f865d0bca15fa447cce519a233f466788870a9e00f447c488590e21bfc0d092ff102121c637f81a1035619ec2a9932319791bfe6818cc70dfe17d40d08277190e2214667855108e221c467b8ceb028e197c626934119fa1ecc35792ce90e31bfc4428ccf04ee321c0d58cbd034233ac44b87ad0e42223c658856b05464504438489783424d04947488f99d61bfc438839d110e3342438cc4d0dfe2214667803708e209dc64381ab197a041443a82630a0a14248278c6319d64d043db873b10e22264605488584ee321c0d083f919e24b94631814719d60f9c233886a8dff21d4672423da59634620d0c1a1198106ae0d082630dfe09b41358d03198220442a983f919e24a8c0d58199190e33940a38c4d047a184c1bd8cdf07464b645198cd718c626ec435423d847a1bdc0d381c9057a19ec16f481187f233c495185050a0e33dc64383e717ee33946318ceb24fa333c27a8465028e0f5c626888521bd1bfe11e86ff10224c2a444c4690fd1204637f8115047a0fe467885050a0e4b5c4b246ff998e321c0d08cc107f233c422386ff1a0633ac4088c63255233942338147189a00cc4358ccf26821eb43db87e50e764c54309887180a201bc0708cde90d7313463183f919e206ac0cc850b250e10041cc8cdf01ea335c66880e1137120461fc8cf1028e204466785551465204662692a919ca119c01b93410f5a1edc3f2873b262a184c6688051112201bc00e80d920fd1bfe0d08cc107f233c42238cf710e2275495481c119ca340c1ae85f919d6197c23388890d4e187c67e88311102201a15dc3431549068644782bf034e066437b81a103920aec45241a1911e0afc0d3819917ee154c0a7888f057e098c1fc8cf10dfe1bc40d386e903421bdc44b8447278a0ae415d8601169e4bbc408817710d607f4180489999ca1234309488f9142223c08282bf04c6069c0cc8898911f223c65e48a5912e053a450cd0304ea321a44fc0410249226ea5d9126913304940208152912f0fe46788009088e32f41328cc6912b09bc8c2489399ca4ab46434365853a0d92448c5090a162232447c2691a0522362b483968fd3123444387e924b1222e97183d491132f046434887891a42da423ccb119fa33446678c6319ca33ac423848d16e1220e2fa85f710ef21dc67248818b36167466b92df196d21de9658cbc8d0f28c484b43f987f21a1c4418bf719ee221443b487f85a64a7a343c6f110fe1ba426a86cb0d0e0fe443cc1a70332054a343c8830aa619ec43c82890c750fe626a83f90d0e1044204808f267d21e634383f909aa2222343c1a703321a1c43c814c90ef21dc2828a9490f3220c43b92a30a0a1424672894925d633aa318c63117c91a1e441855710fe0fe426a86f10dd21bdc283850b009221e41cf81470d0e1b2c14681250c76009429c83d5267e103a43cc8832546220428585070092069c0cc8153051604940128557110e18ec29c83d510f1221e43b88830a0a19ec67b8bf7152a22160f38c4c91034bd443bc88310fe135437886e911021b2c443846f08c6222c43b8399073e069c0cc85070a1632846a1828d110a00940a9867b1ac2483420a853907aa354243bc8831116221c231846f25460fe4282850719ee0f9c9618d8318ee100c6b088772631222e443846b199d222629c8411228e1022443d305110522161cf81a703320124092828b02a5220e43f84d50de21ba4363487f910621fc97048838a0a141c0c7888309b22942441c5070a0a063c52548819102136c28285070a162fd2440c5050a1628d243fc505147e14142838c9290fb01ec017487b8be6) (q (ReplayFast.packedGroup 6 0x24d6144833a926741943424931843200b417481fd0c520a52497c6730cf20dba495c36f0606160c32d4459892a1162493c2ef0661249617781ac92474f64017491f86920854452491d923a247c7ed86631fa1247e33086651fa500060008340923b3df47bd865f1eed245e2e08e248103020492b491582ba1c4c3ad86c8921f15cc62a48f3806e23ca486c0b509e9242e38886c89213153c1f68bf11075241e22984f6920b24141918321148514862908580920b2e9c1968a188d671acc728490393c60c8419189e89203105447fccb311fb338c21e48fb94ee0e9247cc5511ea523de2a8920d1ea523d677984151de123ce2a58b3091e305240a086fa91df05240a081ac91db01442b092b491d7381c70284151c11239613a8f0091c7041401748e181e603b40d648df8aae2f4246ecded0a8e37aa46dc19d0346044a46cc3c30135235e05d86c691ab1a74461420184a6080401748d386764dfc14a48d182ca133a466c69d099522e645c92748d6709d479b46b18d661ac481748c7918e44aa3cdc54d0f35232e0bf849e9193025c0498688918f48fc96e48c58b060972461c5a507a923060da8990917f19ec14482de8ed7406c7b98f691f7a1dac80748bd9e6a3cc43598ef491771a74268430d868a0c341b748b9a35e439245bc48d01fa17d49498886916b05941e0809a91673cc40b78de29163377c78e82111d6922be75f8de904223d2a0b1c16302bf057c0174899827a050c44c48ad868e04bc0d648aba50a4ffa454c121024614d2452c1b7019206b2405c80b1c9522865bb840c91331bec8eb44ab88ee12aa44bd43702a50d4e2738352912b14d4116489380c6017c0d648918222182c5b9488f8a92418a442c43115cd2206137934690f7128ca4391a690f303548824877812a06b243ac65902761dec5d6802f0e0e058c0d64061858a299c28982c914d1004600880608f2f00443cb4869802221a21d7c011075d21be00894a290db00445c9486b80222a12157c011055d211600888448dab004436a48478022280a0c2c01103091d5600894148e0300445e346ff80224c6a37dc01127c51bde00894a08dd30044a4d46978022529a347c01126511a2600890988c27004499246058022443a2e3c0110d11160e00886048a870044347410b8022042a285c011163d142600890c08a0f004434b4505802244f225dc01121e911ce00885428893004484743e78022431a1c0c01121850dfe008908486fb00448414101802204021b7c0110e0106b600881ac86a71c149d2424383660c743aa84ba83330044a509358817f105402994b70879017631d913b0c6900460cc801106ce337c02e80bf013a00ec1f3839d19fa321c66892a90b8e090c8818cd7108e1eb496f91c90ed22a5c65b40bf817e090e02e8011261a119467540bf98c6004437f850700ba337c00880bf19ee321c4ea92a906a6335c1b487ad0e42090c3098415070222646754243802202fc67b805d06a60da43d7872513aa321c0cc8ceb0b06305205fc199073a141c66f8011017e016c1a98cd119ae0da420a87ad20ee4a5c0758cb6817f06641ce8cb119a2141c66f801106a6335c1b490ad1891017602e8011007a02fc07e847304860dfc11e42438022337c12183ed07b2356a121c05d002200f405f80fd08e608f6865836a817f0dbc0cc80bf073a004401e8cdf06ce017422485050a9e440c3d690770a1208f49518d3f1a9a10542cd83b5001e0df46b78ad0847b1424008803d19be141488187ad06de11246ae8d79048608f2284c011007a337c28291030f62427c3db87430f5a1da42a7836f08920eb428393051a1e320404190a7042207d42f090b1015114161b785091b1d090e07d8cdf06de066405f839d1a92105402e87210f0241dc62483f91a1614141214509a54635d21fcc5230a420fe2282c29b22e1112666f801107da0f641bf8d8f254635321b7c011088e0dba1fcc3b500160e121b7c877002215441b740bf802200f467b835308921ec484f80bf25be141c008854b19be32dc6318cfd0bca429a1b7c05d275102fe66b8011007a33dc1a984490f62427c3d787250f6e1d4c2a589d5022a0d9c1ab805d06de15fc1fc8613037a33f444085b7017e33ac6818d6f2546224a1b7ccdf06de33da1fcccdf002200f467b835308921edc3a987ad0e42275402e9149082a00341c2437f8022337c1f783ed0a0e31fa1becd85254635aa1a9ccdf00220fb467e41a1a45e2f62008cceb034206641cf837f06a6119c00886e90dee33dc33f865f25f50d4e1bf835303420fe4678837d080206641cd80110df61ba4284850b1a92363c6ae848d082a0e7c67b85f10bca2fba1bfc35303420fe4678837d080206641cd801106fe35246ae8d79082a4aa443a914919590dfe0d0801103321ba437b8ce525520e7c67b8c870cfe197c24092fa86a706841fc8cf106fa10040088d671aca352c6b0854d0b360d4c1bf8d5e86a700440d08d6703320e6c69e848d08ce0d4c0088d670dd2142437b85790cbe19fc607437f83320e6c69e835900ba4aa49658c9910f634546b0839f038233dc4ea90fd24ed0df61fc92ed19e10686698801110d634ec37485050dee068497b8cf6834334a40cc839d034200444358d3b0dd21bdc68d86830cc64bea0d0c0111a76348c4358875082a349c69c854d0a0e) (ReplayFast.packedGroup 6 0x207c50b90e9143a16dc28e90e70bf60a2445f8331270a0a6c1708ecb00de00160028246943b1a9c356833b05123c4a50bca7f13ce2a345528a650e1a06cc9e6931c907b023c20284c5079d20360f788a28f372c4c92480030bde17b42c8858b0f3618144e1880c8f3703cc03586ed16e2260c2d5819b0f2a0aec874942905bd1dee06c85e107c22fdc00c452f803201ac1d143579d6e2f4475a401987c2000c1ab83ed00310d5e0788da28033000c1f085e101b200640788dad17de0d5a24dc08f0b22162c46a8bc686af153c1b4910308ee00c4a388dae839b0a845b540198a9e000c20b809d041601642c8858b20e603c42f685ef1b361e6c1078da1249236b424d81cd0032228a0e6c2e101e2366c6d3808716260d5c0de89c30dda2dc42d582eb02ee36742f986e90dee36ac81980ff06d21eb43b48781100e07e40e682468937000c0788d9b093600b400c852e893702741058b13093617bc2f685910b161dec302880d8eb60cda3bdc6ed16e216ac0bb8795066e1ba41cb910b003e50f49eb449b81e6007401386fb066e126c3ad8604882f03c46cc42b391c20c0c159892a848b02bc5b0405987c208bc5498bb507c2000c937822f24ba2a4c3bd8b1305c24adc2d385390b32178406c8be717ea49245fe860516e20bbc17a8eef1d96016428e843f0fb21e04122831b064e286a122c241048a0a6c07f8b6b092a3c2202cce9b00a22a4c7828c0103c6016420b8a1f06460cb450b40598c82332402c8579087e1f6c40f85b70d561abc3548323065a203450e883d0ccd300648186a70b6e208c39c807497fb178406c8bf78a9e2fbc41d4bf5845e2a4c2f080d917ea3c0c74d8bd11e092fd6a2380d90d6d2f9e1178a9316264adc2d3853924ba49bc2f080d91b4636646d3854f0c0a2f446d28b711b5a2f9c1b48bef8f5e1f6c21f4be788ca4e1c6d54bd19892105447e4b7181e62dc21f0c00301b203c46d48f071d42153c01b805117a20f5c1f08f21011e02e40228e511e5e43849984bdf81e20e8a5e8cea100a21ada5e3c0f30c0a2dc6470801109352d8605682148f3736946d48d9b1b321e6c6d3459f8b3e1e6a50fd4770879284e19d833704f6260247bce93041e3a62433c54f09061ab4a3c479b810e10549588c488ef703c4001c59500051ad610a802f0202053a18bcb611426283418b8a1e85cf217417385510dd23d4a173c8f710b9000e001807f237650242f7822f2492517402a90ed036e44c407a814d05ae031c8e0858b0b2208141cb83a300920aec0f78707020a0af412b86ed0ca60cc422194750d922dc2102c65910ce0e043bd4189a76a008c0f186b528c50156a0481b7226203d40a682df018a031c0908123050e05740174003845e2a4c589807f036e03d48c18531018e08142f79409068e21141c08659072e14e429485991996178406c8153029a0e8c16b82a70092483409291390f7203dc1eb80031e8a3c7476b8eab1ea62f1c79e400380aa3cbc6d68f251e323d6c0014055979a0154a2382e71bbe3c547668033010a0d6c0e0818885cf000c7678e9f1e562f1c7914003882a10f43ec87e320ee1cec001806e80ab369c6cc8da51b6a0b9c1ad81bd00aa10542b1879a979b3a847688f171e6e3cb45e3c4670fd12eb62fb8f3697272e4c79a8ded07be3ca25d5c5910b1607142f785ed19960aac00e89c304052e4e5c983dd07ea37825cac415189632d421e4b939e6a378c1f48f20840b01fc8dd90d30b22162c0e285ef0bda08bc0db820501ea270c8c186ed0a722dac809924305be0a1c13e82fe970337dc7c64aeb83d2175a554cdeb04223b02541c0610a260b4c5754a7994f22a0c1648aa896f350e4a25821309d5081610285310b4e0dbc10288450a7204c432d4b73a78e4d9a5b8cb61146d2dae2b3865a94270c241918a1296c30c84196831516f12d5638986c896a70c6c1938329143d2cf630482909663420403b4b258df641fa58fc93f23b12b460d18195029d2ac604a936095370ba412d853921ed1a1e2448686953316ac0bb49858676261419b4455a65611545b04a9787324cd49f74a858d461a7c41c4a818c264342534c04502a1299e385866c8e8f02bc056874694af1544a118f5294771ba431d495b86061a7c4ad4a3392823a42518d239031e304a517c123029528b602293629407092419b49e9811a02e2498c931066d278e37a86e70d0527565d5909a93870d141b7895d870225724dec6f9034a128a4ddc5ab0f2926e654380b893071bb44c14925924a21124c3c77f0cfd261613d8302930716ac49f49818d4a4dba4bfc6fb017125f6008839692f71bdc89a497986060cda4bbc3bd20f125d60e3802e92e738e43308e3c92e3009406b494d8dd218ec293865a8c8b224c0ec418b8c8a062a35ec6bd129925be49f836e92db017c0ef496b866e00ac198426f9dda3b1c1378e4892d31c4434b4967825a01a24b2c2d723b1258e28281de92c30dbc282893f03bd257e155836e8f8b42f43e2495d8d3e05da32aca2f0caa05da12bc2570606256e351817692af0d243cb90da92a712f496e494f821644d24a6c6c306dd252e6fc865f1bf9252691692dc928f13ec5e6840c928b12242438ff8928311fc240847b200124fe32b865302ed24f610c802d069207ec1778215035924ee34e893982ca134249bc5a506dd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x98c14482e10d1917ee6cd85fb1b4d1b3e3e086a30d9e0b2415646a39b36083c6d0468d86b23ccc2a3855f20e6394479b868d1da117ee1ee80588b3f4da4760436b83362612164c3dd00b2105447f8ec083df1e640f788a7278a0b2444e414b85d60cda05ccda71b520f7405c40bf8e261b8c001822f0bc201fc8dd80bf02960dac6f683e7130a3bfa1c2c549126a3d4a1b5cf1d152603647a78ded1e6a36cc794855f00a60f7c20a88fd0709052e05f807f2376000c11786e30e261c5c2f0814b130a4f520a5d1bb0dd603640a58ddf1e3636942a3803309360dac74e449b83ce23b21b5c49b036e19120a5ca932376502437580d902960dac6f08d911bc637ac261c3dd12010dae54986e501b2130c1b545658a3a14bc01983d88a5f3ccc1ab8f268a3b369c1ab8da889874dfc15e849b836e22b4828809119cd052e54991bb01b20b7c0db864502962e4ca15821d172a2f446e9421da89a369a0a5c0d9029623746e98d911bd6158c598414b84c62a4c06c836b26fe0a1c144904d043a0fd45ca8da71d3e3c9c2a388ec817f01fca048003045e1b9438987170bc203640a58eeb017e3d3c458802315d6126c15c8ded07ce00cc77f91330a8a15247a98283261d126e38b8054887b048420bc0490e0d02fe06c8eeb15263cd478e8f291e9e37b46d983df006607a405f414b80fe082c001822f0dca1bac38987170bc203640a588b100464ed457583e111ba37ac2af8b3087c308440198ec107b3151c89942af850225e20a5d1bb281203640e28a9307b20abc9bf82b9036e45bc07a8645009202440638ea902960182157c3e111ba378c6ef8de11b2237ac83582ae87c30dac1f043d99dc637dc6ec83d91dbd0fe6a3a8ded07cf083476143e184263bc2154c163066d08761ac8f331e4239447688f370a8e157c2cd8085007217dc07d868d043a0b84750884505524a2a1eccb951dc10dae1098ef51de60d5e1fa8b9485cf0fb435b42af83d244ca105c0030415091e29385330c69082e03f83a4833f025c0b283d4833329a43a540b981b236a46d28da717a2105a03ac3ed17e2440a001c5950005006623e8564801f11f49a44003a49220340018075011e0064007839d1b6608bc9278eab00a20e6478880370bde17b40768f4519f23cd406c80b903320f5c1f58f4b0a3a130c1c6860507ce01bc097873b16d61edc37493411ea506661ce8db3006e03cc2f785ed19f2178406c82e710ba01bc2a887351ea61f7444b843d0336104c24d40b981da33e41ce83890722126c0cd83e680eb0064007839d1b6608bc9278eab00a20e647888f350bc2036479480b903de003c1ce8019000608bc92780d90bc23cd41cc8f110bda17bc0798db31d56014479480b928c60f645898cf90b1601d41cb8013003a212c173885d051623e203ac00f073a006400180f301da33e41c88075248628b48364075815a02bc03a40b987b236cc01b80710e6a1f7421f4075805e0404425406382ce13d2007c0190b22162c00185e101b24cec07880ed045e17b42f780f31e6a33e46d98f1d00a6018c0e1912d23820a6c009801d003e224c0078f292666466c46a883d1e220f5c3028f4b006e0ac432c893f1dae0efc0b4819905c23cf423580ff0bf201d41b5400f801e0f5c9b1400f882a0a6c67c843d0fb21c843c09077070a0fe494b851f1d860ed492e82af001e0b841238ed680c7006400180f11e6a018c1eb819f1e52023c05c80470745067e1eb859107b249c478840638032000c7558f1d1e6a178406c8bd11e52023c0318047080602e2031cbdf0005016620a843d196a4a5a00cc01900b208bc92740598032072465781c300060164117912d2382004c00e801f00c6082c2f685ef11c24ccc0cf42ad9d72083c77a419f8b22162c4c1819f13861a740b4420b803208bc8e483a280eb45741234059803208bc665912d175601e200cc59100060064023807500320e6499d80030f820164001858b0b220064023839f073200c492485e101b2082c1ab880d05590d5e10788f71de6167c77842ad8006162c2c88019008e0e7c1cc803101e617b41568357015a0854425874b27da0a1c4914357808e16443dc420b86ae3a4a02cc0030b16164400c8047073e0e6401892491e5e3ae466d85ed0bde083c77a820b101a05dc15685a50806023c302936300b10ab62c8858b02ee16ac3ad86a3066d082e66d85830dd21bdc5e641cd87ba2f4203ac3d70f7100c62f785ed045e0714937808d256e497429c89c3006223849f6815e80b32384018c17f039900662c58003013a03641f0805904160064035807507ae0fc41f683dd1e1a3acc74d8f0501da17b42f7820f00a2023c77784c30c0a504c05c8b4b27ae00c40228e4d07464924785806f0e6e1d3c28e8389057643a445f8f13055a131427a42ad91c20acc156833116d6211c13186f727ea215a28ec83d093501d600c806b00060274105805907c2178406c80ed0a5e49243bd8eb31d363c2c2ce820f00a23bbc406879b0a3a104c1c6843d0fc61f6c39d881f00ea43a445f94231e2616dc35685fb1e1922fe45f812f07cd17eea38803100dd14760018059013a082c00c80d90bc20f84297877b1e163acc1078eef249220343cd808f075a3a6c028859d06f617bc2f6822f0b22162c24d88d5033e20f4786843f0fb21f8c3ed87810e76) (ReplayFast.packedGroup 6 0x1492785e101b2059c03bc8f70d46167c2a3814a80c31c4c2f886ef0c6500ae0018b9700ca0154078822f000a493c2f080d900c200ac120944b120637047ec80771ea909060018b9700ca0154078822f000a493c2f080d902ce23dc35182410ab250e2120c59f00ef1584598402b80062e5c03281ef00aa03cc07680f1039a08bc002924f0bc2036435387130a0e43cc2f892b70dde174401586cb01720b7c9ab829b057a4e24827807728963d3c7558561166236ca03bc8f70d46014403b942b176a090203bc0770e621cd43b1909f2442317c28f8f3316c616da030c003172e019402a80f301e207341178005249e178406c8e151d520b9c03089031dfe1a8c164807714f21cec2da87b710763bba173c1ef01e603b4078871321e617c42e8802b017245b4170c0450d1d063e04692b7124a269c29880b880cb000c0f7805501e603c40b3806511c2063c105805501e2444a0c7c055000607bc47080f1031e444a120c6b71c9a00d474d849b1e1d019612081670006015407880050336019458b85f10dc61c4c157836b02a10abe157833a85932e5c6cf8e971dba1a34774424182ce015407980f10262404c0c7813104172f040a641ef8dd61bf42f8418f8006015407980ed045e0014927848f0c9225ac5b982de82cf000c02a80f301da03c40e6822f000a493c937808d256e49744d385310a0e0e0438d80b9124a23840b381ef072213dc105943926f630fc482818f14a1082e48181f985763be20f7c0b90a86053205cc06502620e5a030c08d038a066202ac07f0006015438b85f121e6197405c822f000a493c2f080d928120184a258f4f0046146440c873903de014475541efa95a37b2030c5cf038a4f7400e93f3075607e457b4055841606dc05c8003039a08bc002924f0bc203647a7807f2812434c8dd944b004643b407a801100ee031439d881b00c201541cb8b170ab617c42c0871311ba0e141f3947480ab000c1178005249e01fc0db91bb21a60734a0483ab029a015402482bd038e1b52030c1b71c2a4ed48b681ef145e0182105c1b700060734002822f038a2a4c589807f21a646eca0480870756053402486d4839b1b9467f4087a376434c04380f48173000c1178005249e178406c80b900fe073456a945b1552082c32e851910022062105d1bb2812174c37e86f5000608bc002924f036e03d400880c527e60eac88e814d00aa041c0248975153d07e62ab8be0839b01fc11780b90b9e4e8c85a40b9800608bc002924f0bc203642f886e30dd61c4c03f91bb01722b54a2d93d51552151c87681b7166200442ad8397130a404a05cc07f2376502400185f10e2e1bac372822f000a493c0e283ab017202fc15e81b7115a053400888452306012410040bfa8120b7c0db814d087a03d205cc07f2839021e00891830a620e5a02cc337067609241814005800a3c7400181cd01e2001405f85f1045e4f0c07985cf0dfa4cec2f080d90416011c1d88ec31b663d3c2af8f351e52105402c83db19660f5c7a5872126c649f44098f530a921604a2588932889001600180bf0be208bc0e693c301e603c437e933b0bc2036405c8da51e360b240e181c90ade511414d8013009a007444981571e2e3ad40df820f1de24d8c4b582e105d6059c766931f1e2a0d6c04381f905ce0f643c0800504810f661eb83e084830bac76682e101e603b43c0871f048203ec131868f1c9d0b9e2f985f70aee155c78f41f99e2a021c1ad83d70b3a06fc78b85471e06102401b8909266e13543d687b10ed241dc38f909f03f24a0c07f85b7018617148ad42c98006073405c8f1b0a8e03c46d285e101b23a740a5c56107b102e600181cd01e202fc2f8822f278603cc2e885cf0dfa1bbc37a933b0bc2036405c856f288a004c00e801f11260b24173820b0d9e0ec49b1896b07ae0bac0b381370296130c75b8ecf07be0f863ec843e87bf157c1ac8721193a496c2f985f909161184791414b8abe0d6475c8ed107be41cc2a3881d0b6e1a9c0a543df8e42327492d85f30bf2122c2308f2c85cf03643518da912d6059c98f85fa85931784001822f267602fc2f885cf039a03c405c86fd01e65114449801d278636c479980d90b3e0b2498f816712d502e606c82e70a8e157c1d283b101720f6475084c31d3d0f660f38b3085cf4f0c06c8db11e660b9c1d882c985923c9a1d8c4031c650b9e6d880531e6603641738f0e839b073478e800300fe07348dd80bf0be21bbc11785e101b20ec42b79445003a4f740118f4f1bda00cc1f3947512d60c0c151824904aa3bac19d850315d6151489943b186b2512c7a783d90046014c6f68eab1d8600cca56849b244a1cc42a4848b0ec60ec47a98c5f01ee4abc14d8f3d01fe03f476b80091cb10f665498f351bda3ca41ef8706839b01fc00180bf0be208bc2f080d9039a22c49ee801d288a3c6c6ef85471b4a1d2c74e41cd800608bc05f85f100fe46ec37e81cd288a06dc44941cd86b21784001822f00fe03640e68a930046517c5548ad50abe0f6495c83e11ba641344098dd50e421d8c64e925b18be17cc245829b227237942fa85f91bde00246eb41cd8a3a374c6f181cd1bc114762b2852f0a3a50ac261821c8e9700cc24d473785765172383ceab17a23ca2346c037093502fe00180bf01e20ea20a5cbc106d623840a5833b066e)) (q (ReplayFast.packedGroup 6 0x1a0416882cf0a3a2a2a168ca7d05a22e3a340ca6b0a3a2c8a32acb270656286a324ca5117660c745a24633a78a1df2086c10d0359185612882fc8bf732e441290aa8b8b1c5c34045b58242053a2cfc131241e1be402a44e989ca13a460d434f83661c241a745819da63be22b7c7050c32199a0c6c18d16350c1e1838b8a8acb14e42d38b6b06dd05fe0bf84a087b30f6488e455b8aee2a6210dc21b16a9156632a836e8a8b086c25d4503957e140c55940638e260cbc34d8b550d9609fc031913a82d305a49dc8adc8a5f2af40db8893114a3f82159c2b315b113fe2ea856e87b31bb432a436185a2147456d422f85da096a0c7c59102ed00c63578dc48007000c0c79249000600c456c42058dd24832018c20507b215e41b08031060a000c42884ff0eb62d5430789f3160606cca18420587b20d8429785ef036e000c117807f0b22162c102901307bd081610282de8a5f0f641b081b700620c14001885100fe13fc3ad8b55112e04c41ef43d98062000c1ec864909fd147616682d30a251416185875086c3165427f800310a20d82281c32513d513fe01880030565130e34d8b548887189c31685770be10dae389836a87b32aec18e89f286d7474c36542b3961a2c1212acdad12323d0a0b4c31f063a27e2032c6430e1a0d3441a8a3880630dac001803104aa01fc03282b301e5019601880651db5052e6d081e31d3103be76d8efd03d23682063cedb1d32079477e40318006214411780ef0bda17bc2c8858b0062072489691c1195e0aac00e801f018e18144e1869d036e05a445640bf8e1a0d32018c06500fe052c07782550006492477c8031242e0f7a018c00307464cec2c585910bda214405f80470f8200c41ec920f082f1bb44dd43d9a492000c1ef414b81de492412a822f0b1616442f7807f00ca000c6618ef902960b5c102c20507bd052e03285ed0bde0e640db92490006214416f83d90b1616440a5813f0246048437d802f07220f7e5778b03094e2be20a5d24315de1a54374814b02ee2dac28343d9836e50248dd80f5029a004406283b18246048401740ef80fe03ba1d7c3ed07ea380a12ac07f0b2a03be032822f0752493ca1c4065800601940c740af8b2a188a032c0ef00ca000c428807f076209541ec941d036e03b4057868e856704bc898425580ca03bc12a807f076217bc2f683af283a0cec19893d70b8e1a6c2b380ed036e444c0a890130a860aca12ac0ef00ca08bc0db807f0c2a3aa41ef833b091e1bd4a2291d9112625ac12a938487bf08bc2b7848f06750d461a8833a876332bc5038cbe875f16540328622872b51142f8436b8006063e9248a5e81e7504456d82c7159103be0798065000621440c7839f01de03cc0c7839f0b2201940a881230f71063e079807f0b1617b4032800310a206dc80983a300f244c40a880b9070a2a1c5174167a1d236ea079d24900ca08bc001807f0752493c7548a5e81df01e40db913102a250240568a2e810f059c55d4077995e1412032d24900ca0afc0018851031e0dac19882df068a1a6c03b80870c0a15e4320865901de442c329844281df13c40778abb01e62b649fd89f281df03bc0b3cad913e62bf41218aee81e72b6c4fb8af304862bfa077cab90a26129c55b4087825e000c42883310d3606dc389822f0be243cc27f839501de0534043904f01ea105c208408789e2413c092801500924f2203bc00310a201940c7836b05be0cc434d834501e6181415383450c0a196409781b700fe16440a6807706064c5c470808723260e8a079c00310a201940c7836b05be0cc41a28713045e17c487985d101e503be077946716e503ce09781b700fe0eac1d4814d01e6059c024887527e50dae001885100ca063c1438289065e0dac0db92490e26000c428807f0eb60534363940909aa027456c89f316060904567436b8c9201920c7c71305ba0cc40c785890be235dc316857686c316246bb862d06c1082e1a3864f075e362c2c486bb0c5a15dc4b441ef95f62bca0c7c7170bda19d418640658762019403f81b7000621440c7837506762f0416b814d16c202fa0c7c00310a2063c2f685ef0b22162c0f780bf008e4d8c4f4833707be26120f7c12f0415063e0db822f03de474c1d4820b034650240c7836a887b0ea405c814c80cb1c5c2ca85f1039a165438b806506750f9e26c8afc87630ec419d43e18d3a18121d8c3b10b1616442f785ed00fe0a1c0018851045e0e8c0db9243139a0e140a680ed031e0dac19b83df8dda270a0ddc1bb01e90e3e1c7839112750f6e5a989fd0646281218ac31513f90c26184832113f50f663a3940922d9082e0db820b22610ec603f83aa870b46ec86990eb12f9072e0e580c287030cec19b82e784922592164cbd31786136c51342c594fe2a9453d89e704831c34a0d40f3802603cc00841679fc2004c079889282971ba431a40f3a6c646ea03bca2d23750156380921f02ed00ae2ea9466800b0b14541400380aa000c117802b0e2e17c49e180f1000a493c2f080d901e601dc02a8003000a08bc92780f100561c5c2f885d101e61bbc2e7816702ba006c36440f3800600ac38b85f10ba243cc0f7805501e603b407881cd000a02e40a682e100cb19fc1448b9a8057000c02a80f1045e00149278065005601840a58167a896240c77f414b80ca000c02a80f1045e) (ReplayFast.packedGroup 6 0x50240178543015a27348c789e2801f02f437886b70b2a08ec118858d018a518c007814b236a00645628e250b8225a44e6883913c6189c61c40198032059a0a5d131026203240db8a01033100666ec83fb15c1003e2ca82310b2608ec06480bd0b1a518c0db91310de2052c00789cd0d461b9c00c400f82a208c411d80c9036e44c4119854313d2003c00c8711067500660958131003103168988131036e0e1406281988de308c40a8812f1c2a459489881530dea194c082823b032a1644116893f03fe07f4017812317a91ade0a8823104661adc2aa86f104764efc89881b7019250242a189cc8de3054435b80490732155411880bd046617842c585ef0bda1bc40c981a3026208540c4822d0aca02642a181770dee248c50182ca8de305442f685ef0b16000c2f086b7073208c491680490aaa02f41198153032a0624116914f0de2054c0ca80bd02a2248c0028121005e0b2c0ff805512f6280e43881e31ec236d2438cead08ce3a8a378c5c125ba44ac5bb84010dee48fa35bc6f10326068c09886b702a208ec11880bd0296280c00246b790e21bc40d1819302a208c405e82330bda518c116942d2846150c35b48718de2068c0a88231017a08cc2a988710313154c2c585ef0bda0622378c151046202f4119913102a608ec0ca858b0b2217bc2f69463045a50b48a7818928461ade1b2800517f2048c0908a7316de00ba1b2c1671bb23a5c3788d9e83131ba40bb81ff076218ea00cc151293e02f432e823328c6003c8278189044611cc4bd88c5284600646d18db51b32367481983648033078c00c8ead04d23a52007c233051a003c4f18543045907fe0ff822c86cb09a41b2414b82ce518c06c942d07da367c35b80511d2d003e0c4814b0502003a501ca2f14030e8c2b48397113a41a404c822c93ff198c5ff4957a2fa255c21749fd885a034c8e049bb937639a42408f848ecb184c0bb4385870a0e8a0e8c1d1269a1d9405193548bbf177c4fe496f92de3d124fec0d5045927ee046822c93f347dc0bb49f7843e08c2011c023276927ae116823087c317b42f780030bb621ac24a83e08de3014437849239bb250b4a3183f51b3e3b8476f80e1172924460fe892291ef087c488479786de1e5c32d46a391ee078c351400f801e198ca288db493d30fe41af814ba8c6052c1098d9103c6374a4e8c4fb07652736118823b019208b2007c26306be00646c88da31b6a367401d800e8033078c8748e9500323ab23fdcdef0ff63b124dec20f1d5d25a61188969047526ee23e847f1cdd269e2a9859692fb08c411d80ed045925e62d185a708911b6e36d8eea84c304241304975a49e0e8a1c7c38f22951b6e36d8eda8dd71bac8be494b929638024b7cebd041e3be24b5c68b046925a6064842e80472bac01144738cee19c42394849a12629dc24e849f0ae64df2239c4730dd221224b2c7170475254e77c82731e8d2516084825e92871c64213415f85fa0bfc0fd815e87df0fbc7d74349a45a08e2119c349046308cc11849299d16250c23d89288d1b1a3436548ffa25641a2430cbe5263a2c3a426c86127fd1b767a288ff1bcd16162468584876721341d986dc928310dca004937968626c236ec6dd1ffe0fd470d492588ce120472949238a6a10ba48cc59504750c4e1898a3e922f16c45d349099e72395423a8f469203138455048ff84263be247ecf351bc6084c77a48f9975a3b421fcd3d507f123b658b85f091bb08c48e1823a867b0cf459189ff064a2cca119c0030465230e91391ce85d70a9417581ac917f3c4c78584671e1122c623e84671f51202e5f9880a867b0cf45c8832b14290cf618e833c914f241457a8ad7064a27c2452ce4b08fe3bba2f3d3750bcd22762ef93f2912f334c834489396ae4fca43fca9109ed0e2e1c583bb02ed21d60b284d290d31a74267485d977e493a086c6f513050426084810c90b321141e64851a65a14e452445a18b42169425d84ae8bcf3c1c2f38de2908b168449b483d88a62c2241dc8c3263e1a5a40dc40120c920465a68efc84db09b4768467f8d7619fa406c69712c520061968321165501568d680548f371e6c54947f1937a15623eec34712dd1f667df8e3102da3a1a3e0ce3702da3a3a3dbc5310a5214e445046578cae471232cc6570cb224fc1dd83968f3748b42e047998532280c14a477d93662ee421a8bd68cff1bb4371867e8ef7251c2084751881a254c20845018a0210423a7c533102111ae23590348e971174147474795461fc4546469f8e3210b2319ca290afa28aa30ac93f0c650c36416906725050c2638b830c8403071410042b786120ada0b4cb5302d10c2618d83088b0f12044a240c5818a161a1b1c48906c5182634f8614845f18241174735869222921aac40506a90f4e25e84010a520f4c012852b08bd01de0e480768e1711d44e845eb8e1617aa398c32110b11cb61ad912e8e1307a4a594707821e52c2382c15d0e591bf69db80588dd741a492744e389c6294236ac4e9147d1b3e1eb89168bbb17747fd8e3b07de4082346c4770d191b2e365894116f508f601e823c8d973fe47fe84871cfd1406280840c8ab7000c2ed855a859721fc5ac82cb17491b2604888688d670b5c70a468d88fa28ca32acffb1fd20fc47fc46498d663b8a18fc6490caa0c7c1928a008d030ae49e282a085a3))) (q (q (ReplayFast.packedGroup 6 0xc8c1908a508de32fec5ed46bda37a13ea35bc91318250b3e52c8a61059e294a034c21500d11a8e19b82811301196604888768a17142c4fc4655802e4d6a311c1050dfd185638b859f80062372221c7170006176c22143fb967a0fea297c52f1081164e42992dc8acb19541f583ed207d0a4e2c186e90525150e34d83308a5f4284172436186c22a2228bceeb137a3b6a266c19d00d112664748f80892f1ee400b886a88bf271c4e584a713b50fee14892a105310f8649b8b8c870b144c4418b3886c32cd44ca42af8006176c1a289c30dda156c2c182fc83773e2c32f8f8e81e703cca324153851a4432007c00f02a603bc8de81bb0475066624c894e82a7054c0078231043200b4889815106c245443718715055d054e00781b901de054c43991bd001d054e0ae800f07c2444c0a981b901de06b4096933d06c206640dc851722a21b9c543838487c308c48898153001e06e407781ad025a22b4a4f8497045a0d8428b887287b308c404dc71b238501e6024868e80ab254c772400f80aa003c5cd8079275e026c1ec9213139901e604d823a801f003c52f8231043200b404d823b226204c40db807900aa003c1ec87370332023c834838487b308c410c802d013608ec0db80ef06c203d21e5c93d06610f264a6836e870b0ea48be8365912627321b0c151229e02340db819882970cc419d81fd0035026e04d80550c45026e11885d501de052c116809b00aa003c88981970006474c46e83a90e26016453b419787f2297a0a5c055000623743898231043e073470a85db001e05441d583a906c2012488e8391020e00bc09281fb24ea0cdc148855724f103462e98003150e41fa062c2bb12de297a056c131242e487c0ef409b80060544077914f0462175411681510006453c02a83a90aea026c53b405581a203bc11d81b701ea0344062823b00aa4ebc03c949f152e02b4a09814b046102b600780d1015a08ea062c19701de06dc07a819702a201e48988131111a01549d7949f018a034400783a3015a463c4f1897c815b06dc05688a30331095e1cc840c818b054c0778151032e01e40db80c4834b07144bc862908e5065e068823a82a7065c0d2815281a3165402ac0ef00aa08c411d8079226204bc098949f01a208b49df88930aaa0e8a068c055047606dc03c823302a203bc062c54301e901560078a5f02a208cc02a85ed01de08c41168591000617bc12b80d10bb6003c15d80c481a3034490b42578ad62af42ed800f293e29dc009801f25a60e8c12b873714bd095e42487010b3e117c35085ab077e1ee202ac9f700a903be0ca915680ab003c02a8a5e800b00147724055846208842c8858b0006176c0078151229e01540978e150de2194c03484cd073222843678a8880ab0544001914f046216442c585db0bda17bc119800f00aa03bc12b800506620cec77281fd0d36156415d425782a208cc2f785ed0006176c2c585910462088400781230242095c0bb86f707b20d8615d94571dc9095e2b281ff026200bc0c4c39100d103be36d80050246048414888470b0624440bb4055844216442c580030bb617b42f781890dd204b403483910aca05da00cc2812591003e00c800f0466444c02a852f0aea0ea202ac0190462087c007823b00aa075c04d802311ba07343898381056603ba04dc15120fe023c05b83ab075207348e9885d06e64764305855a80ab0064007921280333aa4007c23302a2444c0078fed017a08c4112915f043e15ac10c852f047616442ca85ef00aa07540628257013600640b3c51d06c22aca04dc123024209340b3802f02ee1ee404d83c907960e8c435843a84af054405e8fed22be03142f785950b2215ac83f808f004a260c30289c323b21d6c34e92ef09ee21ac77282571e8e3d042368f3884af2bcc1698ad6818b16444b7945d20fe023c4c186050eb60e0202ac23104323fb410f949f25a6517407980199b7a3e747c88f63224637e2007c2332226003c2b5852f1232003c2b59113046614bc11d80190b22003c2b58abd222608cc29792d300ce007c00e8013038608c48af821f0bde07541d180c507be1ee446584a30e02015422f83bf082d03160a893b507f2001414687fb0596119c23c88af06f203144bd84170945031675d8de504223cf200cc00f0ad6444c119852f1232003c2b59113046614bc11d800f238217542c8949f0ad62af40a98195222608cc29781c302a2332c00c8399242e21e406283df00920fe43dc804902ce0494198825304ad059e090824d005e23640bb40c5873217bc2c8907f011e00944c1860523b2270c1ef8b4f209e1d6c14083171db63bd478088f513fd00662f7800f0ad6332c8e085d50b22527c55e8153032a444c119852f038605441d18019018a0f7c068c56b13aa0f8484940c584664ed41fc85e7018a0b440918121049a0a0401781772136026c1e485a512ad031620684110cb21af41c04019838641fc04780b70812260c42e860523b212fc9ff400f82a202f4118800f0026007400f812d00f2034429b907f00d2133411d8399072216442f785ed0b2a50b4a31822d0d9e006470a91650c2a194c0fe88a125de2f645c6942305a60d9200cd463285a02f4119856502ee1ba437b942306ca0b2c45f887103c640ca007c151046202f411986f10d6e165411d9131036e0324095800f0092) (ReplayFast.packedGroup 6 0xdec2b4889d0172434411680cb1106225c4a281ed075a1a9425d874f05be253c3cb8263289e48fc38184d506ca1eac4538393042e2e245118bc5179206cc2d8834e842f13f410b87730eee1dd43f787590f9e1e941ff834d173e2e9450c864309264ea40bd439395ae2b7c4f88af115ea06cc2d7834f869e1b64a0643658d862bbc60b8bc3147e16cc5d083211dfd0cfea04824524e10bee09585b4818b01fc06242f9843200b419f80cd0c5103b615a865723b1031600781b700060eac1d4863f008e4cd407682dd05ae29dc17d813f0516048414386fb12fe05742038373005e2014366801107220e4c38e8231018a088c17c849d119a0d94128937a86cb0aeca0c8a950efe3f3a062c0c50cd20f7c12a42fb8756011c1d481b7248605348e59119025a224c11883650896023448f40ed8c7e0bec0ae83ab266a011c1d481b7046203b4834868f248610f442586eb0ada27ea17dc3ab0c7e011c0db823101da1a3c0a69119025e0bea31fc1b712e90f2e77983dd1dfd0dde3428bcf0c790bee10c802d05be0cc419d83cb0cfe162438883770c7e1a2c17d892f03fa261a232c465117d0f2e19d83cb0b1218fa4daca9f23e20e5a47fd4431e0d1b0e361871c816b114c05a4693a76a175c0f28692910723fc441495fa7362c1c55f4905920a256e57a8ad715da244c4f8494594ae439a41cc1c300ce00ba273cb0509ce27ca3bfc9030efd0bee1a882fa8c13084c6d042cd90723b9a161c2cd05862b0a0d5c5270355140e141895a85eb089c4af4095812a0bd490c894487b741ec304416982d20f6a0bad1ab036605d21edc3db0a051e663cc833a89c32edc5c384e11779222e1d9841115c11ca6565831113dd15462a887288993043c264430f861e0c52264c0970992222a30fc66527a50f2e11883cb06a115262a4861e931315242a38f52930708cc4bf4981a47e44ac10486a109951826304817692eb03d4064823091ef0fe447b8b7886cb000c1d48a7706c9187e32f861e910b2b844428b00860f3b441838ef490eb068c08980ce899b134c26688748c47270c3114859a39225d21f7c75b23a50f3e110893c879b17bc4224347868e21641e783cd055603321d7c3af07dd19a6a258669041e50e21f7c3ef1c1d20069fc92288f8b485c3e243db90020f6a462c3891285096612c88c48fe315dc11a4559846615623bfca5914aa2784531818b14c11be604480d6893b1bdc3cb43238df212743f8418586462a9a00dc01b0efe061226fc24724f21cda26ec4df144e294426e8a4a92fb271c2198be492ef25c44bb8512911b22341d142519462094249bcfd31f8e11d473b492b832a068c454814e91c72d0414c48db83ca3cca0f4cee31b5207a47994839907236ba41ec22d11b622522d1c4a7148d078686691d903c10be60e282f883ff4a2449b40cd819a07fa09ac135107908ae2d1822a90cf071c4714345868a24aa22ac52b08a91d5e0d88756882f1bd420b42f9812a0be2318cb5b28ad13661fb886684a3136451f415f84a2057a1c6c631138d05ce1c6894082e31c640b981711b951f6649f8396861f0c9c15b830f1419060e0c187d88e33399c7bc816f1be90e9638c83a4912f225c2ef4315856e2c6c18a8ab292f3027c55a48e581462622115c22b2745194e1148236841b378c75c820d1de904de2998653026d09ce4bc827311ca392a139c27304e2396a4bccedb1dda09dc724487d80fa21f237cc6e50df125de7718f3704e63bd24b8d01f1f26198c332902c837706ec7c349699f4a3e6c32f8fa089bf4f9c26f4515884e10a4373851492af436c8be822c924b249479f84691cb5254e2538bca8e3329dca15443188622eec4da843517b9034e834924f01a510de38c9078886310c421b8433180510c64ef84311381248623484811f9900e672880391bc5060e49081828ffb194488e46078ffa0b7a24ec6070939253615382ed06dd2506067842c84b30d1412c493f805e033c4bb49378bb64aec263492385ba413a28ac1950a291e563ca920e89bf2f6c26f8c36924305c40b98dcc88e311c445f406980d200ba48ccc19149e139c61d48b1916230ba488d0cd0d1e25c409244d788ba07c414b42c989ae0b223fec93f0b85034e214842701a651123bec7fd0ef921de43b8efc901f212440748779df2197c780430784d639420c6c18d146e2484183418d9242063451b47fd928226fc21889d88dbf1b7c54440cf819e1ff22e1c5c305bd1196232847d1e7d11c679c84711e8d09b61368ef488d712cc186430b97062ec41858a4e85430a8415e43139bb6038477a41f18dee44e20e7c1f1039e0c4c24188768627073c2358ffc85930c4c16448e99622424c16f48d98262128437288d889cb4a149ff84e483e330440f8900108ca40e2272c2fd05f6181c9c344d78592135c2728a4a89b3294426c8a4a8dab1b545e148d98dda1bd42ac463f8c7e0974095814c919736d47a881e71d5922ae77992971d61228e01d8de284db09b479b48a1949a264421a8a348df31bb437a86f90ab1220e9168a770bbd21de2368ff090e722ac93a48719df6392c0b78dda90833bd479b82771ca10b3e8b88a770741059e0b382ce907307a47a447378d3a134a38ac53504610c8e27389e685670c8c15947019366027c513432d8cc61994720432386462ecc1968a1a8647)) (q (ReplayFast.packedGroup 6 0x2c0a39dc67b0aaa0e64905873b051202e605c88ad8bda22d239dd1ff081e19ec991873b228622d414588ad02e922d605c88b18e260812456d20f07bd1cee39d83f885570ba415546c78dd218ea0b8c6db02e20cfa2a1c6cd0a861b1a108cdc9042239120d9c33f036606c44cc48a791323b8a0f2c1e51bb1226646d8ea083cb37ac0f28dd29127262c5108435145108ce11988ee84c308cc13043cd84660f32446c23311e1221611988c888e308cc238436584660d9232cc2330cb10ffe11983fe8a6f08cc29b430984660c2224bc233092d0aae11982aa812b08cc04a42eb84660baa1e4c233079101e6119807885eb08cc17a488384662532311c2330c4507c611981f089af08cc26b487584662362437c233122121ae1198a80852708cc14941938466064a2a0c2330a8111ce119847290a308cc4bd41a584660692084c2330211211611988448d6b08cc35a484d8466258a322c2330c89212e11988e0802308cc00846c984661b22423c23310d5209611988468eab08cc3aa46ff84661bfa37dc2330df51bde11986f68dd308cc374468f84661a3a344c2330d11184e11986128c0b08cc30245838466160a085c2330215141e1198506897708cc25d4449846611221bfc23306fd0df6119837c820308cc080436f84660dba0d6c2330359208611093e0901f089ca33480d846625823e7c2850f051f063af84f689071214241464f8d16126a100c20123ed14160208782862f193c16d91a30489031618b833f0a0a03123d5c6b314e5199e11986668f2f1bb44ae477f850e16bc3bf814505be249c456477f84660a1c1848244886f08cc32c86b487170e2c21b477b88fa11fc72d45038a060cda3bbd22d046108ae9168a930455081e2e9922d13f9076e1198ccb043e00740ed8206840b08cc10244838906396a3bac5550f7113fe11391c084cb09941388e4683a74b540e943d388020f4a09bc1c30aee175409b84fe841f39641078e448e331c6478843e9819e10a2055c3e9015513e625984f88aa300f424485508ee7147c2bf4625890200d431245fb8bca03842fd40ab8426166c04290ff104a02aa0f3c1e716511d9627b840e8ea306cc50545878d96161c346848520811d3ea3581ea8aa31544997473ba2562a4c54889488e6b0384019873b0e8601bc00588208e5301fc845471d8ed21e042fb81f68e333acc1078eee8de3394401a8da88c1336443048db2849b14cc12681de8db34afc2bf463f880e02da1e9c3d30f72005400b88508867221400184328c4b03ec2fb862488ab11541ee8f3284ef03f413b91812139182e08882a30c16213222ad01107ba3c9a013c02708a905ce29c81728ad3009c2b4446586ba18fa0ccc23308c900862a7891a802700840094193832606622ecc2331131096637a825880bf017c4e740cd8bb20332280c5010ef511ce2a9847282bf05740af46d78ae6203a351c6a30675142e0ae850a8a83155c51d4455803a22d20b9c54108a9004e0098172834708cc5924199834606620d2c55303491b0e0bb83bf0ab5121e024906088db3cec2368e5b08de3cfa236c46d090e394a0b8c1710e3237ec0b68e6c89cf139c57746a58e2e23b22d0c6f10da90f361e685a08cff1f6c21c46698aaa4252333c4bb001d195e3a885c08c8f131c007418383060cfa15cc1a3057225b231fc1c1254916f611d82310baa08b21f3c3e7160916d63e2845c8b67165412245b197362c84122443395c226742198ae68b5f08841184427a1560214932422b884e08ac21445a79eb23ba22b6c2730a2509860ef853304c115a60bb868b0199076e37686e500ee076a12cc6e5054e09622a2c70d05a648a210dc15d0c5e086a29bd12117362032298c07f016d14a638b91c289fb06841f082d306c112be012801503f6225224ec2d72281126e03f8234824f03840934471807e4de483f80890d1111960a2813f1649112e908863b070617fc0bf443d8dca233a170c15d05c10ffe35f86b90dd21d921c9c70d0ccd061e29885292422235a0bcc895046903760c380dd02f10d960cc81ac869f282433286631ea105d60ba833e866742f491f921a8613000c2ed86750a8a0c24199434d94ee225a19fc9f3067e46f44fa433f8bc2091218ac83125210c3e44683aa840f081c1b742e18f0e242a15bd01d204106160c28a9485570dbc153886e854b0a043c1424580fe08ea02bc05701ad085e0ce887483b70aac0ed42078b4e081a0dbc10d057905d60ba8dcf0f8105d673b8e0b02de3f3a0a6c4070d9904b636b93bc824f179424d4095854a02540d640f5896a0f9418640c9856e0c3c3948314818b49ec56e40b98e9e483203fc23300fe08c40db800f018a032407a809d043200b400180b902020b84022813f12460a2c14389830e6a1bec3a784af02ae00bc29b81770aaa0e8c1c89139025a1eac323858f09da1c0c26a812712b6241477f814d15a629042d88a42829b245c5d141278aaa049a096c231036e003c06480f501720b8406280030202248c3a78219005a011409f86fb005e14dc25781770aaa0e8c1c891390e6a055c1458115013a049c60b8aef174228fc1908174824f119423840cb91623be205cc231043200b406281b7029a02e42aa833e8173000c0628231036e003c10c802d019203d40a682450b7a04bc096812724860afc04e85790746) (q (ReplayFast.packedGroup 6 0x4dc16b807b03722da413f827d114a3bc47808c191816197c2468fca83df01ec0ae8163049e1c5411941d980f605240ec822504661acc13041b982ba21cc08886c9005d04de39d81471c9605041cd839f026e155c337863910f64c8c0dc858110220aec7788ec91dee11a41f1848d0fd215f46068e990056123a0dcc1370aae0e6c0a0887b070a3be209bc14707360e7c43b8513101616d44528c1880ab1cec0dc839b073e4a640e691a3241e01542ab863b0c721804247813703f1015648e851307be01520dcc39f03722e6c61892988373010c1cf839b03de155c03d807f02ba12a42769151242a46f40dc82390dce238c17d892b112a1b1609e843689db3bd406381f906921d1a0fcc0c7039a483c0fc44a980860e7c1cd81ef0aae01ec407824d0c6a123c94c43e980fe228489b838c83df01ec03f815d123a1a1414c82d50762050c09e88850df60fa44cf8ae914c212a447580c7014602b41268ae5226a0f7c2078ef709da07ba2b6c91d0d0a15b231ec3bb12850b56090810513d9078e7258edb04ce3b22039c2830c02035c31e400783c6198c14e82d50f1e1e443c08739000e01ca359c07b00fa058a34bc1470751028e05080a3067d1a2e1ef83c90146117a339c0e711ca0cfa329c17d1435193e55e917e8c8f0e6c916849a824f00cc2a3812688e715ac0e18473115908461088e588c67120445b44cb85b2132a313c36f05da1bfa20acf2b082a3c7a1e5c3cb11ea22aa2f5c53d0ffd16ae1b08c070dbd15de481934487cf0f9c577456780fe0e7c023908b27a24b4c007808905ae527c2de452d8c2e4102252cfc30d5a3efa230c655211622521b1ced11e0e3cdc1b18e508893103471280e688330e7c007425f8736003a099c2e921ee2a6c29c825f270a005c099884b2115096e12d84fa881719cc34086270c5a1a2a1fdc03b006e36421fbd0270d5e40a2073c3f701ce28942058449081619744f2863314520fec0738a250c86299c42187a9142a0fec29684188893129c51143fb942a0fec205441980fe262a073c40b01ce2852205c40b1455039e51391bd01ce0fee16989e481cf106499e806b00fe262c1fd80e714411066073807f131628a415f852d0f4a20ac51088930bd62792205c75f144d0fee0da80c107f603a4871840b0da61d1451587d1240210aa1fdc41301b2224c1fbd1bd144d0fb60c8841887932f0c4a98bd887130224344438380921f3a085c10b08c10d3672a84891e8d0cce00185db127d0c8e29c832285270fdc1f68f3084bb1a9c172425ba32213da129c8b10c7108de36d85170417023491141878416054448a8705030e159c38982930aa6057403e807b005e086e2b48230830f1c140c3420b841610f45aa84c30d660fea105c21b0e0a05742a9862b030e47fc1ff8567050a459432d815d001e1bb41ce807b02862da41d88707173a0d920c3c71302ba1d6c1b741758dba05d206bc07f047608c406b82830662094c96481870baa1a04158807d1129061e300828304b6082c90683aa81af0a0c0e386c50d82082c0c3825b0c024e1435d934f07060a0c93482e90c02097400f8025066642f49a7863b00fe035c1e4849f0712465428784a508120b243be8f3081af01fc06b91010b79082e31686bb0c02071c10584490ce21814327420b8c5a18040e3807f0dc2180414186c104b601fc105825d003e1b1419986470d020e845b690f308220d3411b420b8c5a1b0435d8601038e1a5c105896a84b701fc12d43839096191a161c601050618ea12dc64705061b1430081c70aae0b0c12f825b180a005c012863b20ca194c20742c38aae180414181c7058615dc2ab8c310c750b0e3008283270a1b143b88111211a007c012801705d2155c36086bb038e20ec340863b058641941c1864d0b560eec5b29299075120ee3008557038e25aa3b8c601050609742ab86c10d76071c3b885770be21a5c10247718c02155c0e3896b0d8a1804141825d0aae1b0435d81c70d2e061c3ee464784761dc432a92d30d821aec46e86010506097417481c70aa617b430288830c8e04323b8c6010506195412f407780ee3f82329c6c10d761a5c3b8883a81af08a406b86528407088410140d78ba6035a412c2b10ae6077c00f882491b31d7411a48cf8006176c2bb47f1a0ca005c957475d843200b434546e18d161fc2221c2450b2a110a365c13f027a003a29ec53d0eb91a3629e86e08d031b0435d836e8b0f010c83242c388920812160c8670d01059e0b38587062e0b0c52c82c114a9161e5298ab302ce0b1c18b8aae89071a34365858709063a3a466d38d0675232603f899c917f2a1c85441778aa61ba40bb41ff81e207fa45ad301044e12ea456c8b50c7122967258921126d15160da854490d7229477c4751836a4dda39dc07f0d7f46f411d46b9910a0602304c643181506ce017845311a1017633d855526460e641cf857924161cec26a86c509e2100435c86bf02ba184c4358003180e22b4315872f0516156c1b78641036623f43a88991146a182407088eb2232017450747518366301c001875117fe4494475832117611d46145862b180e000c991860f057e19ac4d8809f223201745cc8a0f11d519ae3868a3d0ea106ce0f6828b0c564c8c30781b307be44645b4805d08822bf45678a0f239e2d1c9d641b380060afc0d98ad90cd6) (ReplayFast.packedGroup 6 0xcca02ec05d0489006e00d8a3e80bb017403f85db0b2d01762d2862b00fe176c397827f0512154c2c591bd031e19cc050806306ca0abc02e87b6814301fc8de85790c1e154c15f867b0b4a0a24145862b0bb6063c2c582d70a0e196c0db86731362028427a805d1742283c435405da4fa0172050c4d50bb613c41c983e114362e345cc8b75014203040ac8a0f0ead06de28386410ce613548de807f0bb606dc278839306160dac460837c861706845278bd913b60c2c0be882f0c210e4e1e288c4836f190426a91bd00fe06dc0da837d0d321e9c1c9830b1df11a66185834a87271d643ce8c19149e2e0c61a917508d24eb21bec393106a282a0dbc9db06d6264204bcb9d0cb20df404b81b68d0706d44ce45a58cf6162c03f85db242210a22cbc67b09b7154c12386f30852165a107c20f1c950cce1998a4f05a6279a199d15309b625420cbc19717410ac62d285ef0c0a0ac41994673a3fe141a197d20b016d0abe19782ae89870cbc261466f8e76305a335c2890d020cd2325c8832179129e0a280788193129c064462f831a01520e0c1c11da1168e3bd8bea8b43058c18045658d6608ca214c5ef08510bc637f91e3004a0bc42de44ed8b2a1852257c5d504610e5e03f86bf17850d46a458230825704ac08942058bda081219ccad715e60b4c52e42f98b6a063a0fcc011084a0e5a086c417021a2daa0cbcc1905a62a520a5c27d0f05047e4469222819301fc22f81f917d9006e2d18a4e8013003c03e80090b2a4a640074009801e0c5c4b2807b0036176c8908b9b0d0a1ba444a822d004a06744958ad124464d7c18180c9001208ea064c00f253203248de80c7032d006e8b88536801301ec03e83170b2a17a48d185d50a6e192c2e68397003600240ca8143045a052c31789308013085435a814f023e0674110800906a1006e17c80cd095e006c19c40ed81da494a058c143027a010403f86fb01610e2e34284e882e70dd40b9915885e70e2c34f42a38ce613b42b2422f844e08bc4fb8351066208ec17985ef06120bd416f422f854608bc45a912c84df0a8c11788b484d34d94771426784de09a41334435886a1682316d1bf270246e2311d11d16d20e640e645c7808e12749bc8302833301fc0cc41c784fa041412c81c6894b12947e242a1821a0a821f3c97109d10f6e136838483b318e40ec83e71fad0cce29c8b6b10890abe00180b70b8e2d7434d91d516aa1c4c00185db080a123c30983db046207f4157431d863a0c6c19f420389b2148c43141e78ba60cca0c4c6e5104904e63718796806f04e40c44027806e079a00ac015004d05ce32881728123024410145d98aae19ba009c01f002508ae001822a8327180c0c945b580fe176a2d8c84f0d85071e0e3862283c31bd40f0454b8d0a25da01ac0350e15137e2a58726816b058405a43479fce0d1a1ffc7c909bd0f6e2a983fe81bb06c406e40ed825e03b21b2c15d07b50bb6301836484eb0cec19b82ed052909a613482751c8d169e14a8a6d148a099e72d8ed904ce09ba2c0c1c30a66077c29c8601163d093631c824d0c6915b62d38eea879f01fc2ed86b300fa0f3c181456592f2268a276c673014602944cb44e98e762a92254c6b3222511168de800f088a097c254839f039a483c1e48f2e888b46f422244e381325332222c25f08890b463d582d0888b000c20c834987522a241cd84a90692073490783c90952010c1cd81cd0bb63b94222880f09fa29cc168923712810d263be839b069112a620c84a9008624ca254c685231e054224ec08d27a10ab61568f3481e303c405b444d9dca11fc724443589d2138c36a40778d761b0442682f500ed10c6461834a80371c4435d862d0035063e2c5818e885b26ec77244298bda05da1fdc8a31e0d0fa62fa8467091a11321f1c3fb1b4600cc6ee43cb910a0ec21bbc5270a66192c1bb439582d20cec02a436b8c8207342bc866a856f159415b42fba3820e52147d241012e06b20d2c36f22420694341426192fa2f0a115c5d50ba64e6210bcae30006266a0ecc95f26b9057e1fe80e6826f0a8c0ec405580fe085c1b9815f0bb20e7c09b82170aae1a1448e8373073601fc02a83f911fa08ac0d091bd0861015609b8054849f1e6c1fc4217849e376c0af904b1dfe085c02187b907ae0e6c03f914f1dea23d41e585e51975093e77a809d042e3be409b839b00fe0e7c021805507f21b6c1158665047607348d1824f151e23d41bc918b1549093e4fb80c6842f0e7c77e41b988ce0f8a0afce4b026e0e6c03f839f008605740dc82fb0aae4194127920b1dea057c2788379042e098477b828f0c0218ec77c8469071a1c14247428f873e010c0af813705f6155c84a81b920ca093c27882611dee392c905828f03c62ce423486dd00a909862ab866f27fe0a3a0afc39f073604dc17d81b90aae093c130914302bd085e4a184290bfe180410b426180860e7c09b81b905f609841cd8e4b1dea41942ab824f241647fc1f48557049e41940ae866f051e4ffc22e869923f64eaa17dc2990ad909862ab836b049f238c31c41b9873e04dc2d8415f95a210b209bc137048a0e7c30a41378e7601ec0dc8137073e010c0a382970aae09140af849d101e123c123415f8462051c14b85d5091e49e431a86f3107a474c0af86c9041107e621a8c2683733be41cf839b0086))))) (q (q (q (ReplayFast.packedGroup 6 0x19940068f2d007211ec17484811e620f5c79b863f07a62c74a2f846b1e4100e602d8f2f073e3ccc771866500fe0e6c0568e511e2e157c0068f2d096239443fc87f50ea620cc22e8ed101f64a4408e8f370072195495740a980b60e6c0568f2f073e3ccc78b855f1ca23bd40548ee30cca02ac796800d891a11a489387f30ff21c843a9800d068102ae3a58f2f1e66152c11c88df0e2214da054c05b0736010c056839f1e663c5c2af8359026e05241198f351da205942a3859d01f60b8c3b085bf0be6042c79640a79e0e08c401a8095073e0e6c78b8e51114e3a8479780a701523b444448f2d01560b7414b85570bfe49e43ae848f048902ae1cf8f3307363c5c7978ea11da2222479682390a520912054cf2f073602541cf8f171ca202a41cd8f171e5e39443e280ab0cba0b6c85e8f2d110e11a444d40ab9e66092c11c85130aae1804796857d0eba18dc246848f167d02a602182d704fe3cdc3198f2d03de49d2053cf0707363c5c72880430292029c768827b0155029e783839f1e660e6c78b8f350a8e157c72888891e5a088c12285e10a520b7c1448f370cbe1b649484095873e0e6c78b8e510086086401682630152229c7508f2f012a05240558ed1272a22240538f2c815702ac796811121ba42f429a82ea815718cc443848d08d23cdc3df855705861fdc32e84ac812b02a472880430736210418385570c021d7478b8ea104c60524055853527e2025444a40ab9dea3cd410c80f7022204247968221110e11a475c82ad0f8616743a9876f20de07cc188811a8153394410c802d01523bd41838271026e3b8a054c219005a02a43248137272902a62ab806d00e614ea040c88d267d01b610c802d101e089402d8233121e1acc33540538aae0932026c8cd005d00d60a882311e0e013401a8f2d00a601b472886f1048a17542f7830901ea192c86e406d809a018c79b8e5100da1204797406d806a3cb40298ef5159a13946d4804d006a3cb40298f3500c63cdc77a86af1082153403682531e5d01b608882f704b218141224053806a3cb402680631e6e3cd472886f10ace378c0298ef511fa02ac79083d30305014e13d8ed101f6070403185671bc6098c79a8f370a9a36a410c83991e2e0d6402982051d7227dc750856301021d3442b8f2e806b01340318f371b523cd472886f1043211041ae80fd08ea02a41cc8f1700a601b401a827b0ace07047688de3040a3ae44fb8ea10fd23cba036cf371b5209a477a40359b52018c79b803500da03d201acf350a9a197401a40f59da2018c79b82df0536217c797406d80c601b479b40a9809a018c79b8e5104c64e54420806d84de3a841cc8f2f0c663c5a026cda90de20864a158f33043e089c75c80f9009a02a4796806d00fe0b22054c263043200b44489395060e029e46f840b0bb101b679a806d010743641d4406da72a49f4798933501ea3c82026ceb9037e3cd47288de328be02a40fa80830eda1fac3a081191e5a0d7407e872b009a01b402980a71e2e045c0b688b321b23bd4768939500ee13e4227411984c622449ca83070fe2237c2ec864d0d0103e6a15821f1d7206fc6d48f351ca21bc410c807f05920bbc6f181f501061db488880f91e5a05ac08c80fb0c163b4208cc74122220464395416ba8560d641ad8f171e4243641e98ed111662b0208ccde300da046465c88b307a63c8207cd11106ba03f4395800d08d23cba054cde303ea1da440e876d0e82020c0df854719b20f5c85380a924c615ec06f806d01b605ac0b788b308023c841ad830d0e5a1cac34880f901fa17ac25c42ef9d723cd47998547016e0f5c2018f21105a1da440e930921550ba624090748593089c10f82ad28be011c11d937923a6123c4c242af8b0609ec17482f10555020607d85f701021c7a148c0030ace08ba13bc5ed0bde189a134ce511e5a09dc79742539ca2189476840ed81da229a125cf371082497a11cc5130bb2197c79b42239e0e0a6c16d82d720fa176479b420985fe063a0e2c1c523061594104420581062cdc0fa4159813a517c47e8da9048a08c40a385af000608cc1778ab1225641a410288dd073e017436787b702b20e5a102c713066d06de0db83f507e63e8a0dbcdff07e237ea0d2c77b1c9a1204789418f866a18ba096c12d06a5062603f85db01aa10dc2ef41878d0a25c4134851282ef481422e829082b32fac2d18fef090239ea05cd4511dd902d62d4842e81430ab495b88fc80c7018c02e841880c70284031807f00ba02d40ac80b9024205dc0c3823a82ef01fc2ed862b00ba154c2b591630176216410f800f0ab601ec1e540b9814202e405a415980c60a3405a86c10d76184c0508205134d02d6050807f0bb6136a050c05d0b1a165433b867100fe08d400482230349018e2d9805d02a201f41ce839f00f62b4403f85db0aa6136c90a8063014209142f785ed0b1644143ad86e902ee094c5bb8605043600bc845824b0d9e1edc5b5839714e602d4164844d09ea3e0a050c05d02a201ec1cf839d00c601fc568855301424efc1168238814301740a8807b073e0e740318ad10bda27aa031c07f0bb6136c90a805d02a2154c2b59163293e13fc2398ccb015a16041038429017614fc283855b0312509403180a108220f0c99f40a1816e4ed427e945e80c70f7c7728f2f06723d0427e8ad90b62) (ReplayFast.packedGroup 6 0x29c0e88ea0820f1754247809b01f6517c07f8a5f074a50ac0ea81d71906222c56c82bf1606000c4ce81b514161e8441b8b0523a61354577861709de3cdc5678b1505f903fe1b3800914bd03ee2ca852881f3000c6f18995013e279a07acde328be27dc453904302b103be543934a81db003c2ba83812281037e182818d02720bfa06dc1e304ca39241358ec6818711f425840bda19a4462055c07f028a21ba054c9251211025e0d2834d1e15025630d8396810b1984274408393ce240453f407188b611b2028c66309d100060008007117900b6083838f2269000679a8f070012001c01a8de300f201242ab83791e42000401980950a8e15e403583a9006a01e4024855706f2463c1eb88fd1dea0e0c0418ed100a201c406f802c80e302142cd85bb084e207419583190f0241dc03983b71e5a12cc92a4051810a00cc65c873d0e7e41dc39983b700e212cc0289255009f2174750402d9da20214019918f07ae013c940873d20ee00b41db84b3096e4954796404f9da21aac354918f07ae0cac18c8325009e1f343c480731e5a49545488aca80e703fc0d3404f8bc63364042859b0a8e0edc62584b3083649543e98f2d0d1a15742df402d81b63364042803320ee0edc62584b3083649543eb8f2d0a7a013c2324001800200b40398054800302542bc86a70092155c8c7927d07060de41eb80971e2e0ea402a88fd015202ac79081c100023b42055c557240a10ac93c40a9828e416a000cde30b36157c1ac85471e5e3cb424685f90b7e201c40483190e7a1eec0009280812f0e6c6d44095815202ac04a809707323ecc357900a812f025c7e040aba0560e6480440a99e6a020c04a802d00aa0e7c04bc6af205902560318f3281070dec03583a900c601e677a80738d5e3cda033c2ad229e23f2006c6b107ed001e7838009001a001a02fc05b00ce0ea2006cf2f001a1974039805f051a480c24387fc80bf45dc0248079090e04945b48103073225c402f837e80f319740e18049050e25c42aa83990eea2da43ca920f0a72452c1df89f7021901ce0068073050e0a344b8856b073e193c1a1407380920a94006865d024a040c039839922fa01e4041897106fe108406940838c721b042a04079a2fa433444e842506fe0782039c049054a01cc006865d00f2054c2c782ba80f3197403c9163237a0d0a03cc3a9028e25c2039c5550aae1a5c0c3400d809200340398287090e051409290cd00f213a404182db293e0ea2041c5751752436c7f04073801a13a40398557051a463c24380630752070c0778b1122fa0bcc2c4892c80e71a144f188e70ccd003602d8147001a0e7c27486850a6e050c2ab80730dca01e41bb82b8801b051c146839f0715001e0048f071e5e3a84006800701060a1c04a4083810600344c48561037a121c04b865f1e5a3cd41ae84670bea223c59d88170b36209c7908c890a923cc42d68401072d029e0ac8d92812f003479b40958d0a0f9a041c0071e6501b614080490f0500d603f863e801b001c01a800d075100d6146855710ca121c01a81471dc500360248007051a155c4328487006a3b8c03f81450bb6003201ac2bf1d423b44796829d0b0a097c78b40318a8e3cd2006c125219a01e40128103001a2c44352823a801b2c540d5863b08961b040fc86e8800f00341318287051a0a042b38f2f073e00c46d48ee31d42001c7684031873e3e546e28f5f1db21f2c14e83992016074c859400d8832003433a801980fe176c00c400d80fe121c2aa85db0032020c04a40099e0e003400480310aaa00d4143848700da02f400c8675010601fc04ac095050e006425d8a850f0e0cd204ac05d0dde17b430688d8810719d433e8287020a01fc13b8627046a08a4143837f05b64f7a00cc28700ba155402482df00fe020c0828259003209dc9df817881070a1c09f81450092170c30386ed0dea025c19d910b06f201e42d782a080db00c4004856b050e012402f81450d1d00e602f868e806b00347838035090e00c40048f2f00ba012401c843d242a44743c182e107b500e601a81691de900d601880091dea017413e8035048a46f448a887f170900d677a86cd0b1e2e1454882511e6100c60188147001100c6a158031249e0ea2018c009285608940188ef5050e129a018c0092856020c004942b060a00d405e804900620a2c8c784870752212492781dd00ce15d486d87d9028a040201ac19911f900c67998f37060a09b4a1589891e6a3b4447c86af13ee3ae42ce871d103a20c42dc857d0c41002620c80bd009207a4453839b00b601fc0a180ad006a015401880390aae463c3e7858101da416c112821f0d121ad40458885041a00243b5863524160f7a01cc05b028604f403f880f039201ac342897105aa250401786590df60834574833f133e06c487187450ef2030c55682250d1212a45084035883207a44538143006a067402f82250c8a15cc07692310a0900d620c81e90092229c02d8143073602f4344810102ca227c0f488a700b602b40a1828d050225c43aa8f2f1e5a3c5c76881b91e6d00c60bb8486805b370c0188dbe801b08c410c802d1e0e00d41cd839f1ca23c5c79983590abe0254053821f044a3ae479780a9001a04dc0368f351da223e479b8c9d0629003610c821f1d72016c1cd8043015a3cbc03f839f1e663c5c2af8e511dc6)) (q (ReplayFast.packedGroup 6 0x13c77e85e51e021b3423c86ad0cde462c60d403d9df20dcc2ab803d1e01013e1cc804f1df619a477a8ef11df201546d08ddb0626014420083d3049e4a1c77b8e4b01fa018c78087350fda0fa2028c0331de23bcc47a83570f7a42442f08e9906be5182027cef900aa3684027831300a2135430784790d5a1b344e488051835013e9398ef91dea0e6420188f5009e01460318f00809f100c26a860f08f21ab40a68c1b0a2a2fa2026c09d1df621c40af403d88f20e5a018c117072d009e2ed803f21161682010c47f072d00361eb80030ba603bc882839b0bb900263898852800f24a41cb400180023ccc05380070006018c01882ad00ce0234420802106ce06a42b38009080e05340068a6e8043001c001803100ce00f437880a700c621042f08f0700423cd479b8ef51ca21abc24480270aa2148c2fa852f1e5a2aac47f4021800e00c4156804f044200f403180210006019c2f785ed03b6166405a804c809f00f4003803100c6000c03382ad01422a4c2cc804d91fe251478386f10bc20db43d8909f1e6a01e42db403d814e01640104031814e008402c8021014e0664118806300061bc479b8e5100620a442b58f07128a122496980b703be320c1eb829b06e21eb43c088811da100c60108231006217b411680a70332472a018c021014e17bc2f68063000616bc157849d1e0e0084053819901d23cda013c03d1e6100860008f3300423b8c0318f371e5e16540284021800e009c03180310ad60084a2f8f371dc600240018abd016e0f5c0268e51212e1ecc3fb80631e6e3cbc33180c2809b068c0a1800e8063001c010945f0006003c01f937900620e2483f40318042000c56885bc8043000c007820b014d001e003802700c6000c2ed80210062009c2f7850f160900c601380631e623cd43568f36801b0034252400789aa001a013c0011e6500863ad90ae800f001c3898003046223740268063065e02740018ad914be26743418595122a2c0c18282d3004e4fda003c231000e00848de8a5f05a60b1c5818317158d00868de8ad8800f001c0108ad90bde4542010c04d013a000c010873b133a1a0c1a580278f4e433c19f4021800e17bc8a882b2800f013404e80010006409429491c301361c0c5818ad914be2674169875101822b9c42a90688003029c00080211ca2000c23840018af200847288001000e0d9c1d540018af20084728819903d2009c00083d701f2463c78340018af20084728819903d2009c6d48f350062000c2f0804f010a00048a782ac8003146c2dd80010a3e23ca042c5790bc2208c40f87b50e4a4cdc28c8f070cba018431c404f804e3bd40108e511e6a00c42f08263050a3b440278eb9055a167495e881d103e1da43c087250a4207da027c003229d009e2bc80211ca2066477181cd1e6e171404240219e6a00c400185e1009e008431f8f07020e0f5c2028b0b1e421ec42cd909f05ca1a9c02c8da9004e3cdc35784471dea3b4413d833a80b3000c08f4021809e000c010863f1e0d0086079803f0af23b8c0278f350062474c00185e106ce041c1eb840516163c843d787b10e4a427c2cd80ff00420b9402d86a701d60ab49bc8059059d041e00180b681e715e477181e901e503fe2bc80fe804f3cd42bc80310bc2009c75084af091e08c410f8eb9257a24d415640ff9d42226420f404f8af23cc40278f07090a3cd41498003072e10241d5808f2445013e2bc8f3101fe155c02785ff119e08fa027cf311e6a000c16c8f2107ca166c1b3800901fe00c42f08f2d08de041c2db86a7117a042440992b3083e013c78b4109896a41dc3f2928325e23ae476882832599041e40e881f0fca1c942908b1881ff3cd401880030bc23cdc01e8f0705b203fc790403d9e6e045401e84d9040616741318841272a04cc75c40ff8d5a166c1f284d90b6e002440f87250a32197c79740f986ce3cd400188ff06aa0a4a079c2bf0af2073493f8106814f08c4026d1bd009a0d9c0048a5f009a0d9c00480f8809b013405380630d4e05541fd8f070bc203cca2f80ff07ae0db43d8909f0a363cd207fc5e701eb46f457040f3814e0134389800300c624542ea822101e61b3c07a8f070bb60e5c2d1877f001e010403d81430d8903d62c9840c81e71c4c110821f0b22162c07d85d50006176c9169079073a2ddc89585a9001e160c2618606809b46f40538063009a2bbc7838f2f08fa3cda026c04d014e17bc03185d50006517c47e8f370442003c3bf82af1e0e03a672884471da1013605385ef0b22162c03185d50006176c6f1806b01d203cca2f88fd02b2087c1108ee300f601f41548689009a0d8c2c1856881e73cbc053806302aa0fec783839d0bce0db43d8909f0f5a1c843b4922d0432378c079821f1e0e178479a8f171d4200844438f210cae3cb2079cf3503ea3ae2074c0fb09d24fe42f380fb014e13a41ce922d00d6018c0aa83fb1e0e08640018de306da1eb43b180e928be056479b821f1dc6198c7ae9235200d03a679b8a5b13262964797866301d1029e04d80f31bc6029c035815901fe3c1c0a38e511e5e11fc57740f39dc6175424781cd01f603d40b380f305ce0e040628ef481eb03ec79980f5020f13a43328f2e814f003c2ea848f013603ec10c8107043e50ac05380ff11fa13a45538a95162a185c79b40a7a856378c7838a5f1e66) (ReplayFast.packedGroup 6 0xc302823100c6442c21e887920d203541ce8399001e4464083890f0096225c2ef83c7097a07d40508113005d003603a80cf001a46f401d83ab0752472ca669335039a000406e838114ee011203ac0cf001a46f401d800f00ba472c88294cd0732096c15b848317860ee41288f40801b00ec068800d073a2b44882400d8076034411888791dca0354006839b039a174c03a91bd0b9a038c076911b05a1038e11880d501bb096c0ba40d180fa174c009823101aa08cc0ee8155018a3be2067c7770ba6033c03a80d1237a0e6c88d40d1819e46f42e685d3117e03444e883c881a30e6c3bb40cf8076472ca6691bd0b9a033c99a80d103be096c21a8de881a300ec8e594cd019e4cd42e691bd01de0f7c2e98a710802006c128809f1bd1033e2e691bd07be03bc01d91cb02a2174c1d5805d012e306c00d825b013e033c53886b71741033e29883b30791032e2f78582808b09546f3804501d101d6543933e80930374071404581c236b2020c1b7088900ee2e9801300821c6c389804909f600ec2e680cb008a1b8c21a91930a563bec5c2816305fe0c040828783049215c454980cf20f1012601d85cd00821c6c38980cb008a1b8c2e9801303ce040c090810505fe0634016403b80821c6c389803b01a2446a01dc5cd00821c6c38980cb008a174c27d89b90b9a010438d87130196011437185d300260ecc01d8033067a2e14142816305fd00ee020871b0e260ecc073843501961b945a4841300762e1441483972536073a01dc3b3000217847068fad1fae3f542f786d100760db403a91891dfa1ebc04f8f7909be1c943308772808b01140248123223610d427d863907661f9c19e8fd68197010438986e30ba6004c19d8337024206ac091828102c6033c27183028083174c2f880410196003c1ce877681970a1c3bf823103e6177a020c5d30be2004c36580cb001e01041ce81430462081c0c440cb81a21b2c8a885d30be2018c48a801300020514118835110f241a406a839910da04040d5816910a2446c1d780cb072d041e2e985f1020e1bdc2c18013046221e48348399073a0ef402581e70142446408941078b220be40f183bb04ad03fe5828aef15b22c0c30b9057119103e608380ff01f218b407e420b8c06181201cc56b007101965d98c3b00ca30aa102c71323860bea03fc1b50185019e03f8066840716d443e41f980fe171a013c07f004d037e2da80de83ef16d443441f580fe0aba0b9c5b502e507ce03f822e80d316d403441ef8b6a0f2a0f4c07f0691078e2da863c83c301fc32941df80fe1a2a0eec5b50d65075e03f82a283ab01fc2d541d380fe11820e8c5b50d71072603f8236838716d419141c180fe1be20d9c5b5036506fe03f8820837b16d428141b980fe13f20b1c5b502c506c603f85bc835716d41d8405780fe015a0d4c5b511ad069e03f8260834b16d426641a38b6a24e20d0c5b511a1067e2da8794819f16d406741878b6a21d20c1c07f0e0106062da873682ff16d40cf417d80fe26820bcc07f034105de03f836082db01fc969416b8b6a1f720b3c07f071905962da817e82bf01fc36f415d80fe0f820acc5b50ab105562da82a8829b16d446a41398b6a1ad209bc5b5117504ce2da893a824f16d4314412580fe05f208fc5b5030104762da9158823716d434e41198b6a059208ac5b50e4504362da870e817716d405d410b80fe2692017c5b5005d042603f89ac820f01fc4c640ff80fe272207ec07f138903e603f89ae81e701fc4d540ef80fe117a075c07f136503a603f899481b701fc4c740d980fe271a061c07f132102e603f89b0816f01fc4d440b580fe2772053c07f136d029603f89d2814701fc4eb40a18b6a0852046c289175d02167548063017236d203cc4eb07ea512a033c0a3014a2642030c0630399000e00185db07dd01660ad8b7c809f08c402c80510006013c2ed83ef0e2602dc2788407080a13cc32a84d50baa018c423836f20d216542c8800325a602742ed830f001e21d420b819903fa513c51f8c19174209045bf405980a216442c58003009e176c1f780b7080a19549698713007e082c2ad853904621754406889480a31c4c2cf404f8e26000c2ed83ef215e08c403191c2807b094427b937a806700cc6d0807b007a3bec77a8ef9005a3bbc23b83eb02ba3bfc20884090a9e131c1b480f70f661fdc25884ab0916013c1ce8ef1091a3bdc35c845d1c9608f4405805d01b5013e32e802d1dde153c1b487af0fb63bd477e8877074217943378439162e123c209824716a100f677d8ef51df200b4777847707d60e5a019c06b1df63be40168eef08ee3bfc1d580631e021ab4366858f183500b677f8055009e0ea40278efd005a376c02a8da11dea049c74c83f50bca0c4c01e80330a8e01442fd8ef30802085a028c7df28c100f60168ddb009e3bf402a8da11df60ff477a83a9062617940938e99087e1f8c3a188150fbe3ac2016c03500aa368477c804f1dfa3bd42f285471df60fc4016843f0fc220643848edb00a2155c0cc8e4b08f619bc0018058805b013c77e8ef50bca01541d480471df2057406c80351df60fc401e805120960164337847b08c6392c0168ef680b3412c7798ef91df601541d4804702ba474c8c5806100b200b477b84cb25e500b62ff802c80b3015488c84d104a1014677c8ef51df6))) (q (q (ReplayFast.packedGroup 6 0xd600791bd0026008c01a84450892040c0068001015e06e40bc870d00d603ac5dc80c1247610ca01ac00d0002008c0098b81015e00d2011c00d0045009e00980788047008c0134035a37a06e2015c101040500a6474830e804f00048de8432804700a4006802b004e0004009803500460f640bb40358056004c1fc82310b3e14a43898b150002004c1188529013605e402185d6805700d40068013005200ac1fc805d0ff600042ca82df237a0a1c108945d0902069a01ac00d002600a401583f9046217b42f78027068e16442c5811b0c0a0bd4153822d033a12448e5402b804e003a014c00d0b81009e0008013001a17040138595073e018ca2e87fb00524ed48de866302f100a60068001028e1cec0614027802600342e083f90002175c0138149046205048de859f01f621b4389817907a202340214027801a000400993b5237a05dc349802b164206e200fc0670305004e00f803f009e0034009871701f616542f881cd0ba2173c03d802923460704093888d046605240a0820303ba05840bf8983031e1f0420440138026007c013858b0b2201948de803f009e17b403185ef0e5200d41f682730532142c0718a6d031a147476d40358162007a009c02700ca013c00f80130b1600fc2f680630bde4cfc394808b016209d43cc8345066d009e00f8065004e46f402781cd23a64cfc044808b0162023c01f872900f601ac19d833703620e0418180ed015a0b3c1418367006a002c45c846d032d009e01d801f00f6013c8e9802701e24cfc062808f00aa102201dc01f0162007c032803f0e5246f402780b5007607244b78719041e11fc0cb403b809e007c03291bd23a602d41d0947300f6009c0e684d5010238543758b0314be2b64169803a8103007c1678065237a013c5c291bd013a031c16240658102007a023cc19152a2e8406c86090a89007e8de85310166011c2c58591001a013c1d180852232472c00f843b00ca10240fb808f263e4b744f54065880a020a00fc047237a02cc006804f00ca13dc25f80bd061e007c1059134817b013c8de80b3008e019427b84bf017a0e8a032c531008e0e8c059858b0b220034204808f029a019405ec4950c0901960b6830e808f14c40598567266a46f4023858b0b22013c203806504a204cc05e813680cb101c00780b300ba16542b391bd07320b7c90b804f00ca2ce42898b45070a14b2032c0b30ace46f4027831f080e003c05985950ace46f41cc82df242e15e415f804f020e037c0328c1a820f02cc007805d0ace013c19d8fd681bf18649cd8c1881a7297c61f8b04816702cc29840c98e7600340bb800081670f6400780b305ae013c8e980c901a6037c13d833703f20eaa06fd439005a23ea069c04f056503260278aa70192013c0c2800f01660b7427493f9152a0b5c04e8a7513ce29fc0c5891315a60aec5508157075645dc203933506e604da064c04f0aed02d620384fa816714c40429119009e474c1d58373008e4254394833b0602063401940858332003a02dc4e9030a3d3430b8aa680a7147406f40438ff6197ca2e404188aa14446f5400b9dba367c7758ee3001609140208043080e0e7c8de91d3009e3b9c12891fb267d010e020839f03fe010c222824480870fc41ee8f8924fa06ea020c043073e014c059805b088a01041fa881b0149016e1cd865d00a60e7c05981cd241e474c8de8ee50086100403d83730686006c02d8205049a0294042816f04a239240e881a080b746f400d80ef073e016a059c05307363b941cf873b019204c490b885b016604c41cd849f0946194437a921710b601ec08e81d10b522b4405a40c98cba191c06440b382be07a41fa81e480a73b940598053048a0e6c32e839f237a0734907834301de006c02dc1e5013e0f7a029c0d300b60e6c056865d073e161c029920b040a0326064816681673b941cf834e80173bac6cf800b1dc202cc122800d073e073493f84e9237a0e6c772817908020dcc60c920f00f603bc0838205049a246461d8fa509024e6c0f78e48820f293c0f2809f160502ce059840303fd02ce770800b873e166c1ee856d1dd2151c1cd83ad01663b7c2af867f0afe1f1c40983b50e42002c401410587560174a2741038e762e32080c093046503a62ca8d7681c7091406fd1bd164d03760de833a81ab046c2d840d184f60aaa067c1630401033629581c2817f01ac15f809716722e845778c19152a0c6c3a780be8187025c0d340b5845a126a03fc12500fe0782052c94b065a25ca042c9690c3e4114331903c8107060427b407580ea030c08580b5014a020c04240b58172042c061824301b1021605c810b0636030c092834b0f4e1d6404284d509e205ec03380ea810b02e4085831b018604941a587a30f161c4c2a1860f04f101d619d8075016a042c1948f010c3a036203ac60f067603340e48075175e145c36d83870109033602e86390cf2167a042c08501d1020e08b80d880eb02bc122402f87220594483802e80c3020c553404b801a00040bb8501223900ee00981cd241e004c8e981cd14ee426c09d84a127fe1f7c37e9285170a3b6a009d1bd0b22162c2f48419001e01f403d839d015a2da49079217033e1bd4030823103a60334101811f021e044446685a7128e0a5406f81710d2a0b2a006c01306a20032009c03b0ba6004c027848f0e26) (ReplayFast.packedGroup 6 0x5c00480030042001c02e91bd001a004c8a58011082213dc48a8287219a00a200bc00900060be40038021237a004c1e685070ec90046001800700420174004914b0c460dd40a291bd0b2a003436b8b6b00320b5c48a868f015613dc128822102d230240ec400980060be401085950b161644003801302360efc302840d06ea0e641cf8009027e004436b81a48023162c01085910006233c2f78009038e001c06a877f1522051400982f9077e10341cc840f02361814383809105d90026003801300060be41df840d073e0e641ba85910b16046c302864101aa008402e80090bde233c8de807f0b2a472c88c801d0462017415f857903fa0cdc02784530222135c405851301c60e1440040038042001c00680130a72000c0a3839f00f6050403e8149081a05fc147823300560f5422b822b019604aa001c5390042001c02e82bf237a16542c585910af2000c08d800900220dd41cc819f004617bc2f6816b0dee0b7c00e8287033a04644b3801707be03fa011c0030b2200442c5811b000e4464105801d8236133c20081808023008402e8003001214e42f98007057e46f42ca858b0b2215e40068013081a10441d18947075a13141bd8187061e00440a28945020a2e8451f8c19008e306c9c180ef0f461e9c3cf8c0b12b225545f287ef0f1a20fc3ea87930c8603042b78861083a2ce42ea89570b96172416b81ed0a4a2d9c8f78785053e04a40398492800714e4003802100ba46f42ca859100260074207840d09aa13dc1cc8713000624540cf8305004a009c011806d050e04340b582de804f1c4c2f686f7004201740544025a37a008403f82bf0b2a15e45d08c1915de0094304936a804b46f45d0859518321c3451f80ef0e62056c609401d8a720084003805d0b16164400683d5003a009438980030352100418785ed02b10096010800d17c60f54049837f004a4b74003805d237a164400984f704a21044457839915de067c038402188320082011d29b295e452a010c0070026104420685950b1616442f785ed001e0e7403d807d0042160c54e82f916ee2da415883c30362219c56840218462001c007807d00f6018c009840d237a008c0a1813d03a222140f78039056a04e40108221276a1264577402380c646f42ca829504ce29b4029842d167100868de85950c6100260048006803f015c1194017802627dc1fc4007806a008400382d7002e484c01391bd01d6001c07380c9002e004c275809f15c1001e01a8027237a008416e801f002e001c1cd81cd241e0f22003c06b00ca00d401082d7237a0034013800116be0b740bc801723a601ec03e8149028e040c064801f057e008c009807f01ce282c3d3879f0eb21d243bc879309f6001c0d1844109ba13840e5817d08660c8445780491df607b4110893d0075009e8de800d006a008416e802702f20002013c0c9006a008416b8017000200c41d48a77004d00c600980231c4a00042c38040804308c4010803106750086010803102d200b2018c5d5006200842ab871308861b1a010c023002638941188035007e05240818031008600840eb831d1dfe24d419886bb01ae0f3a010c043007e00d40a3801f002638740108dd0808700d401f91bd00fe039c006806b02060afc021804d15c20c841a587a70e92039403a404d81ce175400b801308662cbc24783270676376a021c5d5007e46f401a81470206005c0eb831d091e0cec27d804c807f03d401f8031006a005c00982310086512c10f83f9126a0e9c03b4043807e08c402f80170026010c211821f2875017e00b801307f2087c27582132871010e00983e3007e005c5cb836d0f62427c01880350046178402f90730085017e01a82310062005c01185e1043e08742cd804384ba24d201fc043237a2a22018c023002600c47128001007e017c006817680bf005c0e6803500ce01a416f8031004e017c1028169070200b2034c0171aed00c68de800100ce00340738b2f00d200c400f8017075600d46bb82df090e424c1e440318062396a034cb2f002e35dc04a817880cf00d400f8017057e008c0358147001a46f4033839b000235dc0ea815d02f2010407581b514162ee43d18767082a197c0f54041803e005c01180130082197c7a983f507ba38b2033c00d0186000200fc01f0046004c28640438046004c712401f80861c5c00f4043a37a03ac01a82bf020646f45ec81b514161e8441b87a3107e01945ed804301cd0196389801e80870c940968396807f1c6c00fc59f002f46f42ca8017006a00fc09f814705be007c94385ef0bda00342c8858b07461af405d81c7219a181448789b4807f00d400b828700ba245427d801f802e4a1c00f8017000217bc2f6803500ba00340d381cf0dee0be48a586a10c0a12540a383a2803f005c00085ef0bda00d402e800d034e07c40e74017808617bc2f68023007e1dd400b8065003e214488c890c803f00fc31180350b2a00fc1cc85ed0bde033417c877500ca003400081a702f2162c2aa8579057e008c00984970d421304302855b0c82064c0df81ad035e05743868a0b06fa1e8c41f866d0866120400f8dc880cb00fc0068001034e155402185ef0bda00d402e802308da1bdc24b82f90d424464268404f83b608c42b48068807f000401a805d007d010e000803500ba0e7c01fc00d018500ee05391ef016d)) (q (ReplayFast.packedGroup 5 0x4c351830304a2077445782cd00b62bba008c01300220fe42738b05067e2b641928efa8023001c009840f06e6003496e912b0b5202644c08a91105245dc9d8400b8462001c1ba80090296000c0a380e9028a0ea409f8013081e07344368bc10016034c00986dd027e000c0a381cd0b860af40d588a911ee00dc15d400b8aea142441c40098006185400191d3039a002415f819700160e6c1f6846d241e117414a833b0411002e00482bf02a10026004800b0022003400183a922fa474c0e6812f22320af422e846d099e00f454a400b86ce01ac00582d70729004600480110736485a008c00f00120b5c19d8169006500260048011000e0dd400191d3039a188c907844114ee0e4400b91fb0365005e001803d00c1004600181cd0736483a004c367001201ac00582df0022005c1598054802f004c0038251081e003496e88af002e11b45774017801a4b7400191d309922612008c07b000e0dd400191d3001a47ec08c81a1003e08cc22e822114260a5a004c0030002004c1d48a77008a03bc15d801b09d64dec46580e1123205bc32f8d968007008402e91bd0b2a15e40048147073e000c13180be800700241cf80210282001c009840d02920a3c10180f700ba000c17c87b7028e0f5c00887fb08461a1c108401180120e7c010814700ba46f404b8aee801300248de8011003a13dc1288e570026001c000802100ba00248de801d04a2000c27b80191e82165400b802305ae2dac31182630bde164446788471e9a03dc9ff840f1b5e0eb42408857174228fc60c80f90e9a03843c08df304822cb2011c0210012001c8de801d09ee004c12885910b16000c2078b77115e0afc043401d8022004c0108019209a44648e58399000e0dd400b86ed0bde164400188cf05f201748de85950b161a9c0d4891509aa1004182855b03da03444fb8231009e07f40958441003a00940118d9d1b2a009c24090fb174228fc60c8aef013e0902013c02100ba36d2012c0170c8200248de802100fe0afc2ca8579004a0424014834b004e1e9c240879d06fa4eb40514029a37a02e2013c34b0f4e1d643ce9175275a036a012c009237a008403f82bf174203cc21880fc8047162c010805d0bde16440d484d500060be400b86ed000e0064200855b046207f41cc80110026413435389f7003a00248de8595000203846f78dc909022e8451f8c1915de1c3412080590e6100766d6801d00060be42cc802100ba001c1eb85e11e8a16dc2a68f46803b3d6c0008013103a208c390873900de03847148df11892388200cc0170012000c1d184590042001c009800305f21edc00880170b2a472c36b81b08023) (q (ReplayFast.packedGroup 4 0x2600181cd057e38545ad4005801203a40038013000210442068003039a251c27b8a9500160f041d5944f00fa01ec8c481ab05820012005c0070026103420884f707820efc00181cd00960aea004c00700260004208840d0006003427b84c5001230c42e880af07564f3c09a802a801300340038013000210444a38003039a091c88e93ce8003001c1b984ed001213dc200800107fe066c0c8927923b62e140168b1502a6053a000c001001e001c00484f7152210048ed85fd06e60dd400181cd22ee483c9d88391019e002a007c001170a00b2005c007001213dc1b98375000607348bb8623241e11440178a77043500062768007001213dc1ba80030026002c0008231066e284c0fe81fb13ee0714050817301de0aec00d83df013e13aa000c00909ee08c4001800100260cdc50981fd03f627dc0e280448017002c19d8295000e002419d84f706ea1a8c1188337001e22a40a1893c8017001c001800909ee10041ba91d3039a004c152833b04f6234c08a814f03220654269801508ba00bc9074009846200240038013081e0dcc001800d0a5249e446380070012000c2948639048e0dcc0088b15051a037419b81dd229900260058009000e004c20780110676048400b80990406003a00bc0090006001c008833706ea0a9400580e923a6) (ReplayFast.packedGroup 2 0x2450006014400183d9000e004c0008411128e000c0e6911d081a13dc26283c1000a474c00683ab07424f3c03d843b0a4e14cc35286350012002c00f82332312025c110898507f22bba005c003002612647728a3f183203bc052809f15dd)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31169 : (runProg 6 (evenMask 217) (s31169,get4 s31169 0) p31169).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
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
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6193 := (m.poolC false [17, 33] [30] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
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
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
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
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h48 h76 h78 h82 h84 h86 h88 h96 h100 h104 h106 h108 h118
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31169 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3746,Z7765,(R u1 Z3 1)⟩,⟨Z1069,(R (R Z5111 u48 48) u78 78),Z1069,Z1069⟩,⟨Z1955,(R Z5834 u48 48),Z1955,Z1955⟩,⟨(R u113 Z2947 113),Z6981,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z194,(R (R Z4148 u78 78) u96 96),Z194,Z194⟩,⟨Z1320,(R (R Z5266 u84 84) u96 96),Z1320,Z1320⟩,⟨Z2152,Z6100,Z2152,Z2152⟩,⟨Z3119,Z7133,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z434 65),Z4482,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1497,(R (R Z5412 u48 48) u86 86),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6231 u18 18) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3263 127),(R (R Z7247 u18 18) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4720 u48 48),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1786 u36 36),(R Z5694 u48 48),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2670 u36 36),(R (R Z6683 u108 108) u118 118),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3553,(R Z7647 u108 108),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3813,(R (R (R Z7825 u104 104) u108 108) u118 118),(R u65 Z26 65)⟩,⟨(R u88 Z1158 88),(R Z5157 u78 78),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2016,Z5854,Z2016,Z2016⟩,⟨Z2987,(R Z7004 u108 108),Z2987,Z2987⟩⟩,⟨⟨Z262,(R (R Z4210 u84 84) u96 96),Z262,Z262⟩,⟨Z1366,(R (R Z5303 u48 48) u84 84),Z1366,Z1366⟩,⟨(R Z2238 u108 108),(R Z6152 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3164 127),(R (R (R Z7181 u18 18) u82 82) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4540 u48 48) u96 96),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1514,Z5531,Z1514,Z1514⟩,⟨(R u49 Z2515 49),(R Z6527 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3318,(R (R (R Z7265 u18 18) u82 82) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z750 79),(R Z4809 u48 48),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R Z5734 u48 48) u96 96) u106 106),(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u113 Z2738 113),(R (R Z6753 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3615,Z7682,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R Z7845 u108 108),(R u65 Z63 65)⟩,⟨Z1257,(R (R Z5175 u78 78) u106 106),Z1257,Z1257⟩,⟨Z2083,Z5915,Z2083,Z2083⟩,⟨Z3018,Z7035,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z309 15),(R Z4294 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1395,(R Z5340 u86 86),Z1395,Z1395⟩,⟨Z2328,(R (R Z6188 u18 18) u82 82),Z2328,Z2328⟩,⟨Z3216,(R (R Z7199 u18 18) u82 82),Z3216,Z3216⟩⟩,⟨⟨(R u76 Z599 76),(R Z4624 u106 106),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5579,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2538 113),(R Z6583 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3378,(R (R (R Z7283 u18 18) u82 82) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4881,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1906,(R Z5797 u106 106),Z1906,Z1906⟩,⟨Z2779,(R Z6837 u118 118),Z2779,Z2779⟩,⟨Z3649,(R Z7715 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3946 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1287,(R (R Z5206 u84 84) u86 86),Z1287,Z1287⟩,⟨Z2135,(R (R Z6035 u18 18) u82 82),Z2135,Z2135⟩,⟨Z3086,Z7067,Z3086,Z3086⟩⟩,⟨⟨Z366,Z4420,Z366,Z366⟩,⟨Z1447,(R (R Z5386 u48 48) u86 86),Z1447,Z1447⟩,⟨Z2358,(R (R Z6210 u18 18) u82 82),Z2358,Z2358⟩,⟨(R u63 Z3247 63),(R (R Z7230 u18 18) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4672 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5623,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),(R (R Z6636 u104 104) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3467,(R Z7391 u108 108),Z3467,Z3467⟩⟩,⟨⟨Z969,(R (R (R Z5057 u78 78) u84 84) u86 86),Z969,Z969⟩,⟨Z1930,(R Z5817 u106 106),Z1930,Z1930⟩,⟨Z2859,(R (R Z6909 u18 18) u82 82),Z2859,Z2859⟩,⟨Z3694,(R Z7741 u104 104),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3767,(R (R Z7780 u104 104) u118 118),(R u1 Z7 1)⟩,⟨(R Z1074 u86 86),(R (R Z5120 u78 78) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5838 u106 106),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u113 Z2956 113),(R Z6985 u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4164 u78 78) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1327,(R (R Z5281 u48 48) u84 84),Z1327,Z1327⟩,⟨Z2156,Z6108,Z2156,Z2156⟩,⟨(R Z3123 u108 108),(R Z7158 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4500 u48 48),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1502,Z5429,Z1502,Z1502⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6283,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3268 63),(R (R Z7251 u18 18) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4754 u78 78),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1796 100),(R (R Z5718 u96 96) u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2678,(R Z6695 u118 118),Z2678,Z2678⟩,⟨Z3561,Z7663,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3826,(R Z7829 u104 104),(R u65 Z30 65)⟩,⟨(R u88 Z1165 88),(R Z5162 u78 78),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2025 u104 104),(R Z5858 u48 48),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2995,(R Z7011 u108 108),Z2995,Z2995⟩⟩,⟨⟨Z270,(R Z4250 u84 84),Z270,Z270⟩,⟨Z1375,(R Z5312 u84 84),Z1375,Z1375⟩,⟨(R (R Z2263 u36 36) u48 48),(R Z6163 u118 118),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨Z3186,(R (R Z7185 u18 18) u82 82),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z531 15),(R Z4548 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1518,(R Z5540 u96 96),Z1518,Z1518⟩,⟨(R u113 Z2526 113),(R Z6544 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3324,(R (R (R Z7270 u18 18) u82 82) u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z754 79),Z4840,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R Z5738 u96 96),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u113 Z2745 113),(R (R (R Z6757 u18 18) u82 82) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3619,Z7691,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R Z7852 u118 118),(R u65 Z70 65)⟩,⟨Z1262,(R Z5180 u78 78),Z1262,Z1262⟩,⟨Z2102,Z5960,Z2102,Z2102⟩,⟨(R u127 Z3045 127),(R (R Z7041 u18 18) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4308 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1401,(R Z5350 u86 86),Z1401,Z1401⟩,⟨Z2339,(R (R Z6193 u18 18) u82 82),Z2339,Z2339⟩,⟨(R Z3225 u118 118),(R (R Z7216 u18 18) u82 82),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u76 Z608 76),Z4637,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5586,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2543 49),Z6600,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3397,(R (R Z7287 u18 18) u82 82),Z3397,Z3397⟩⟩,⟨⟨Z917,(R Z4888 u106 106),Z917,Z917⟩,⟨Z1913,(R Z5801 u106 106),Z1913,Z1913⟩,⟨(R u63 Z2820 63),(R (R Z6884 u18 18) u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3665,Z7719,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z139,(R Z4024 u106 106),Z139,Z139⟩,⟨Z1292,(R (R Z5224 u84 84) u96 96),Z1292,Z1292⟩,⟨Z2140,Z6064,Z2140,Z2140⟩,⟨Z3094,Z7108,Z3094,Z3094⟩⟩,⟨⟨(R Z378 u24 24),Z4436,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1478,(R Z5395 u86 86),Z1478,Z1478⟩,⟨Z2368,(R (R (R Z6215 u18 18) u82 82) u108 108),Z2368,Z2368⟩,⟨(R u127 Z3251 127),(R (R Z7235 u18 18) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z669 u78 78),Z4684,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R Z1733 u36 36),(R Z5636 u106 106),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2623 113),(R Z6655 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3517,(R (R Z7469 u104 104) u108 108),Z3517,Z3517⟩⟩,⟨⟨Z990,(R (R Z5072 u78 78) u84 84),Z990,Z990⟩,⟨Z1934,(R Z5822 u106 106),Z1934,Z1934⟩,⟨(R Z2883 u24 24),(R (R Z6913 u18 18) u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3703,(R (R Z7749 u104 104) u108 108),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3774,(R Z7800 u104 104),(R u1 Z18 1)⟩,⟨Z1086,(R Z5136 u78 78),Z1086,Z1086⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5842 u106 106),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z2966,Z6992,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4176 u48 48) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1336 u82 82),(R Z5291 u84 84),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2212,Z6135,Z2212,Z2212⟩,⟨(R u63 Z3136 63),Z7169,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4518 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1506,(R Z5495 u48 48),Z1506,Z1506⟩,⟨(R (R Z2502 u104 104) u108 108),Z6407,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3291 127),(R (R (R Z7255 u18 18) u82 82) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4764 u48 48) u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1800 100),(R Z5724 u96 96),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 Z2685 100),(R (R Z6714 u18 18) u82 82),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3586,(R (R Z7668 u104 104) u108 108),Z3586,Z3586⟩⟩⟩,⟨⟨⟨Z35,Z3842,(R Z7833 u108 108),Z35⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z5166 u78 78),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2033,Z5862,Z2033,Z2033⟩,⟨Z3006,(R Z7018 u104 104),Z3006,Z3006⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4270 u86 86) u96 96),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1382,(R Z5328 u86 86),Z1382,Z1382⟩,⟨(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R Z6172 u18 18) u82 82),(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R (R Z2268 u12 12) u36 36) u48 48)⟩,⟨Z3196,(R (R Z7191 u18 18) u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4596 u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),Z5557,(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨(R u113 Z2530 113),(R Z6552 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3351,(R (R (R Z7274 u18 18) u82 82) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4855 u48 48) u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1892,(R (R Z5748 u48 48) u96 96),Z1892,Z1892⟩,⟨Z2768,(R (R Z6761 u18 18) u82 82),Z2768,Z2768⟩,⟨Z3635,Z7696,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1268,(R (R Z5189 u48 48) u78 78),Z1268,Z1268⟩,⟨Z2121,Z6007,Z2121,Z2121⟩,⟨(R u127 Z3056 127),(R (R (R Z7046 u18 18) u82 82) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4336,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1409,(R Z5361 u86 86),Z1409,Z1409⟩,⟨Z2345,(R (R Z6200 u18 18) u82 82),Z2345,Z2345⟩,⟨(R u63 Z3233 63),(R (R (R Z7220 u18 18) u82 82) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R Z4654 u106 106),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R Z1630 u24 24),Z5595,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2549 49),(R Z6612 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3418,(R (R Z7291 u18 18) u82 82),Z3418,Z3418⟩⟩,⟨⟨Z940,Z4893,Z940,Z940⟩,⟨Z1920,Z5806,Z1920,Z1920⟩,⟨(R u127 Z2837 127),(R Z6899 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3680,(R Z7724 u108 108),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4044,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1300,(R (R Z5236 u84 84) u96 96),Z1300,Z1300⟩,⟨Z2144,Z6079,Z2144,Z2144⟩,⟨Z3099,Z7118,Z3099,Z3099⟩⟩,⟨⟨(R u88 Z391 88),(R Z4454 u48 48),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1482,(R (R Z5400 u86 86) u106 106),Z1482,Z1482⟩,⟨Z2382,(R (R Z6220 u18 18) u82 82),Z2382,Z2382⟩,⟨(R u127 Z3255 127),(R (R Z7239 u18 18) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z690,(R Z4696 u48 48),Z690,Z690⟩,⟨Z1737,(R Z5648 u48 48),Z1737,Z1737⟩,⟨(R u113 Z2634 113),Z6663,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3528,Z7596,Z3528,Z3528⟩⟩,⟨⟨Z1038,(R (R (R Z5081 u78 78) u86 86) u106 106),Z1038,Z1038⟩,⟨Z1938,Z5826,Z1938,Z1938⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6927 u108 108),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,⟨Z3722,(R Z7754 u108 108),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3799,(R Z7815 u118 118),(R u65 Z22 65)⟩,⟨Z1129,(R (R (R Z5141 u78 78) u96 96) u106 106),Z1129,Z1129⟩,⟨Z2001,(R (R Z5848 u48 48) u106 106),Z2001,Z2001⟩,⟨Z2978,(R Z6996 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z239 65),(R Z4188 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1340 u82 82),(R (R Z5297 u84 84) u106 106),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨Z2231,(R Z6144 u104 104),Z2231,Z2231⟩,⟨(R u127 Z3153 127),(R (R Z7177 u18 18) u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4528 u96 96) u106 106),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1510,(R Z5514 u106 106),Z1510,Z1510⟩,⟨(R u49 Z2509 49),Z6448,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3296 127),(R (R (R Z7260 u18 18) u82 82) u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4788 u86 86) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1847 100),(R (R Z5728 u48 48) u96 96),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2700,(R (R Z6748 u18 18) u82 82),Z2700,Z2700⟩,⟨Z3595,Z7677,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3848,Z7839,(R u1 Z40 1)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z5170 u78 78),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R (R Z2051 u36 36) u48 48),(R Z5870 u48 48),(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨(R Z3014 u106 106),(R Z7028 u108 108),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4282 u86 86),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1390,(R Z5334 u86 86),Z1390,Z1390⟩,⟨Z2318,(R (R Z6182 u18 18) u82 82),Z2318,Z2318⟩,⟨Z3209,(R (R (R Z7195 u18 18) u82 82) u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z556 79),(R Z4608 u48 48),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1551 u78 78) u86 86),(R (R Z5568 u48 48) u106 106),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u113 Z2534 113),(R Z6564 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3357,(R (R (R Z7278 u18 18) u82 82) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4876 u106 106),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1899,(R Z5792 u48 48),Z1899,Z1899⟩,⟨Z2775,Z6817,Z2775,Z2775⟩,⟨Z3642,(R Z7707 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1282,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1282,Z1282⟩,⟨(R Z2130 u106 106),Z6019,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3063 127),(R (R (R Z7051 u18 18) u82 82) u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z353,Z4364,Z353,Z353⟩,⟨Z1424,(R (R (R Z5369 u48 48) u86 86) u96 96),Z1424,Z1424⟩,⟨Z2354,(R (R (R Z6205 u18 18) u82 82) u104 104),Z2354,Z2354⟩,⟨(R u63 Z3238 63),(R (R Z7226 u18 18) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4659 u48 48) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5601 u96 96) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z6623 u118 118),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3456,Z7361,Z3456,Z3456⟩⟩,⟨⟨(R Z964 u84 84),(R Z4898 u48 48),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1925,(R Z5812 u48 48),Z1925,Z1925⟩,⟨(R u127 Z2847 127),(R (R Z6905 u18 18) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3689,(R Z7730 u118 118),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4138 u78 78),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1314 u18 18),(R Z5246 u84 84),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2148,Z6087,Z2148,Z2148⟩,⟨Z3110,Z7127,Z3110,Z3110⟩⟩,⟨⟨(R u1 Z408 1),Z4468,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1493,(R (R Z5404 u48 48) u86 86),Z1493,Z1493⟩,⟨(R (R Z2399 u78 78) u106 106),(R (R (R Z6226 u18 18) u82 82) u118 118),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u127 Z3259 127),(R (R (R Z7243 u18 18) u82 82) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z695,(R Z4712 u48 48),Z695,Z695⟩,⟨(R Z1763 u106 106),(R Z5662 u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2647,Z6672,Z2647,Z2647⟩,⟨Z3536,Z7639,Z3536,Z3536⟩⟩,⟨⟨Z1049,(R (R Z5087 u78 78) u86 86),Z1049,Z1049⟩,⟨Z1942,Z5830,Z1942,Z1942⟩,⟨(R u49 Z2932 49),(R Z6977 u108 108),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3732,(R Z7759 u108 108),Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,(R Z7768 u118 118),(R u1 Z4 1)⟩,⟨(R Z1070 u86 86),(R Z5113 u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1957,Z5835,Z1957,Z1957⟩,⟨(R u113 Z2952 113),Z6982,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4156 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1321,(R (R Z5267 u84 84) u96 96),Z1321,Z1321⟩,⟨Z2153,(R (R Z6102 u18 18) u82 82),Z2153,Z2153⟩,⟨(R Z3120 u108 108),Z7136,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4486 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1499,(R (R Z5413 u48 48) u86 86),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6232 u18 18) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3264,(R (R Z7248 u18 18) u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z729 15),Z4724,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R Z1787 u36 36),(R Z5703 u48 48),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2671 u36 36),(R (R Z6684 u108 108) u118 118),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3557,Z7648,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3816,(R (R Z7826 u104 104) u108 108),(R u65 Z27 65)⟩,⟨(R u88 Z1159 88),(R (R Z5158 u78 78) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2019,Z5855,Z2019,Z2019⟩,⟨Z2989,(R Z7007 u118 118),Z2989,Z2989⟩⟩,⟨⟨Z263,(R (R Z4238 u48 48) u84 84),Z263,Z263⟩,⟨Z1369,(R (R Z5307 u48 48) u84 84),Z1369,Z1369⟩,⟨(R Z2240 u108 108),Z6155,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3165 127),(R (R Z7182 u18 18) u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4542 u96 96),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1515,(R Z5533 u96 96),Z1515,Z1515⟩,⟨(R u49 Z2518 49),Z6536,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3319,(R (R Z7266 u18 18) u82 82),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z751 79),Z4817,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R Z5735 u96 96) u106 106),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u113 Z2739 113),(R (R Z6754 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3616,(R Z7683 u118 118),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,(R (R Z7848 u108 108) u118 118),(R u65 Z65 65)⟩,⟨Z1259,(R (R Z5177 u78 78) u106 106),Z1259,Z1259⟩,⟨Z2084,Z5939,Z2084,Z2084⟩,⟨(R u63 Z3024 63),(R (R Z7037 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4298 u48 48) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1396,(R (R Z5341 u86 86) u96 96),Z1396,Z1396⟩,⟨Z2329,(R (R Z6190 u18 18) u82 82),Z2329,Z2329⟩,⟨Z3219,(R (R (R Z7200 u18 18) u82 82) u118 118),Z3219,Z3219⟩⟩,⟨⟨(R u76 Z602 76),Z4628,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5582 u48 48),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2540 113),(R Z6584 u108 108),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3380,(R (R (R Z7284 u18 18) u82 82) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4883 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1907,(R (R Z5798 u48 48) u106 106),Z1907,Z1907⟩,⟨Z2806,(R (R Z6867 u104 104) u118 118),Z2806,Z2806⟩,⟨Z3651,(R (R Z7716 u104 104) u118 118),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3978 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1288,(R (R Z5207 u84 84) u86 86),Z1288,Z1288⟩,⟨Z2137,(R (R Z6036 u18 18) u82 82),Z2137,Z2137⟩,⟨Z3087,Z7097,Z3087,Z3087⟩⟩,⟨⟨(R Z374 u24 24),Z4422,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1452,(R Z5387 u86 86),Z1452,Z1452⟩,⟨Z2365,(R (R Z6211 u18 18) u82 82),Z2365,Z2365⟩,⟨(R u127 Z3248 127),(R (R (R Z7231 u18 18) u82 82) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4676,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5626,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2610 49),(R Z6640 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,(R Z7429 u108 108),Z3498,Z3498⟩⟩,⟨⟨Z978,(R (R (R Z5062 u78 78) u84 84) u96 96),Z978,Z978⟩,⟨Z1931,(R Z5818 u106 106),Z1931,Z1931⟩,⟨Z2860,(R (R (R Z6910 u18 18) u82 82) u104 104),Z2860,Z2860⟩,⟨Z3696,Z7742,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3769,(R Z7781 u104 104),(R u1 Z8 1)⟩,⟨Z1075,(R Z5125 u78 78),Z1075,Z1075⟩,⟨(R Z1972 u104 104),(R (R Z5839 u48 48) u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2958 113),(R Z6987 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4168 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1330,(R Z5283 u84 84),Z1330,Z1330⟩,⟨Z2189,Z6127,Z2189,Z2189⟩,⟨Z3124,Z7159,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z447 65),Z4502,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1503,(R Z5477 u48 48),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6292,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3269 63),(R (R (R Z7252 u18 18) u82 82) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4759 u78 78),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1797 100),(R Z5719 u96 96),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u100 Z2679 100),(R Z6696 u118 118),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3566,Z7664,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3829,(R (R Z7830 u104 104) u118 118),(R u65 Z31 65)⟩,⟨Z1171,(R Z5163 u78 78),Z1171,Z1171⟩,⟨(R Z2027 u104 104),(R Z5859 u48 48),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2998,(R Z7014 u118 118),Z2998,Z2998⟩⟩,⟨⟨Z272,(R Z4258 u86 86),Z272,Z272⟩,⟨Z1376,(R Z5315 u86 86),Z1376,Z1376⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),(R Z6164 u118 118),(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,⟨Z3192,(R (R (R Z7186 u18 18) u82 82) u118 118),Z3192,Z3192⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4550 u96 96),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1519,(R Z5541 u96 96),Z1519,Z1519⟩,⟨(R u113 Z2527 113),Z6547,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3325,(R (R Z7271 u18 18) u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z755 79),(R Z4842 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R Z5739 u48 48) u96 96),(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R Z2750 u118 118),(R (R Z6758 u18 18) u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3620,(R Z7692 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3874,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z1264,(R (R Z5183 u48 48) u78 78),Z1264,Z1264⟩,⟨Z2104,(R (R Z5962 u18 18) u82 82),Z2104,Z2104⟩,⟨(R u127 Z3049 127),(R (R Z7042 u18 18) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4310 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1403,(R (R Z5352 u86 86) u96 96),Z1403,Z1403⟩,⟨Z2342,(R (R Z6194 u18 18) u82 82),Z2342,Z2342⟩,⟨(R Z3227 u118 118),(R (R Z7217 u18 18) u82 82),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u76 Z612 76),Z4644,(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R Z1627 u24 24),(R Z5587 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2544 49),(R Z6604 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3399,(R (R (R Z7288 u18 18) u82 82) u118 118),Z3399,Z3399⟩⟩,⟨⟨Z922,(R Z4890 u48 48),Z922,Z922⟩,⟨Z1917,(R Z5803 u48 48),Z1917,Z1917⟩,⟨(R u63 Z2823 63),Z6889,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3668,Z7720,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z141,Z4028,Z141,Z141⟩,⟨Z1294,(R Z5226 u84 84),Z1294,Z1294⟩,⟨Z2141,Z6068,Z2141,Z2141⟩,⟨Z3095,Z7112,Z3095,Z3095⟩⟩,⟨⟨(R Z379 u24 24),Z4438,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1479,(R Z5396 u86 86),Z1479,Z1479⟩,⟨(R Z2369 u48 48),(R (R (R Z6216 u18 18) u82 82) u108 108),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3252 127),(R (R (R Z7236 u18 18) u82 82) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z676,Z4688,Z676,Z676⟩,⟨(R Z1734 u36 36),Z5638,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2624 113),(R Z6656 u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3521,Z7578,Z3521,Z3521⟩⟩,⟨⟨(R (R Z996 u18 18) u24 24),(R (R Z5074 u78 78) u86 86),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨Z1935,Z5823,Z1935,Z1935⟩,⟨(R Z2884 u24 24),(R (R Z6914 u18 18) u82 82),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3704,(R Z7750 u104 104),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3793,(R (R Z7801 u104 104) u118 118),(R u65 Z19 65)⟩,⟨Z1096,(R Z5137 u78 78),Z1096,Z1096⟩,⟨Z1977,(R (R Z5843 u48 48) u106 106),Z1977,Z1977⟩,⟨Z2968,Z6993,Z2968,Z2968⟩⟩,⟨⟨(R u65 Z233 65),(R Z4178 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1337,(R (R Z5292 u84 84) u106 106),Z1337,Z1337⟩,⟨Z2215,Z6136,Z2215,Z2215⟩,⟨(R u63 Z3140 63),(R (R Z7173 u18 18) u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z455,(R Z4520 u96 96),Z455,Z455⟩,⟨Z1507,(R Z5499 u48 48),Z1507,Z1507⟩,⟨(R Z2503 u108 108),Z6412,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3292 127),(R (R Z7256 u18 18) u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4768 u84 84) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1801 100),(R (R Z5725 u96 96) u106 106),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u100 Z2687 100),(R Z6724 u104 104),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3589,(R Z7670 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3843,(R (R Z7835 u108 108) u118 118),(R u1 Z36 1)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z5167 u78 78),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2034,(R Z5863 u48 48),Z2034,Z2034⟩,⟨Z3009,(R (R Z7020 u104 104) u118 118),Z3009,Z3009⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4272 u86 86) u96 96),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1383,(R (R Z5329 u86 86) u96 96),Z1383,Z1383⟩,⟨Z2295,(R (R Z6174 u18 18) u82 82),Z2295,Z2295⟩,⟨Z3197,(R (R Z7192 u18 18) u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z550 79),Z4600,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5558,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2531 113),Z6555,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3352,(R (R (R Z7275 u18 18) u82 82) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z761 15),(R Z4872 u48 48),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1893,(R (R Z5749 u48 48) u96 96),Z1893,Z1893⟩,⟨Z2769,(R (R (R Z6762 u18 18) u82 82) u118 118),Z2769,Z2769⟩,⟨Z3637,(R Z7698 u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1273,(R (R Z5194 u84 84) u86 86),Z1273,Z1273⟩,⟨Z2122,Z6008,Z2122,Z2122⟩,⟨(R u127 Z3057 127),(R (R Z7047 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4344 u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1412,(R Z5362 u86 86),Z1412,Z1412⟩,⟨Z2347,(R (R Z6202 u18 18) u82 82),Z2347,Z2347⟩,⟨(R u63 Z3234 63),(R (R (R Z7222 u18 18) u82 82) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z4656 u106 106),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨(R Z1631 u24 24),Z5596,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2569 113),Z6615,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3420,(R (R (R Z7292 u18 18) u82 82) u118 118),Z3420,Z3420⟩⟩,⟨⟨Z941,(R Z4894 u48 48),Z941,Z941⟩,⟨Z1922,(R Z5807 u48 48),Z1922,Z1922⟩,⟨(R u127 Z2840 127),(R (R Z6901 u18 18) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3684,(R Z7726 u108 108),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4048,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1301,(R Z5238 u84 84),Z1301,Z1301⟩,⟨Z2145,Z6080,Z2145,Z2145⟩,⟨Z3101,(R Z7121 u104 104),Z3101,Z3101⟩⟩,⟨⟨(R u88 Z393 88),(R Z4456 u48 48),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1483,(R (R Z5401 u86 86) u106 106),Z1483,Z1483⟩,⟨Z2388,(R (R Z6222 u18 18) u82 82),Z2388,Z2388⟩,⟨(R u127 Z3256 127),(R (R Z7240 u18 18) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z691,Z4704,Z691,Z691⟩,⟨(R u100 Z1750 100),(R (R Z5656 u96 96) u106 106),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u113 Z2635 113),(R Z6667 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3530,(R (R Z7613 u104 104) u108 108),Z3530,Z3530⟩⟩,⟨⟨Z1045,(R (R (R Z5084 u48 48) u78 78) u86 86),Z1045,Z1045⟩,⟨Z1939,Z5827,Z1939,Z1939⟩,⟨Z2912,Z6967,Z2912,Z2912⟩,⟨Z3725,Z7755,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3800,(R (R Z7818 u104 104) u108 108),(R u65 Z23 65)⟩,⟨(R Z1153 u24 24),(R (R (R Z5144 u48 48) u78 78) u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2002,(R (R Z5849 u48 48) u106 106),Z2002,Z2002⟩,⟨Z2981,Z6997,Z2981,Z2981⟩⟩,⟨⟨Z244,(R (R Z4190 u84 84) u86 86),Z244,Z244⟩,⟨Z1341,(R Z5298 u84 84),Z1341,Z1341⟩,⟨Z2235,Z6147,Z2235,Z2235⟩,⟨(R u127 Z3154 127),(R (R Z7178 u18 18) u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4532 u96 96),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1511,(R Z5521 u96 96),Z1511,Z1511⟩,⟨(R u49 Z2510 49),Z6456,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3298 127),(R (R Z7262 u18 18) u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4790 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1848 100),(R Z5730 u96 96),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2706 49),(R (R Z6749 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3596,(R Z7678 u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R Z7842 u118 118),(R u1 Z42 1)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R Z5171 u78 78),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R (R Z2052 u36 36) u48 48),(R Z5871 u48 48),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R Z3015 u106 106),(R (R Z7029 u108 108) u118 118),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R Z4286 u86 86) u106 106),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1392,(R (R Z5336 u48 48) u86 86),Z1392,Z1392⟩,⟨Z2319,(R (R Z6183 u18 18) u82 82),Z2319,Z2319⟩,⟨Z3210,(R (R Z7196 u18 18) u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z557 79),Z4612,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R Z5570 u106 106),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨(R u113 Z2535 113),Z6568,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3359,(R (R Z7279 u18 18) u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z793 79),Z4877,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1900,Z5794,Z1900,Z1900⟩,⟨Z2776,Z6819,Z2776,Z2776⟩,⟨Z3644,(R Z7710 u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3884,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1283,(R (R Z5200 u84 84) u86 86),Z1283,Z1283⟩,⟨(R Z2131 u106 106),(R Z6023 u118 118),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3068,(R (R Z7052 u18 18) u82 82),Z3068,Z3068⟩⟩,⟨⟨Z354,Z4368,Z354,Z354⟩,⟨(R u76 Z1430 76),(R (R Z5371 u86 86) u96 96),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2355,(R (R (R Z6206 u18 18) u82 82) u104 104),Z2355,Z2355⟩,⟨(R u63 Z3239 63),(R (R Z7227 u18 18) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4660 u48 48) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5604 u48 48) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2594,(R Z6624 u118 118),Z2594,Z2594⟩,⟨Z3458,(R Z7365 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R Z965 u84 84),(R Z4899 u48 48),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1926,(R Z5813 u48 48),Z1926,Z1926⟩,⟨(R u127 Z2849 127),(R (R Z6906 u18 18) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3690,Z7731,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),(R Z4140 u78 78),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1315,(R (R Z5254 u48 48) u84 84),Z1315,Z1315⟩,⟨Z2149,Z6091,Z2149,Z2149⟩,⟨Z3112,(R Z7130 u104 104),Z3112,Z3112⟩⟩,⟨⟨(R u1 Z414 1),(R Z4470 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1494,(R Z5406 u86 86),Z1494,Z1494⟩,⟨(R (R Z2400 u78 78) u106 106),(R (R (R Z6227 u18 18) u82 82) u118 118),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u127 Z3260 127),(R (R Z7244 u18 18) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z696,(R Z4714 u48 48),Z696,Z696⟩,⟨Z1765,(R Z5683 u48 48),Z1765,Z1765⟩,⟨Z2654,(R Z6675 u108 108),Z2654,Z2654⟩,⟨Z3538,Z7640,Z3538,Z3538⟩⟩,⟨⟨Z1063,(R Z5103 u78 78),Z1063,Z1063⟩,⟨Z1943,Z5831,Z1943,Z1943⟩,⟨(R u113 Z2940 113),Z6978,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3735,(R (R Z7761 u108 108) u118 118),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R Z7774 u118 118),(R u1 Z5 1)⟩,⟨(R Z1071 u86 86),(R Z5114 u78 78),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1959,Z5836,Z1959,Z1959⟩,⟨(R u113 Z2953 113),Z6983,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4158 u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1324,(R Z5277 u84 84),Z1324,Z1324⟩,⟨Z2154,(R (R Z6103 u18 18) u82 82),Z2154,Z2154⟩,⟨(R Z3121 u108 108),(R (R Z7153 u104 104) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z440 65),Z4494,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1500,(R (R Z5414 u48 48) u86 86),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6255,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3265 63),(R (R Z7249 u18 18) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4728,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1788 u36 36),(R Z5704 u48 48),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2672 u36 36),(R Z6688 u108 108),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3559,Z7651,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3817,(R Z7827 u104 104),(R u65 Z28 65)⟩,⟨(R u88 Z1161 88),(R Z5159 u78 78),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2022,Z5856,Z2022,Z2022⟩,⟨Z2990,(R Z7009 u104 104),Z2990,Z2990⟩⟩,⟨⟨Z267,(R (R Z4240 u48 48) u84 84),Z267,Z267⟩,⟨Z1370,(R (R Z5308 u48 48) u84 84),Z1370,Z1370⟩,⟨Z2241,Z6156,Z2241,Z2241⟩,⟨(R u127 Z3166 127),(R (R (R Z7183 u18 18) u82 82) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z4544 u96 96),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1516,(R (R Z5535 u96 96) u106 106),Z1516,Z1516⟩,⟨(R u49 Z2524 49),Z6539,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,(R (R (R Z7267 u18 18) u82 82) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z752 79),(R Z4822 u48 48),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z5736 u96 96) u106 106),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2743 113),(R (R Z6755 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3617,Z7684,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,Z7850,(R u65 Z66 65)⟩,⟨Z1260,(R Z5178 u78 78),Z1260,Z1260⟩,⟨Z2093,(R Z5947 u118 118),Z2093,Z2093⟩,⟨(R u63 Z3025 63),(R (R Z7038 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4300 u48 48) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1398,(R Z5343 u86 86),Z1398,Z1398⟩,⟨Z2330,(R (R Z6191 u18 18) u82 82),Z2330,Z2330⟩,⟨Z3222,(R (R Z7201 u18 18) u82 82),Z3222,Z3222⟩⟩,⟨⟨(R u76 Z603 76),(R Z4634 u48 48),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5583 u48 48),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2541,Z6587,Z2541,Z2541⟩,⟨Z3392,(R (R (R (R Z7285 u18 18) u82 82) u108 108) u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4884 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,(R Z5799 u106 106),Z1911,Z1911⟩,⟨(R u63 Z2814 63),(R Z6868 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3661,(R Z7717 u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4006 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1289,(R (R Z5218 u48 48) u84 84),Z1289,Z1289⟩,⟨Z2138,Z6059,Z2138,Z2138⟩,⟨Z3091,Z7101,Z3091,Z3091⟩⟩,⟨⟨(R Z376 u24 24),(R Z4426 u96 96),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1470,(R Z5388 u86 86),Z1470,Z1470⟩,⟨Z2366,(R (R Z6212 u18 18) u82 82),Z2366,Z2366⟩,⟨(R u127 Z3249 127),(R (R (R Z7233 u18 18) u82 82) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4678 u48 48),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5628 u48 48),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2621 113),(R (R Z6648 u104 104) u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3505,Z7440,Z3505,Z3505⟩⟩,⟨⟨Z979,(R (R Z5064 u78 78) u84 84),Z979,Z979⟩,⟨Z1932,(R (R Z5819 u48 48) u106 106),Z1932,Z1932⟩,⟨Z2871,(R (R Z6911 u18 18) u82 82),Z2871,Z2871⟩,⟨Z3697,Z7745,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3771,Z7783,(R u1 Z9 1)⟩,⟨Z1084,(R (R Z5127 u78 78) u96 96),Z1084,Z1084⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5840 u106 106),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2961,Z6988,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z226 65),(R Z4170 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1333,(R (R Z5288 u48 48) u84 84),Z1333,Z1333⟩,⟨Z2191,Z6131,Z2191,Z2191⟩,⟨(R u63 Z3127 63),Z7162,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4510,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1504,(R Z5484 u48 48),Z1504,Z1504⟩,⟨Z2496,Z6312,Z2496,Z2496⟩,⟨(R u63 Z3271 63),(R (R Z7253 u18 18) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4761 u78 78) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u100 Z1798 100),(R (R Z5721 u48 48) u96 96),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u100 Z2681 100),(R Z6703 u118 118),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3575,(R Z7665 u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3830,(R Z7831 u104 104),(R u65 Z32 65)⟩,⟨Z1181,(R Z5164 u78 78),Z1181,Z1181⟩,⟨(R Z2028 u104 104),Z5860,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3002,Z7015,Z3002,Z3002⟩⟩,⟨⟨Z277,(R Z4262 u86 86),Z277,Z277⟩,⟨Z1377,(R Z5325 u86 86),Z1377,Z1377⟩,⟨(R (R Z2266 u12 12) u36 36),Z6168,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3194,(R (R Z7187 u18 18) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4552 u96 96),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1520,(R Z5552 u106 106),Z1520,Z1520⟩,⟨(R u113 Z2528 113),Z6548,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3326,(R (R (R Z7272 u18 18) u82 82) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z757 79),(R Z4845 u48 48),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1871,(R Z5740 u96 96),Z1871,Z1871⟩,⟨Z2761,(R (R (R Z6759 u18 18) u82 82) u108 108),Z2761,Z2761⟩,⟨Z3632,Z7693,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨Z1265,(R (R Z5187 u48 48) u78 78),Z1265,Z1265⟩,⟨Z2107,(R (R Z5964 u18 18) u82 82),Z2107,Z2107⟩,⟨(R u127 Z3050 127),(R (R Z7043 u18 18) u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4312 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1405,(R (R Z5356 u86 86) u106 106),Z1405,Z1405⟩,⟨Z2343,(R (R Z6195 u18 18) u82 82),Z2343,Z2343⟩,⟨(R Z3228 u118 118),(R (R Z7218 u18 18) u82 82),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),Z4648,(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨(R Z1628 u24 24),Z5589,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2546 49),Z6608,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3412,(R (R Z7289 u18 18) u82 82),Z3412,Z3412⟩⟩,⟨⟨Z935,Z4891,Z935,Z935⟩,⟨Z1918,Z5804,Z1918,Z1918⟩,⟨(R u63 Z2826 63),(R Z6894 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3670,Z7722,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z147,(R Z4034 u48 48),Z147,Z147⟩,⟨Z1295,(R (R Z5231 u48 48) u84 84),Z1295,Z1295⟩,⟨Z2142,Z6072,Z2142,Z2142⟩,⟨Z3096,Z7114,Z3096,Z3096⟩⟩,⟨⟨(R u88 Z382 88),(R Z4444 u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1480,(R (R Z5398 u86 86) u106 106),Z1480,Z1480⟩,⟨Z2376,(R (R Z6218 u18 18) u82 82),Z2376,Z2376⟩,⟨(R u127 Z3253 127),(R (R Z7237 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z688,Z4692,Z688,Z688⟩,⟨(R Z1735 u36 36),(R Z5639 u48 48),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2632 113),Z6659,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3524,Z7582,Z3524,Z3524⟩⟩,⟨⟨Z1023,(R (R Z5076 u78 78) u86 86),Z1023,Z1023⟩,⟨Z1936,(R Z5824 u48 48),Z1936,Z1936⟩,⟨(R u88 Z2892 88),(R (R (R Z6915 u18 18) u82 82) u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3706,(R (R Z7752 u104 104) u118 118),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3794,(R Z7806 u118 118),(R u65 Z20 65)⟩,⟨(R (R Z1097 u18 18) u24 24),(R (R Z5139 u78 78) u96 96),(R (R Z1097 u18 18) u24 24),(R (R Z1097 u18 18) u24 24)⟩,⟨Z1978,(R Z5845 u106 106),Z1978,Z1978⟩,⟨Z2976,(R Z6994 u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z237 65),(R Z4184 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1338 u82 82),(R (R (R Z5294 u48 48) u84 84) u106 106),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2229,Z6139,Z2229,Z2229⟩,⟨(R u127 Z3151 127),(R (R Z7175 u18 18) u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z459,(R Z4522 u96 96),Z459,Z459⟩,⟨Z1508,Z5509,Z1508,Z1508⟩,⟨(R Z2504 u104 104),(R Z6424 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3293 127),(R (R Z7257 u18 18) u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4780 u48 48) u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1808,(R Z5726 u96 96),Z1808,Z1808⟩,⟨(R u100 Z2690 100),(R (R Z6731 u18 18) u82 82),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3591,(R Z7672 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3845,(R Z7836 u108 108),(R u1 Z37 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5168 u48 48) u78 78),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2040,(R Z5864 u48 48),Z2040,Z2040⟩,⟨(R Z3012 u106 106),(R Z7025 u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4278 u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1388,(R Z5331 u86 86),Z1388,Z1388⟩,⟨Z2300,(R (R Z6175 u18 18) u82 82),Z2300,Z2300⟩,⟨Z3200,(R (R Z7193 u18 18) u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z551 79),Z4604,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5562 u48 48),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u113 Z2532 113),Z6559,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3353,(R (R (R (R Z7276 u18 18) u82 82) u104 104) u118 118),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z766 15),Z4874,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1894,(R Z5789 u106 106),Z1894,Z1894⟩,⟨Z2773,(R (R Z6763 u18 18) u82 82),Z2773,Z2773⟩,⟨Z3639,(R Z7700 u108 108),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1274,(R (R Z5195 u84 84) u86 86),Z1274,Z1274⟩,⟨Z2125,(R Z6011 u108 108),Z2125,Z2125⟩,⟨(R u127 Z3061 127),(R (R (R Z7048 u18 18) u82 82) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4354 u48 48),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1418 u12 12),(R (R Z5364 u86 86) u96 96),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2348,(R (R Z6203 u18 18) u82 82),Z2348,Z2348⟩,⟨(R u63 Z3235 63),(R (R Z7224 u18 18) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R (R Z4657 u48 48) u106 106),(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1659,Z5597,Z1659,Z1659⟩,⟨(R u113 Z2570 113),Z6616,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3452,(R Z7351 u118 118),Z3452,Z3452⟩⟩,⟨⟨Z960,Z4895,Z960,Z960⟩,⟨Z1923,Z5808,Z1923,Z1923⟩,⟨(R u127 Z2841 127),(R (R Z6902 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3686,(R Z7728 u118 118),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R Z4122 u78 78) u84 84),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1304,(R (R Z5243 u48 48) u84 84),Z1304,Z1304⟩,⟨Z2146,(R Z6083 u108 108),Z2146,Z2146⟩,⟨Z3106,Z7122,Z3106,Z3106⟩⟩,⟨⟨(R Z401 u104 104),Z4462,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1490,(R (R Z5402 u86 86) u106 106),Z1490,Z1490⟩,⟨(R (R Z2396 u78 78) u106 106),(R (R Z6223 u18 18) u82 82),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u127 Z3257 127),(R (R (R Z7241 u18 18) u82 82) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z692,Z4708,Z692,Z692⟩,⟨(R u100 Z1751 100),(R (R Z5659 u48 48) u96 96),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2636 113),(R Z6668 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3531,Z7622,Z3531,Z3531⟩⟩,⟨⟨Z1046,(R (R Z5085 u78 78) u86 86),Z1046,Z1046⟩,⟨Z1940,(R Z5828 u48 48),Z1940,Z1940⟩,⟨(R u49 Z2920 49),Z6971,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3726,(R Z7757 u118 118),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3810,(R (R Z7823 u104 104) u108 108),(R u65 Z24 65)⟩,⟨(R Z1154 u24 24),(R (R Z5146 u78 78) u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2003,(R Z5851 u106 106),Z2003,Z2003⟩,⟨Z2984,(R Z6999 u118 118),Z2984,Z2984⟩⟩,⟨⟨Z247,(R Z4202 u84 84),Z247,Z247⟩,⟨Z1343,(R (R Z5299 u48 48) u84 84),Z1343,Z1343⟩,⟨(R Z2236 u108 108),Z6148,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3162 127),(R (R Z7179 u18 18) u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4536 u96 96),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1512,(R Z5525 u106 106),Z1512,Z1512⟩,⟨(R u49 Z2511 49),Z6495,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3316 u96 96),(R (R (R Z7263 u18 18) u82 82) u118 118),(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4795 u48 48) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1854 100),(R Z5731 u96 96),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2707 49),(R (R Z6751 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3613,(R (R Z7680 u108 108) u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3858,(R Z7843 u108 108),(R u1 Z44 1)⟩,⟨Z1235,(R (R Z5172 u78 78) u106 106),Z1235,Z1235⟩,⟨(R Z2053 u36 36),Z5883,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R Z3016 u106 106),(R Z7030 u108 108),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z300,(R Z4290 u86 86),Z300,Z300⟩,⟨Z1393,(R Z5338 u86 86),Z1393,Z1393⟩,⟨Z2326,(R (R Z6184 u18 18) u82 82),Z2326,Z2326⟩,⟨Z3213,(R (R (R Z7197 u18 18) u82 82) u108 108),Z3213,Z3213⟩⟩,⟨⟨(R u76 Z593 76),Z4616,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5573 u48 48),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2536 113),(R Z6576 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3372,(R (R (R Z7281 u18 18) u82 82) u118 118),Z3372,Z3372⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4878,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1901,Z5795,Z1901,Z1901⟩,⟨Z2777,(R Z6824 u108 108),Z2777,Z2777⟩,⟨Z3645,(R (R Z7713 u104 104) u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3885,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1285,(R (R (R Z5201 u84 84) u86 86) u106 106),Z1285,Z1285⟩,⟨(R Z2133 u106 106),Z6031,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3071,Z7058,Z3071,Z3071⟩⟩,⟨⟨Z357,(R Z4396 u106 106),Z357,Z357⟩,⟨(R u76 Z1436 76),(R (R Z5372 u86 86) u96 96),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2356,(R (R (R Z6207 u18 18) u82 82) u104 104),Z2356,Z2356⟩,⟨(R u63 Z3242 63),(R (R Z7228 u18 18) u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4664 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5606 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2596 49),Z6628,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3463,(R (R Z7378 u104 104) u108 108),Z3463,Z3463⟩⟩,⟨⟨(R Z966 u84 84),(R Z4900 u48 48),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1927,Z5814,Z1927,Z1927⟩,⟨(R u127 Z2850 127),(R (R Z6907 u18 18) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3691,Z7733,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z4142 u78 78),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1317,(R (R Z5259 u84 84) u96 96),Z1317,Z1317⟩,⟨Z2150,(R Z6095 u118 118),Z2150,Z2150⟩,⟨Z3115,Z7131,Z3115,Z3115⟩⟩,⟨⟨(R u1 Z415 1),(R Z4472 u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1495,(R (R Z5408 u48 48) u86 86),Z1495,Z1495⟩,⟨Z2401,(R (R (R Z6228 u18 18) u82 82) u118 118),Z2401,Z2401⟩,⟨(R u127 Z3261 127),(R (R Z7245 u18 18) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z697,(R Z4716 u48 48),Z697,Z697⟩,⟨Z1782,(R Z5688 u106 106),Z1782,Z1782⟩,⟨Z2665,(R Z6676 u108 108),Z2665,Z2665⟩,⟨Z3540,Z7642,Z3540,Z3540⟩⟩,⟨⟨Z1064,(R (R Z5104 u78 78) u96 96),Z1064,Z1064⟩,⟨Z1944,(R Z5832 u48 48),Z1944,Z1944⟩,⟨(R u113 Z2943 113),Z6979,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3739,(R Z7762 u108 108),Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3765,(R (R Z7777 u104 104) u108 108),(R u1 Z6 1)⟩,⟨(R Z1072 u86 86),(R Z5118 u78 78),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1968,Z5837,Z1968,Z1968⟩,⟨(R u113 Z2955 113),Z6984,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4160 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1326,(R Z5279 u84 84),Z1326,Z1326⟩,⟨Z2155,(R (R Z6104 u18 18) u82 82),Z2155,Z2155⟩,⟨(R Z3122 u108 108),(R Z7154 u104 104),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4498 u48 48),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1501,(R Z5417 u86 86),Z1501,Z1501⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6275 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),(R (R (R Z7250 u18 18) u82 82) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4732,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1789 u36 36),(R Z5717 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2673 u36 36),Z6691,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3560,(R Z7662 u108 108),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R (R Z7828 u104 104) u118 118),(R u65 Z29 65)⟩,⟨(R u88 Z1162 88),(R (R Z5161 u48 48) u78 78),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2024 u104 104),(R Z5857 u48 48),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2992,Z7010,Z2992,Z2992⟩⟩,⟨⟨Z268,(R Z4246 u84 84),Z268,Z268⟩,⟨Z1371,(R (R Z5309 u48 48) u84 84),Z1371,Z1371⟩,⟨Z2245,Z6159,Z2245,Z2245⟩,⟨Z3177,(R (R Z7184 u18 18) u82 82),Z3177,Z3177⟩⟩,⟨⟨Z512,(R Z4546 u96 96),Z512,Z512⟩,⟨Z1517,(R (R Z5538 u48 48) u96 96),Z1517,Z1517⟩,⟨(R u113 Z2525 113),Z6540,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3322,(R (R Z7269 u18 18) u82 82),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z753 79),Z4824,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R Z5737 u96 96) u106 106),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u113 Z2744 113),(R (R Z6756 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3618,Z7688,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R Z7851 u118 118),(R u65 Z68 65)⟩,⟨Z1261,(R (R Z5179 u48 48) u78 78),Z1261,Z1261⟩,⟨Z2095,Z5959,Z2095,Z2095⟩,⟨(R u63 Z3037 63),(R (R Z7040 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4306 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1399,(R (R Z5348 u48 48) u86 86),Z1399,Z1399⟩,⟨Z2338,(R (R Z6192 u18 18) u82 82),Z2338,Z2338⟩,⟨(R Z3224 u118 118),(R (R Z7215 u18 18) u82 82),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4636 u48 48),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5584,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2542 49),Z6591,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3395,(R (R (R Z7286 u18 18) u82 82) u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4885 u48 48) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1912,(R Z5800 u106 106),Z1912,Z1912⟩,⟨(R u63 Z2815 63),Z6873,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3663,(R Z7718 u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4016,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1291,(R Z5222 u84 84),Z1291,Z1291⟩,⟨Z2139,Z6063,Z2139,Z2139⟩,⟨Z3093,Z7107,Z3093,Z3093⟩⟩,⟨⟨(R Z377 u24 24),(R Z4428 u96 96),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1471,(R (R Z5393 u48 48) u86 86),Z1471,Z1471⟩,⟨Z2367,(R (R (R Z6214 u18 18) u82 82) u108 108),Z2367,Z2367⟩,⟨(R u127 Z3250 127),(R (R Z7234 u18 18) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4680 u48 48),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1712,(R (R Z5634 u48 48) u106 106),Z1712,Z1712⟩,⟨(R u113 Z2622 113),(R Z6652 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3510,(R Z7442 u118 118),Z3510,Z3510⟩⟩,⟨⟨Z980,(R (R (R Z5069 u48 48) u78 78) u84 84),Z980,Z980⟩,⟨Z1933,(R Z5820 u106 106),Z1933,Z1933⟩,⟨(R Z2881 u24 24),(R (R (R Z6912 u18 18) u82 82) u108 108),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3699,(R Z7746 u118 118),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3773,(R (R Z7798 u104 104) u108 108),(R u1 Z12 1)⟩,⟨Z1085,(R (R Z5134 u48 48) u78 78),Z1085,Z1085⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5841 u106 106),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2965,(R Z6990 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4174 u48 48) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1335 u82 82),(R Z5290 u84 84),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2197,Z6132,Z2197,Z2197⟩,⟨(R u63 Z3128 63),(R Z7163 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4512,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1505,(R (R Z5490 u48 48) u106 106),Z1505,Z1505⟩,⟨(R (R Z2501 u104 104) u108 108),Z6348,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3273 63),(R (R Z7254 u18 18) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4763 u78 78),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1799 100),(R Z5723 u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2684,(R Z6712 u118 118),Z2684,Z2684⟩,⟨Z3581,Z7666,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3832,(R (R Z7832 u104 104) u118 118),(R u65 Z34 65)⟩,⟨(R u88 Z1218 88),(R (R Z5165 u78 78) u106 106),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2029,Z5861,Z2029,Z2029⟩,⟨Z3004,(R (R Z7017 u104 104) u108 108),Z3004,Z3004⟩⟩,⟨⟨Z286,(R Z4266 u86 86),Z286,Z286⟩,⟨Z1381,(R Z5327 u86 86),Z1381,Z1381⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R Z6170 u18 18) u82 82),(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,⟨Z3195,(R (R Z7190 u18 18) u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4592,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1533,(R Z5555 u48 48),Z1533,Z1533⟩,⟨(R u113 Z2529 113),(R Z6551 u108 108),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3327,(R (R (R (R Z7273 u18 18) u82 82) u104 104) u108 108),Z3327,Z3327⟩⟩,⟨⟨Z758,(R (R Z4852 u96 96) u106 106),Z758,Z758⟩,⟨Z1873,(R (R Z5743 u48 48) u96 96),Z1873,Z1873⟩,⟨Z2767,(R (R Z6760 u18 18) u82 82),Z2767,Z2767⟩,⟨Z3633,(R Z7695 u118 118),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3876,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1267,(R (R Z5188 u48 48) u78 78),Z1267,Z1267⟩,⟨Z2108,Z5987,Z2108,Z2108⟩,⟨(R u127 Z3051 127),(R (R Z7044 u18 18) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4328 u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1407,(R (R Z5359 u48 48) u86 86),Z1407,Z1407⟩,⟨Z2344,(R (R Z6196 u18 18) u82 82),Z2344,Z2344⟩,⟨(R Z3229 u118 118),(R (R Z7219 u18 18) u82 82),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4652 u106 106),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1629,(R Z5591 u106 106),Z1629,Z1629⟩,⟨(R u49 Z2547 49),(R Z6611 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3417,(R (R (R Z7290 u18 18) u82 82) u118 118),Z3417,Z3417⟩⟩,⟨⟨Z937,Z4892,Z937,Z937⟩,⟨Z1919,Z5805,Z1919,Z1919⟩,⟨(R u127 Z2834 127),(R Z6896 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3677,(R Z7723 u108 108),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4036 u48 48),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1298,(R Z5234 u84 84),Z1298,Z1298⟩,⟨Z2143,(R Z6076 u104 104),Z2143,Z2143⟩,⟨Z3097,Z7117,Z3097,Z3097⟩⟩,⟨⟨(R u88 Z385 88),Z4450,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1481,(R (R (R Z5399 u48 48) u86 86) u106 106),Z1481,Z1481⟩,⟨Z2377,(R (R Z6219 u18 18) u82 82),Z2377,Z2377⟩,⟨(R u127 Z3254 127),(R (R Z7238 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z689,(R Z4694 u48 48),Z689,Z689⟩,⟨(R Z1736 u36 36),(R Z5643 u48 48),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2633 113),Z6660,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3525,Z7591,Z3525,Z3525⟩⟩,⟨⟨Z1025,(R (R (R Z5077 u78 78) u86 86) u96 96),Z1025,Z1025⟩,⟨Z1937,Z5825,Z1937,Z1937⟩,⟨(R u88 Z2903 88),(R (R Z6916 u18 18) u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3719,(R Z7753 u104 104),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3797,(R (R Z7810 u108 108) u118 118),(R u65 Z21 65)⟩,⟨(R Z1100 u24 24),(R (R Z5140 u78 78) u96 96),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z1980,(R (R Z5847 u48 48) u106 106),Z1980,Z1980⟩,⟨Z2977,Z6995,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z238 65),(R Z4186 u78 78),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1339 u82 82),(R (R Z5296 u84 84) u106 106),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2230,Z6140,Z2230,Z2230⟩,⟨(R u127 Z3152 127),(R (R Z7176 u18 18) u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z478,(R Z4524 u96 96),Z478,Z478⟩,⟨Z1509,(R Z5510 u96 96),Z1509,Z1509⟩,⟨(R (R Z2505 u104 104) u108 108),Z6428,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3295 127),(R (R (R Z7258 u18 18) u82 82) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4785 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1817,(R Z5727 u96 96),Z1817,Z1817⟩,⟨(R Z2695 u84 84),Z6745,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3594,(R Z7673 u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3847,(R Z7838 u118 118),(R u1 Z39 1)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z5169 u78 78),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2046,(R Z5865 u48 48),Z2046,Z2046⟩,⟨Z3013,(R Z7027 u108 108),Z3013,Z3013⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4280 u86 86),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1389,(R (R Z5333 u86 86) u106 106),Z1389,Z1389⟩,⟨Z2313,(R (R Z6176 u18 18) u82 82),Z2313,Z2313⟩,⟨Z3201,(R (R Z7194 u18 18) u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z555 79),(R Z4606 u48 48),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),Z5564,(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R u113 Z2533 113),(R Z6563 u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3355,(R (R (R Z7277 u18 18) u82 82) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4875,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1896,Z5791,Z1896,Z1896⟩,⟨Z2774,Z6812,Z2774,Z2774⟩,⟨Z3641,(R Z7703 u118 118),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1280,(R (R Z5196 u84 84) u86 86),Z1280,Z1280⟩,⟨Z2128,Z6015,Z2128,Z2128⟩,⟨(R u127 Z3062 127),(R (R Z7049 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z349,(R Z4356 u48 48),Z349,Z349⟩,⟨(R u76 Z1423 76),(R (R (R Z5366 u86 86) u96 96) u106 106),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2353,(R (R Z6204 u18 18) u82 82),Z2353,Z2353⟩,⟨(R u63 Z3237 63),(R (R (R Z7225 u18 18) u82 82) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z618,(R (R Z4658 u48 48) u106 106),Z618,Z618⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5599 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2575 113),Z6619,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3455,(R Z7357 u108 108),Z3455,Z3455⟩⟩,⟨⟨Z961,Z4896,Z961,Z961⟩,⟨Z1924,(R Z5811 u48 48),Z1924,Z1924⟩,⟨(R u127 Z2846 127),(R (R Z6904 u18 18) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3688,Z7729,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R (R Z4126 u78 78) u86 86),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1307,(R Z5245 u84 84),Z1307,Z1307⟩,⟨Z2147,(R Z6084 u108 108),Z2147,Z2147⟩,⟨Z3108,(R Z7123 u108 108),Z3108,Z3108⟩⟩,⟨⟨Z406,Z4466,Z406,Z406⟩,⟨Z1491,(R Z5403 u86 86),Z1491,Z1491⟩,⟨(R (R Z2397 u78 78) u106 106),(R (R Z6224 u18 18) u82 82),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u127 Z3258 127),(R (R Z7242 u18 18) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z694,(R Z4710 u48 48),Z694,Z694⟩,⟨(R u100 Z1754 100),(R Z5661 u96 96),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2645,Z6670,Z2645,Z2645⟩,⟨Z3533,(R Z7638 u108 108),Z3533,Z3533⟩⟩,⟨⟨Z1048,(R (R Z5086 u78 78) u86 86),Z1048,Z1048⟩,⟨Z1941,Z5829,Z1941,Z1941⟩,⟨(R u49 Z2921 49),Z6974,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3729,Z7758,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,(R (R Z7824 u104 104) u108 108),(R u65 Z25 65)⟩,⟨(R u88 Z1156 88),(R (R Z5147 u78 78) u96 96),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2015,(R Z5853 u48 48),Z2015,Z2015⟩,⟨Z2986,Z7001,Z2986,Z2986⟩⟩,⟨⟨Z261,(R Z4206 u84 84),Z261,Z261⟩,⟨Z1364,(R Z5300 u84 84),Z1364,Z1364⟩,⟨(R Z2237 u108 108),(R Z6151 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3163 127),(R (R Z7180 u18 18) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z484,(R (R Z4538 u48 48) u96 96),Z484,Z484⟩,⟨Z1513,Z5530,Z1513,Z1513⟩,⟨(R u49 Z2514 49),Z6519,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3317,(R (R Z7264 u18 18) u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z749 79),(R Z4797 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1860 100),(R (R Z5732 u96 96) u106 106),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2719 49),(R (R Z6752 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3614,(R Z7681 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,(R (R Z7844 u108 108) u118 118),(R u65 Z62 65)⟩,⟨Z1236,(R (R (R Z5174 u48 48) u78 78) u106 106),Z1236,Z1236⟩,⟨(R (R Z2056 u36 36) u48 48),Z5911,(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨(R Z3017 u106 106),(R Z7032 u118 118),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4292 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1394,(R Z5339 u86 86),Z1394,Z1394⟩,⟨Z2327,(R (R Z6186 u18 18) u82 82),Z2327,Z2327⟩,⟨Z3215,(R (R Z7198 u18 18) u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u76 Z594 76),Z4620,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5574,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2537 113),Z6580,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3373,(R (R Z7282 u18 18) u82 82),Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4879 u48 48),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1905,(R Z5796 u106 106),Z1905,Z1905⟩,⟨Z2778,(R Z6832 u104 104),Z2778,Z2778⟩,⟨Z3647,(R Z7714 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1286,(R (R (R Z5204 u48 48) u84 84) u86 86),Z1286,Z1286⟩,⟨(R Z2134 u106 106),(R (R Z6034 u18 18) u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3085,(R Z7063 u108 108),Z3085,Z3085⟩⟩,⟨⟨Z364,(R Z4408 u48 48),Z364,Z364⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5383 u86 86) u106 106),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2357,(R (R (R Z6208 u18 18) u82 82) u104 104),Z2357,Z2357⟩,⟨(R u63 Z3244 63),(R (R Z7229 u18 18) u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4668 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5621 u48 48),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),(R Z6632 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3465,(R Z7382 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R Z967 u84 84),Z4901,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1928,Z5816,Z1928,Z1928⟩,⟨(R u127 Z2852 127),(R (R Z6908 u18 18) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3692,(R Z7739 u118 118),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R (R Z4146 u78 78) u96 96),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1318,(R (R (R Z5264 u48 48) u84 84) u96 96),Z1318,Z1318⟩,⟨Z2151,(R Z6096 u118 118),Z2151,Z2151⟩,⟨(R Z3118 u108 108),(R Z7132 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u1 Z426 1),Z4480,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1496,(R Z5410 u86 86),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6230 u18 18) u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3262 127),(R (R (R Z7246 u18 18) u82 82) u118 118),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4718 u48 48),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1783,(R (R Z5689 u48 48) u106 106),Z1783,Z1783⟩,⟨(R Z2668 u36 36),(R Z6679 u108 108),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3543,Z7646,Z3543,Z3543⟩⟩,⟨⟨Z1065,(R Z5106 u78 78),Z1065,Z1065⟩,⟨Z1949,(R Z5833 u48 48),Z1949,Z1949⟩,⟨(R u113 Z2946 113),(R Z6980 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3741,(R Z7764 u118 118),Z3741,Z3741⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31169 ok31169)
