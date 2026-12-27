import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s32388 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 8117450201319434911804) (lf 57349)) (node (lf 1581217) (lf 1008923977362178134) (lf 1581217) (lf 1581217)) (node (lf 1153027620231151776) (lf 122608700391460) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13282196222757368004648) (lf 1098986069003108372) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 11342585993) (lf 3473761) (lf 11342585993) (lf 11342585993)) (node (lf 102816082665643) (lf 756690507627036700) (lf 102816082665643) (lf 102816082665643)) (node (lf 43435743043599) (lf 1062954527366152242) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129722695761) (lf 1098981670956531748) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10035389073414974177288) (lf 963859940119330832) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3825623077) (lf 119858310889516) (lf 3825623077) (lf 3825623077)) (node (lf 66526963769431) (lf 1044909887320260616) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056315) (lf 8707908129171172032550) (lf 2056315) (lf 2056315))) (node (node (lf 12550627475) (lf 963870386754863158) (lf 12550627475) (lf 12550627475)) (node (lf 103916399648939) (lf 1015928) (lf 103916399648939) (lf 103916399648939)) (node (lf 9445746397716005191840) (lf 9395896332) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3227907) (lf 13288210502) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204363) (lf 3506497) (lf 1204363) (lf 1204363)) (node (lf 30239724216359) (lf 131952335093872) (lf 30239724216359) (lf 30239724216359)) (node (lf 1876165) (lf 1004413778718703654) (lf 1876165) (lf 1876165)) (node (lf 16846266603) (lf 972868784883023908) (lf 16846266603) (lf 16846266603))) (node (node (lf 7453250302387237781643) (lf 3309933) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926403964965) (lf 119857237147676) (lf 59926403964965) (lf 59926403964965)) (node (lf 1513271053890756624) (lf 1004421477447696454) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 8255348851) (lf 1062964968028782628) (lf 8255348851) (lf 8255348851))) (node (node (lf 12013723795) (lf 927831143905607708) (lf 12013723795) (lf 12013723795)) (node (lf 7852236837) (lf 11677925422) (lf 7852236837) (lf 7852236837)) (node (lf 138003542139083) (lf 107761266884616) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658419804) (lf 6936804527508742930474) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127663781805736280076) (lf 963877535123947578) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738222026781) (lf 14966390792) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990891) (lf 8560262104693537964044) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 15838576720) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630814725) (lf 3195211) (lf 4630814725) (lf 4630814725)) (node (lf 8486322021408760414342) (lf 7084306408210998558736) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12175328519692063694914) (lf 14966784056) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429734148749317144620) (lf 12616957988) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11610988683) (lf 3539321) (lf 11610988683) (lf 11610988683)) (node (lf 129753983303820) (lf 774711503206318120) (lf 129753983303820) (lf 129753983303820)) (node (lf 14564352197) (lf 134155384815696) (lf 14564352197) (lf 14564352197)) (node (lf 9224480056519836713138) (lf 8707628905994274553894) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237127) (lf 864783498371137576) (lf 1237127) (lf 1237127)) (node (lf 135802102669491) (lf 12483264570) (lf 135802102669491) (lf 135802102669491)) (node (lf 1567320846489067548) (lf 8707754990291166740488) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 2105567) (lf 118759201898546) (lf 2105567) (lf 2105567))) (node (node (lf 221199) (lf 1008911880586788928) (lf 221199) (lf 221199)) (node (lf 8389107741) (lf 1004400582834143244) (lf 8389107741) (lf 8389107741)) (node (lf 7852564517) (lf 134148203511828) (lf 7852564517) (lf 7852564517)) (node (lf 3473693) (lf 828760193340211250) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208351879) (lf 3277139) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160359) (lf 123154966773776) (lf 128105521160359) (lf 128105521160359)) (node (lf 14832722061) (lf 15570821224) (lf 14832722061) (lf 14832722061)) (node (lf 7584210991) (lf 972875381952888868) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301985295) (lf 94568939282476) (lf 5301985295) (lf 5301985295)) (node (lf 8781505959233624260750) (lf 981877086065737768) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106587207) (lf 801715503818244104) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781975) (lf 7453313359374526644262) (lf 16577781975) (lf 16577781975))) (node (node (lf 118757994446984) (lf 927836092177694764) (lf 118757994446984) (lf 118757994446984)) (node (lf 4362543145) (lf 13825409102) (lf 4362543145) (lf 4362543145)) (node (lf 1827031) (lf 972854491231846412) (lf 1827031) (lf 1827031)) (node (lf 8658067553) (lf 107764756545596) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826967) (lf 16107724912) (lf 1826967) (lf 1826967)) (node (lf 1581247) (lf 105015977410580) (lf 1581247) (lf 1581247)) (node (lf 16577798375) (lf 15570108436) (lf 16577798375) (lf 16577798375)) (node (lf 3309863) (lf 9002857885863061717048) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 155655) (lf 3522871) (lf 9003002003250161090620) (lf 155655)) (node (lf 15101075617) (lf 1008926174237950042) (lf 15101075617) (lf 15101075617)) (node (lf 614467) (lf 122609640030244) (lf 614467) (lf 614467)) (node (lf 1080992019110461608) (lf 990910671452045332) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5033271307) (lf 3162467) (lf 5033271307) (lf 5033271307)) (node (lf 129204227498123) (lf 8264916049926136627228) (lf 129204227498123) (lf 129204227498123)) (node (lf 113813078204559) (lf 1004421476508172344) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323209296) (lf 909835981346619428) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 79724190736521) (lf 89619862323216) (lf 79724190736521) (lf 79724190736521)) (node (lf 4094058517) (lf 11543740460) (lf 4094058517) (lf 4094058517)) (node (lf 1777879) (lf 8560036922513145774088) (lf 1777879) (lf 1777879)) (node (lf 8255332411) (lf 103365502009386) (lf 8255332411) (lf 8255332411))) (node (node (lf 14698373275) (lf 1008913531129298998) (lf 14698373275) (lf 14698373275)) (node (lf 138001394393259) (lf 1080987063925211232) (lf 138001394393259) (lf 138001394393259)) (node (lf 876647) (lf 127552744914956) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 129755660517446) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597587) (lf 3195205) (lf 1597587) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 6198808649475800924176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736550504384708614) (lf 1004423674323501094) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943787) (lf 1098969576328445988) (lf 16040943787) (lf 16040943787))) (node (node (lf 24740957921293) (lf 3408241) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538124849165) (lf 10469998620) (lf 33538124849165) (lf 33538124849165)) (node (lf 12470404365078690807826) (lf 122609103142986) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8255332403) (lf 1062968266563715108) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161436819) (lf 1008895937198424092) (lf 14161436819) (lf 14161436819)) (node (lf 11363716799950966112276) (lf 113261912113206) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 9224371956933029675210) (lf 127552476479496) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852565098911132447113276) (lf 9002857878166480322602) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 103914654638221) (lf 1080966176089964602) (lf 103914654638221) (lf 103914654638221)) (node (lf 8389107771) (lf 1004410478170505224) (lf 8389107771) (lf 8389107771)) (node (lf 1990819) (lf 93461307228180) (lf 1990819) (lf 1990819)) (node (lf 3408145) (lf 129756465823826) (lf 3408145) (lf 3408145)))) (node (node (node (lf 107761535877253) (lf 3342667) (lf 107761535877253) (lf 107761535877253)) (node (lf 22542605918217) (lf 756683910557270032) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698537163) (lf 13154902084) (lf 14698537163) (lf 14698537163)) (node (lf 16175177963) (lf 655396) (lf 16175177963) (lf 16175177963))) (node (node (lf 10537279629) (lf 3391869) (lf 10537279629) (lf 10537279629)) (node (lf 25841409253391) (lf 102265856147496) (lf 25841409253391) (lf 25841409253391)) (node (lf 16443400389) (lf 1099000918718709842) (lf 16443400389) (lf 16443400389)) (node (lf 8389599349) (lf 107763280150566) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429642899) (lf 13087604776) (lf 14429642899) (lf 14429642899)) (node (lf 7010591510958326464662) (lf 123158187999296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853149) (lf 9395404812) (lf 14832853149) (lf 14832853149)) (node (lf 2056415) (lf 134152364916786) (lf 2056415) (lf 2056415))) (node (node (lf 86441664369572614215221262) (lf 105564056027200) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 103916399599773) (lf 105012756348940) (lf 103916399599773) (lf 103916399599773)) (node (lf 15638241477) (lf 801734195516096532) (lf 15638241477) (lf 15638241477)) (node (lf 3408159) (lf 846774591849726002) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13356032135) (lf 3178841) (lf 13356032135) (lf 13356032135)) (node (lf 127555698237606) (lf 8265123208911926280208) (lf 127555698237606) (lf 127555698237606)) (node (lf 15906414733) (lf 16376127604) (lf 15906414733) (lf 15906414733)) (node (lf 16175194347) (lf 909828284765110308) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892722831) (lf 123156241842243) (lf 13892722831) (lf 13892722831)) (node (lf 3959840787) (lf 95669054717996) (lf 3959840787) (lf 3959840787)) (node (lf 47834326425623) (lf 1062924286098046984) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440393833) (lf 8707691956389057855526) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 118759605141640) (lf 1080958479508570156) (lf 118759605141640) (lf 118759605141640)) (node (lf 106115288719529) (lf 131955757547606) (lf 106115288719529) (lf 106115288719529)) (node (lf 70925010313305) (lf 6789149493632830849036) (lf 70925010313305) (lf 70925010313305)) (node (lf 8658034753) (lf 115461338054716) (lf 8658034753) (lf 8658034753))) (node (node (lf 1318945) (lf 1335420) (lf 1318945) (lf 1318945)) (node (lf 1581121) (lf 12818448404) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 882803388063301652) (lf 16040911015) (lf 16040911015)) (node (lf 3457321) (lf 7969903268128231079992) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1138821) (lf 3473723) (lf 1044953867785797712) (lf 1138821)) (node (lf 352291) (lf 119857707188314) (lf 352291) (lf 352291)) (node (lf 1663171) (lf 134155384815652) (lf 1663171) (lf 1663171)) (node (lf 131957033566376) (lf 11140382756) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 10403029131) (lf 3342691) (lf 10403029131) (lf 10403029131)) (node (lf 6862972516324592599178) (lf 7084387479601361141788) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1071978770998018190) (lf 1099000917242314812) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1153054011731837160) (lf 945866977925742628) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 87970662170764) (lf 774708756574732316) (lf 87970662170764) (lf 87970662170764)) (node (lf 7852154901) (lf 1008900882853265452) (lf 7852154901) (lf 7852154901)) (node (lf 51133398278219) (lf 7231889363602151653384) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250203) (lf 11409162282) (lf 16846250203) (lf 16846250203))) (node (node (lf 51129237069837) (lf 107214598504502) (lf 51129237069837) (lf 51129237069837)) (node (lf 7010609527555859234970) (lf 122606687084582) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925349) (lf 7969822179145682452492) (lf 1925349) (lf 1925349)) (node (lf 3178761) (lf 120959835799626) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 1409359877) (lf 1409359877)) (node (lf 127005338443943) (lf 7084252365015470014480) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035945575865442498) (lf 860285396771553322) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9224444023324234301610) (lf 846770192460890148) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887652997286160605194) (lf 3539313) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11068532865973856059428) (lf 6715389554328785485864) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 16309215443) (lf 1062972121162809418) (lf 16309215443) (lf 16309215443)) (node (lf 16846332147) (lf 1062977062656868388) (lf 16846332147) (lf 16846332147))) (node (node (lf 1243008891726479364) (lf 89620667629596) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 65424633258023) (lf 12214796342) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956382669815962) (lf 801715505831755784) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056879) (lf 1062942977796210730) (lf 1056879) (lf 1056879))) (node (node (lf 990895282853224602) (lf 107214866972730) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4362575917) (lf 105012487913480) (lf 4362575917) (lf 4362575917)) (node (lf 7315726437) (lf 107756703219732) (lf 7315726437) (lf 7315726437)) (node (lf 3178773) (lf 134154915053656) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4764803079) (lf 3490127) (lf 4764803079) (lf 4764803079)) (node (lf 57727112241161) (lf 95667175669776) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698504331) (lf 13557555274) (lf 14698504331) (lf 14698504331)) (node (lf 132507057823917) (lf 15570108452) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11610988677) (lf 3539325) (lf 11610988677) (lf 11610988677)) (node (lf 96218744414351) (lf 113260972589096) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443482309) (lf 630578715964833800) (lf 16443482309) (lf 16443482309)) (node (lf 8121147507) (lf 118758396592166) (lf 8121147507) (lf 8121147507))) (node (node (lf 12416376969) (lf 1080971124227833896) (lf 12416376969) (lf 12416376969)) (node (lf 9076653868811560468630) (lf 8265105220901695832128) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810589) (lf 9395535884) (lf 1810589) (lf 1810589)) (node (lf 2023615) (lf 111063023042616) (lf 2023615) (lf 2023615))) (node (node (lf 1564833) (lf 14362632278) (lf 1564833) (lf 1564833)) (node (lf 105565801365660) (lf 12818087956) (lf 105565801365660) (lf 105565801365660)) (node (lf 1892455) (lf 12616957972) (lf 1892455) (lf 1892455)) (node (lf 3522847) (lf 9002902918560800620594) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1188959098322862084) (lf 3490139) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 127555698237576) (lf 1080943083728535568) (lf 127555698237576) (lf 127555698237576)) (node (lf 129755929673868) (lf 882810542271004722) (lf 129755929673868) (lf 129755929673868)) (node (lf 16040943823) (lf 990893079265738788) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892706439) (lf 756694357259911184) (lf 13892706439) (lf 13892706439)) (node (lf 133602945163411) (lf 7084387488397454164012) (lf 133602945163411) (lf 133602945163411)) (node (lf 119311441649815) (lf 9127100424) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528305946681) (lf 9002857875967457067046) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 6107144219) (lf 11678277678) (lf 6107144219) (lf 6107144219)) (node (lf 105565532897448) (lf 131956025983066) (lf 105565532897448) (lf 105565532897448)) (node (lf 106390194929471084095537184) (lf 765688907835981836) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 17248952545) (lf 129754989428796) (lf 17248952545) (lf 17248952545))) (node (node (lf 4362346513) (lf 981897979403911246) (lf 4362346513) (lf 4362346513)) (node (lf 11806492703664705601568) (lf 134155384815636) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 9076870068535266164902) (lf 1044932977064558612) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326251) (lf 1098979471933440056) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 1138823) (lf 1138823)) (node (lf 1466531) (lf 123158389522528) (lf 1466531) (lf 1466531)) (node (lf 178125514752004) (lf 1004400584578973734) (lf 178125514752004) (lf 178125514752004)) (node (lf 7315742795) (lf 891803990382395428) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624270987) (lf 3342697) (lf 13624270987) (lf 13624270987)) (node (lf 8633913991695749628042) (lf 8265006121918684200988) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62127843434513) (lf 909835989198389318) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753663541480) (lf 115454224498724) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 3422724115) (lf 837759151358033948) (lf 3422724115) (lf 3422724115)) (node (lf 3825508373) (lf 117659421818926) (lf 3825508373) (lf 3825508373)) (node (lf 104576584825608357357961242) (lf 8117333079141820743688) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732084845) (lf 129753781469226) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 51131384569877) (lf 12483584058) (lf 51131384569877) (lf 51131384569877)) (node (lf 9224227823600260169882) (lf 122604673597448) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925351) (lf 972854491232206860) (lf 1925351) (lf 1925351)) (node (lf 3293449) (lf 14093533264) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3260743) (lf 2483134469) (lf 2483134469)) (node (lf 127005875364007) (lf 8855139796094808195088) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466157489704943750) (lf 122606955659306) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930661) (lf 1062942977795899428) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 95117487743115) (lf 3408249) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739125901) (lf 8043555127638289121320) (lf 130303739125901) (lf 130303739125901)) (node (lf 16309182611) (lf 120959097602128) (lf 16309182611) (lf 16309182611)) (node (lf 16577880243) (lf 6936741474914936373286) (lf 16577880243) (lf 16577880243))) (node (node (lf 5838659591) (lf 774711505823563816) (lf 5838659591) (lf 5838659591)) (node (lf 93696104730989123407855638) (lf 119859250413626) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725718605853) (lf 8560117987306438590472) (lf 68725718605853) (lf 68725718605853)) (node (lf 115457138689183988937637950) (lf 107764085456946) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270363) (lf 13087801408) (lf 270363) (lf 270363)) (node (lf 68723839311917) (lf 1004393985764278284) (lf 68723839311917) (lf 68723839311917)) (node (lf 7852630117) (lf 115454224138260) (lf 7852630117) (lf 7852630117)) (node (lf 3326229) (lf 129757942218856) (lf 3326229) (lf 3326229)))) (node (node (node (lf 9597689991) (lf 3244369) (lf 9597689991) (lf 9597689991)) (node (lf 57728185999369) (lf 8265006115321614434320) (lf 57728185999369) (lf 57728185999369)) (node (lf 14832722117) (lf 14497079384) (lf 14832722117) (lf 14832722117)) (node (lf 1957999) (lf 846774590507466788) (lf 1957999) (lf 1957999))) (node (node (lf 3154255887) (lf 3506559) (lf 3154255887) (lf 3154255887)) (node (lf 855780147877691534) (lf 131952670539816) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134154915823812) (lf 7231754255613330292744) (lf 134154915823812) (lf 134154915823812)) (node (lf 7986896951) (lf 134151559610406) (lf 7986896951) (lf 7986896951))) (node (node (lf 14563942537) (lf 878301994438541356) (lf 14563942537) (lf 14563942537)) (node (lf 8120639543) (lf 117661569302606) (lf 8120639543) (lf 8120639543)) (node (lf 778327) (lf 882782497342259212) (lf 778327) (lf 778327)) (node (lf 9445859000902036996286) (lf 120958627840056) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564827) (lf 15033983072) (lf 1564827) (lf 1564827)) (node (lf 532543) (lf 1826836) (lf 532543) (lf 532543)) (node (lf 7986798631) (lf 655380) (lf 7986798631) (lf 7986798631)) (node (lf 3309861) (lf 9003056040948131495986) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9731907719) (lf 3318163) (lf 9731907719) (lf 9731907719)) (node (lf 58827831894059) (lf 92369446043676) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695823) (lf 1004418177570586674) (lf 1695823) (lf 1695823)) (node (lf 16040714415) (lf 891816085010481188) (lf 16040714415) (lf 16040714415))) (node (node (lf 44531361898509) (lf 864780748316999696) (lf 44531361898509) (lf 44531361898509)) (node (lf 1089971177395601554) (lf 864785694508711980) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798002144061571222) (lf 882780298319003656) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955258445950812216) (lf 972868784883367974) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10537361555) (lf 12215148598) (lf 10537361555) (lf 10537361555)) (node (lf 67623924949035) (lf 15033368672) (lf 67623924949035) (lf 67623924949035)) (node (lf 123709890961569) (lf 103363488743436) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162371) (lf 120959433146436) (lf 3162371) (lf 3162371))) (node (node (lf 10805813393) (lf 1080977173353726030) (lf 10805813393) (lf 10805813393)) (node (lf 141300197728417) (lf 1826852) (lf 141300197728417) (lf 141300197728417)) (node (lf 66528037642281) (lf 990893079265738772) (lf 66528037642281) (lf 66528037642281)) (node (lf 3457327) (lf 8707908139066776682552) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 90117) (lf 3408183) (lf 990895278289190972) (lf 90117)) (node (lf 1843361) (lf 1080981569252753494) (lf 1843361) (lf 1843361)) (node (lf 1153027620231119008) (lf 122608834625572) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 132506789404841) (lf 1098987168514752532) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 756683911430455428) (lf 3490145) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 96218878664843) (lf 7084324429206577840156) (lf 96218878664843) (lf 96218878664843)) (node (lf 100949364644900102929465358) (lf 1062972119552196658) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 111225898279995991999184976) (lf 1044942872669356068) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 10035389081661512728588) (lf 981874338628845584) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 3825623061) (lf 123156845821996) (lf 3825623061) (lf 3825623061)) (node (lf 189124053770326) (lf 1098953083654012936) (lf 189124053770326) (lf 189124053770326)) (node (lf 8389615707) (lf 9003056034351061729318) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111123) (lf 981884785264377910) (lf 14698111123) (lf 14698111123)) (node (lf 103916399648923) (lf 8855401038958056620110) (lf 103916399648923) (lf 103916399648923)) (node (lf 1153045214564941984) (lf 115458116829196) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3252619) (lf 118760544075846) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335435) (lf 3522881) (lf 1335435) (lf 1335435)) (node (lf 56628003282983) (lf 131954482577520) (lf 56628003282983) (lf 56628003282983)) (node (lf 1613957) (lf 122606687223846) (lf 1613957) (lf 1613957)) (node (lf 15906726091) (lf 990883183660941348) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155085) (lf 3342701) (lf 1155085) (lf 1155085)) (node (lf 33538124898317) (lf 123155772080156) (lf 33538124898317) (lf 33538124898317)) (node (lf 1728595) (lf 1062958376529264710) (lf 1728595) (lf 1728595)) (node (lf 7852679251) (lf 1098993765584617508) (lf 7852679251) (lf 7852679251))) (node (node (lf 14161207443) (lf 927848736091652124) (lf 14161207443) (lf 14161207443)) (node (lf 7852236821) (lf 11677958190) (lf 7852236821) (lf 7852236821)) (node (lf 138003407855819) (lf 9127460872) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658419772) (lf 8117396148228301717546) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 103914386186381) (lf 981886984287633466) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723839311931) (lf 860285394489851912) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925315) (lf 9002983962463372509196) (lf 1925315) (lf 1925315)) (node (lf 3293453) (lf 16375513168) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9463472261) (lf 3244363) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 92368640737296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175256455500754599946) (lf 12819333180) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429788193594314407980) (lf 13153894436) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 86321394720901) (lf 3187075) (lf 86321394720901) (lf 86321394720901)) (node (lf 1062952877763674252) (lf 95668786282536) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16443449555) (lf 1004421478253002834) (lf 16443449555) (lf 16443449555)) (node (lf 2007157) (lf 97867675353126) (lf 2007157) (lf 2007157))) (node (node (lf 1499287) (lf 11274616867) (lf 1499287) (lf 1499287)) (node (lf 101717107859607) (lf 113262583201856) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305051) (lf 8707773004689676255240) (lf 15101305051) (lf 15101305051)) (node (lf 2105535) (lf 120958225186866) (lf 2105535) (lf 2105535))) (node (node (lf 778267) (lf 1008911876090257472) (lf 778267) (lf 778267)) (node (lf 68723570745373) (lf 860288693293219852) (lf 68723570745373) (lf 68723570745373)) (node (lf 6778560549) (lf 11140382740) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 7969822200036403380274) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355835527) (lf 3293523) (lf 13355835527) (lf 13355835527)) (node (lf 128104447402121) (lf 131951059927056) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906463885) (lf 15571083368) (lf 15906463885) (lf 15906463885)) (node (lf 7449960495) (lf 1044932977064558628) (lf 7449960495) (lf 7449960495))) (node (node (lf 9731956875) (lf 102265520676922) (lf 9731956875) (lf 9731956875)) (node (lf 1466419) (lf 8855446054063609479208) (lf 1466419) (lf 1466419)) (node (lf 48934106587159) (lf 828737101985120264) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577781943) (lf 7969822193439333613606) (lf 16577781943) (lf 16577781943))) (node (node (lf 118759605141654) (lf 963864889196724268) (lf 118759605141654) (lf 118759605141654)) (node (lf 8120705081) (lf 13825441870) (lf 8120705081) (lf 8120705081)) (node (lf 1827023) (lf 1044912086343516172) (lf 1827023) (lf 1827023)) (node (lf 8658067521) (lf 108864268189756) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564815) (lf 1335416) (lf 1564815) (lf 1564815)) (node (lf 1564859) (lf 107764957872148) (lf 1564859) (lf 1564859)) (node (lf 15638257863) (lf 15838576660) (lf 15638257863) (lf 15638257863)) (node (lf 3326247) (lf 8560172056890246201400) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 155659) (lf 3359035) (lf 8707908145663846449220) (lf 155659)) (node (lf 1335331) (lf 1008926176385433690) (lf 1335331) (lf 1335331)) (node (lf 680003) (lf 122610042732580) (lf 680003) (lf 680003)) (node (lf 1080992019110461608) (lf 1098997064119549972) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 2885902347) (lf 3228003) (lf 2885902347) (lf 2885902347)) (node (lf 102816082649227) (lf 774704906136551452) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071978770998051014) (lf 1099000916973879352) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13577380161132188991568) (lf 945864778902454308) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 88520417976457) (lf 89619862355984) (lf 88520417976457) (lf 88520417976457)) (node (lf 7852236851) (lf 8265123224305089069100) (lf 7852236851) (lf 7852236851)) (node (lf 15101272279) (lf 8707610875103090622472) (lf 15101272279) (lf 15101272279)) (node (lf 8255135803) (lf 107763548586026) (lf 8255135803) (lf 8255135803))) (node (node (lf 8043618171440365453450) (lf 1080963977066709046) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001394393243) (lf 1080987064193646688) (lf 138001394393243) (lf 138001394393243)) (node (lf 942187) (lf 129751768203276) (lf 942187) (lf 942187)) (node (lf 3318163) (lf 134153707094086) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 6420169578360718196752) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023109831) (lf 1062972118746890278) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250187) (lf 11408850980) (lf 16846250187) (lf 16846250187))) (node (node (lf 80999653353768227677749252) (lf 3457393) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59927477723173) (lf 8043708243428550230044) (lf 59927477723173) (lf 59927477723173)) (node (lf 12470512451469747699730) (lf 1004418179181199434) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7718199347) (lf 1098997064119549988) (lf 7718199347) (lf 7718199347))) (node (node (lf 945853788618670227) (lf 1008913529384468508) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1499191) (lf 117659958689846) (lf 1499191) (lf 1499191)) (node (lf 8191345281055680184474) (lf 129751499767816) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792886373586534460) (lf 8707755008982864412714) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 121508719730829) (lf 1080971125435793466) (lf 121508719730829) (lf 121508719730829)) (node (lf 33539064438813) (lf 891817738707189768) (lf 33539064438813) (lf 33539064438813)) (node (lf 1597603) (lf 294932) (lf 1597603) (lf 1597603)) (node (lf 3457297) (lf 134154512400466) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1105927) (lf 3359055) (lf 1105927) (lf 1105927)) (node (lf 57727112241189) (lf 94567664025616) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772278987) (lf 14966882372) (lf 15772278987) (lf 15772278987)) (node (lf 132507057873069) (lf 14093533220) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11611021453) (lf 3416479) (lf 11611021453) (lf 11611021453)) (node (lf 61026049810471) (lf 105564391079976) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832836805) (lf 1004423677678944344) (lf 14832836805) (lf 14832836805)) (node (lf 8389566565) (lf 108862791794726) (lf 8389566565) (lf 8389566565))) (node (node (lf 12282159239) (lf 981877088682983464) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925158) (lf 131954281152576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853149) (lf 882782497342128140) (lf 14832853149) (lf 14832853149)) (node (lf 2056383) (lf 103366441533496) (lf 2056383) (lf 2056383))) (node (node (lf 1319067) (lf 13825761358) (lf 1319067) (lf 1319067)) (node (lf 106115557073053) (lf 1004418175020449804) (lf 106115557073053) (lf 106115557073053)) (node (lf 16443613413) (lf 1098971775351734292) (lf 16443613413) (lf 16443613413)) (node (lf 3440927) (lf 8117414167024857743410) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7305658333200028598407) (lf 3277145) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 127554691580040) (lf 981863891657768976) (lf 127554691580040) (lf 127554691580040)) (node (lf 15906611341) (lf 16376389748) (lf 15906611341) (lf 15906611341)) (node (lf 16175194343) (lf 101160438923300) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222795) (lf 131952334995523) (lf 11745222795) (lf 11745222795)) (node (lf 63225878437907) (lf 7084369473998944649260) (lf 63225878437907) (lf 63225878437907)) (node (lf 103366625961301253300994070) (lf 1098953083653881864) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528440295513) (lf 9002839861568947552294) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1269787) (lf 94568939716652) (lf 1269787) (lf 1269787)) (node (lf 12953526455) (lf 14362280022) (lf 12953526455) (lf 12953526455)) (node (lf 53332555800609) (lf 8560036924712169029644) (lf 53332555800609) (lf 53332555800609)) (node (lf 8657969249) (lf 118759872987196) (lf 8657969249) (lf 8657969249))) (node (node (lf 2214830097) (lf 1015875) (lf 2214830097) (lf 2214830097)) (node (lf 11806208975238779568160) (lf 14965932052) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577781959) (lf 891810587452260372) (lf 16577781959) (lf 16577781959)) (node (lf 3162411) (lf 8560199078488010473528) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 1044956066809086032) (lf 1204357)) (node (lf 417827) (lf 1080987066810892384) (lf 417827) (lf 417827)) (node (lf 1728707) (lf 1004396186532397094) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 801731996492808228) (lf 1925227) (lf 1925227))) (node (node (lf 11476770955) (lf 3506535) (lf 11476770955) (lf 11476770955)) (node (lf 8633913991695816810658) (lf 102265050841116) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8781650092016033906830) (lf 891820491177246788) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153054011731837160) (lf 972888576092618788) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 87970662170760) (lf 878296495806578716) (lf 87970662170760) (lf 87970662170760)) (node (lf 4094107685) (lf 1080958476622889004) (lf 4094107685) (lf 4094107685)) (node (lf 67626206978123) (lf 7305676339897124077576) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846250171) (lf 118758665027626) (lf 16846250171) (lf 16846250171))) (node (node (lf 51129505521685) (lf 100066497888310) (lf 51129505521685) (lf 51129505521685)) (node (lf 9224227824150620029098) (lf 860264503768612872) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990885) (lf 8560117989505461846028) (lf 1990885) (lf 1990885)) (node (lf 3211529) (lf 127556905664586) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 2483101701) (lf 2483101701)) (node (lf 100616656707719) (lf 85771570872336) (lf 100616656707719) (lf 100616656707719)) (node (lf 963883583311200390) (lf 1004400584847409194) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1941613) (lf 891806189405683748) (lf 1941613) (lf 1941613))) (node (node (lf 9887652997285959254020) (lf 3424627) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11068532865973856059404) (lf 7084324435803647606824) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 14430134419) (lf 115461539381328) (lf 14430134419) (lf 14430134419)) (node (lf 16443662547) (lf 1099005860212703268) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237015) (lf 107212853674012) (lf 1237015) (lf 1237015)) (node (lf 65424633258007) (lf 12214829110) (lf 65424633258007) (lf 65424633258007)) (node (lf 1810525) (lf 8707664918298619166728) (lf 1810525) (lf 1810525)) (node (lf 1007735) (lf 8707836073776157229098) (lf 1007735) (lf 1007735))) (node (node (lf 8117414157133615939724) (lf 12885426211) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4362575901) (lf 1004418174752014344) (lf 4362575901) (lf 4362575901)) (node (lf 7852597349) (lf 108856349065236) (lf 7852597349) (lf 7852597349)) (node (lf 3227925) (lf 127558113624156) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2617434119) (lf 3539279) (lf 2617434119) (lf 2617434119)) (node (lf 31338833158153) (lf 100065222246416) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772246155) (lf 1564752) (lf 15772246155) (lf 15772246155)) (node (lf 16175177901) (lf 15838576676) (lf 16175177901) (lf 16175177901))) (node (node (lf 11611119757) (lf 3359103) (lf 11611119757) (lf 11611119757)) (node (lf 131403384971431) (lf 117659019165736) (lf 131403384971431) (lf 131403384971431)) (node (lf 1098999269854691524) (lf 630578717038575624) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 8121147479) (lf 120957419880486) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563860617) (lf 92369916493864) (lf 14563860617) (lf 14563860617)) (node (lf 1515577) (lf 8265123235300205346880) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 801717702841630732) (lf 1826911) (lf 1826911)) (node (lf 1958111) (lf 12348686392) (lf 1958111) (lf 1958111))) (node (node (lf 1826977) (lf 14362894422) (lf 1826977) (lf 1826977)) (node (lf 864795044787617948) (lf 14965571604) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7047274567) (lf 13153894420) (lf 7047274567) (lf 7047274567)) (node (lf 3178789) (lf 8117540267814424346674) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740061023700435124228) (lf 3539291) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1400875) (lf 79173159682064) (lf 1400875) (lf 1400875)) (node (lf 129757137682572) (lf 1004410480989077554) (lf 129757137682572) (lf 129757137682572)) (node (lf 16040943791) (lf 1044936275599491108) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892968591) (lf 774708755769425936) (lf 13892968591) (lf 13892968591)) (node (lf 133603213598867) (lf 102266124582956) (lf 133603213598867) (lf 133603213598867)) (node (lf 118211661586583) (lf 801715503818375176) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926621024345) (lf 8560172046994641551398) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 3959644179) (lf 837769597188259894) (lf 3959644179) (lf 3959644179)) (node (lf 1531963) (lf 14630715482) (lf 1531963) (lf 1531963)) (node (lf 106390194929471084095471648) (lf 7969759128750899150860) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17248952513) (lf 134153036005436) (lf 17248952513) (lf 17248952513))) (node (node (lf 6509830161) (lf 1008919577168183374) (lf 6509830161) (lf 6509830161)) (node (lf 11806492703664705568800) (lf 122606686879780) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1908841) (lf 1098976173398310932) (lf 1908841) (lf 1908841)) (node (lf 3391789) (lf 8560262128882793775160) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 1204359) (lf 1204359)) (node (lf 3020234789) (lf 123156242071648) (lf 3020234789) (lf 3020234789)) (node (lf 1459221259480481796) (lf 1004406082137194534) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742763) (lf 909818389160312868) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476885643) (lf 3178861) (lf 11476885643) (lf 11476885643)) (node (lf 1417261) (lf 864776898684125212) (lf 1417261) (lf 1417261)) (node (lf 62128917192721) (lf 1004413780866187334) (lf 62128917192721) (lf 62128917192721)) (node (lf 140753663525096) (lf 118753162035236) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 5570207763) (lf 864780749122306076) (lf 5570207763) (lf 5570207763)) (node (lf 7852204069) (lf 119858445107246) (lf 7852204069) (lf 7852204069)) (node (lf 104576584825608357357895706) (lf 97865662087176) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732019293) (lf 134151828045866) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 51131384569869) (lf 927843788759089210) (lf 51131384569869) (lf 51131384569869)) (node (lf 1548349) (lf 1004393985495842824) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 990868890010124300) (lf 1990887) (lf 1990887)) (node (lf 3326217) (lf 14496235600) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3293511) (lf 4630618117) (lf 4630618117)) (node (lf 6715398561535624495238) (lf 702640714760290320) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663051) (lf 1062972119015325738) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 1098971775351734308) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731940491) (lf 3424633) (lf 9731940491) (lf 9731940491)) (node (lf 130304812884109) (lf 8264916056523206393896) (lf 130304812884109) (lf 130304812884109)) (node (lf 133605092909203) (lf 122610311200848) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315731) (lf 7305676356389798494246) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838921751) (lf 819747502097350696) (lf 5838921751) (lf 5838921751)) (node (lf 93696104730989123407757334) (lf 123157785346106) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057693) (lf 9002839845076273135624) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105595) (lf 108863597101106) (lf 2105595) (lf 2105595))) (node (node (lf 270359) (lf 927847087293972544) (lf 270359) (lf 270359)) (node (lf 68723839311901) (lf 860280996711710732) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693637) (lf 118753161674772) (lf 7315693637) (lf 7315693637)) (node (lf 3326231) (lf 134155988795496) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10134560903) (lf 3342673) (lf 10134560903) (lf 10134560903)) (node (lf 10920940896786378440740) (lf 113259361976336) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 15906463941) (lf 14967046232) (lf 15906463941) (lf 15906463941)) (node (lf 7584211051) (lf 882803388063301668) (lf 7584211051) (lf 7584211051))) (node (node (lf 5301739535) (lf 3539327) (lf 5301739535) (lf 5301739535)) (node (lf 1071961176664260774) (lf 11275272232) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134155184259268) (lf 8559919828922833928200) (lf 134155184259268) (lf 134155184259268)) (node (lf 7986667575) (lf 6936777503711955402790) (lf 7986667575) (lf 7986667575))) (node (node (lf 14564139169) (lf 837764099630121004) (lf 14564139169) (lf 14564139169)) (node (lf 35737953558569) (lf 119860592590926) (lf 35737953558569) (lf 35737953558569)) (node (lf 778319) (lf 891789696731217932) (lf 778319) (lf 778319)) (node (lf 2105473) (lf 127555697705016) (lf 2105473) (lf 2105473))) (node (node (lf 1826971) (lf 16107044899) (lf 1826971) (lf 1826971)) (node (lf 516155) (lf 105015306240020) (lf 516155) (lf 516155)) (node (lf 6912794663) (lf 14093533204) (lf 6912794663) (lf 6912794663)) (node (lf 3326245) (lf 7231970454783723536440) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11342520455) (lf 3375457) (lf 11342520455) (lf 11342520455)) (node (lf 90068884532267570048622626) (lf 8043537106642709839900) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 44535523139655) (lf 1004421476105519154) (lf 44535523139655) (lf 44535523139655)) (node (lf 8855513644349823500462) (lf 103359462211620) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 44531361882121) (lf 10939924496) (lf 44531361882121) (lf 44531361882121)) (node (lf 1089973376418857106) (lf 864785694777147436) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9076798002144061472918) (lf 891787497707962376) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643491687329514818043960) (lf 1062940778772955174) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10537361547) (lf 13087719478) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124558541550665770) (lf 15033401440) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 141302345441441) (lf 107761535320076) (lf 141302345441441) (lf 141302345441441)) (node (lf 3187075) (lf 127556503011396) (lf 3187075) (lf 3187075))) (node (node (lf 12953329821) (lf 113262784872526) (lf 12953329821) (lf 12953329821)) (node (lf 869299194305118368) (lf 122607492284452) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13282196226605860044900) (lf 103359462211604) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3506479) (lf 9003056044246666379320) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 548869) (lf 3424567) (lf 1098981670956695612) (lf 548869)) (node (lf 12953329809) (lf 117660831383638) (lf 12953329809) (lf 12953329809)) (node (lf 565315) (lf 122609103093796) (lf 565315) (lf 565315)) (node (lf 132506789388457) (lf 120952453726228) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1138699) (lf 3514795) (lf 1138699) (lf 1138699)) (node (lf 102815948431499) (lf 94568469331996) (lf 102815948431499) (lf 102815948431499)) (node (lf 100949364644900102929432590) (lf 1099000916571226162) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577312605488510992464) (lf 1062957271447273508) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10035389081661512728584) (lf 1008895936393117712) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 7852204083) (lf 131952938975276) (lf 7852204083) (lf 7852204083)) (node (lf 189124053827673) (lf 91268592222216) (lf 189124053827673) (lf 189124053827673)) (node (lf 8389615675) (lf 97867943788586) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627467) (lf 981891933365026870) (lf 12550627467) (lf 12550627467)) (node (lf 138001394393267) (lf 8265123247394833252438) (lf 138001394393267) (lf 138001394393267)) (node (lf 1153045214564909216) (lf 118756651761676) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3260675) (lf 120959567364166) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597579) (lf 3547567) (lf 1597579) (lf 1597579)) (node (lf 56628540203047) (lf 10939760760) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 1004418176765280294) (lf 1630279) (lf 1630279)) (node (lf 15906726059) (lf 1044926379994693668) (lf 15906726059) (lf 15906726059))) (node (node (lf 15944059559947) (lf 3285391) (lf 15944059559947) (lf 15944059559947)) (node (lf 59927477723179) (lf 131951865233436) (lf 59927477723179) (lf 59927477723179)) (node (lf 63228026216531) (lf 1062972120894373958) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986896979) (lf 990910671452045348) (lf 7986896979) (lf 7986896979))) (node (node (lf 12013756563) (lf 963877533110681628) (lf 12013756563) (lf 12013756563)) (node (lf 7852040213) (lf 105565330604086) (lf 7852040213) (lf 7852040213)) (node (lf 120410684874907) (lf 118756383326216) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658288700) (lf 8117414162626811232298) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506572230797) (lf 981891933633462330) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094124077) (lf 860290892048072712) (lf 4094124077) (lf 4094124077)) (node (lf 1925283) (lf 9003056020057410568204) (lf 1925283) (lf 1925283)) (node (lf 3326221) (lf 120960372670546) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221568645) (lf 3260747) (lf 13221568645) (lf 13221568645)) (node (lf 1384489) (lf 8264898028930557345808) (lf 1384489) (lf 1384489)) (node (lf 12175328513094792527882) (lf 12617244732) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788191944845590572) (lf 13288128548) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 95117487743109) (lf 3219847) (lf 95117487743109) (lf 95117487743109)) (node (lf 129754989961356) (lf 7084369471799921393704) (lf 129754989961356) (lf 129754989961356)) (node (lf 14832787653) (lf 1004423677276291154) (lf 14832787653) (lf 14832787653)) (node (lf 8121131123) (lf 101166210285606) (lf 8121131123) (lf 8121131123))) (node (node (lf 1761431) (lf 11275624488) (lf 1761431) (lf 1761431)) (node (lf 135802102669479) (lf 117660629778496) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305051) (lf 1062924286098538504) (lf 15101305051) (lf 15101305051)) (node (lf 2056439) (lf 127555295051826) (lf 2056439) (lf 2056439))) (node (node (lf 188431) (lf 1080969474624847936) (lf 188431) (lf 188431)) (node (lf 106115557187757) (lf 1004411577950584844) (lf 106115557187757) (lf 106115557187757)) (node (lf 15906709733) (lf 1044926379994693652) (lf 15906709733) (lf 15906709733)) (node (lf 3522845) (lf 8117396152626348228658) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208417415) (lf 3342675) (lf 11208417415) (lf 11208417415)) (node (lf 128105521160329) (lf 9664659472) (lf 128105521160329) (lf 128105521160329)) (node (lf 15906611397) (lf 15839256684) (lf 15906611397) (lf 15906611397)) (node (lf 7449927727) (lf 1098976173398310948) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731956871) (lf 105564055560256) (lf 9731956871) (lf 9731956871)) (node (lf 3959873587) (lf 1008898683561574440) (lf 3959873587) (lf 3959873587)) (node (lf 65426915254343) (lf 882780298318872584) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577650871) (lf 8117396146029278461990) (lf 16577650871) (lf 16577650871))) (node (node (lf 118759605059720) (lf 981879287706239020) (lf 118759605059720) (lf 118759605059720)) (node (lf 8120639529) (lf 119861129461846) (lf 8120639529) (lf 8120639529)) (node (lf 1843297) (lf 1098955282677268492) (lf 1843297) (lf 1843297)) (node (lf 8658034801) (lf 111063291478076) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826959) (lf 1597560) (lf 1826959) (lf 1826959)) (node (lf 1564855) (lf 122608700391444) (lf 1564855) (lf 1564855)) (node (lf 15638257831) (lf 16375513108) (lf 15638257831) (lf 15638257831)) (node (lf 3375401) (lf 8560181064089500958776) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 9003056050843736145988) (lf 77978150488493595035746308)) (node (lf 303139) (lf 1080983768276009050) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 122610311200804) (lf 1614019) (lf 1614019)) (node (lf 128108541542568) (lf 1044956066809085972) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 5033517067) (lf 3260771) (lf 5033517067) (lf 5033517067)) (node (lf 129205167055019) (lf 95667980976156) (lf 129205167055019) (lf 129205167055019)) (node (lf 999912930287337614) (lf 1004410481660166204) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 132507192107241) (lf 1062958370958917668) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 720655664502898824) (lf 756694358065217564) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 3422855189) (lf 981879285088993324) (lf 3422855189) (lf 3422855189)) (node (lf 1843417) (lf 93467615510536) (lf 1843417) (lf 1843417)) (node (lf 16846315739) (lf 108863060230186) (lf 16846315739) (lf 16846315739))) (node (node (lf 1286173) (lf 1080971125167358006) (lf 1286173) (lf 1286173)) (node (lf 102816351084699) (lf 131949717815408) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 134149814779916) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326211) (lf 13556645962) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1089541) (lf 3260741) (lf 1089541) (lf 1089541)) (node (lf 100617059377319) (lf 6715317483540607893520) (lf 100617059377319) (lf 100617059377319)) (node (lf 118211393151111) (lf 1099000915765919782) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250155) (lf 801734195516096548) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887580933094851559428) (lf 3482023) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 59926403915789) (lf 1008892086491807772) (lf 59926403915789) (lf 59926403915789)) (node (lf 12470512453668770955282) (lf 1004421477716131914) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 111830139851395719213236274) (lf 1044956066809085988) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1946329107) (lf 1080953531236483100) (lf 1946329107) (lf 1946329107)) (node (lf 31339772796967) (lf 123157516910646) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956933029675162) (lf 134149546344456) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056891) (lf 8707773023381373927466) (lf 1056891) (lf 1056891))) (node (node (lf 846764701413228684) (lf 107214866939962) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 68723570860077) (lf 1004411577682149384) (lf 68723570860077) (lf 68723570860077)) (node (lf 8929278100447367282850) (lf 97859890610196) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490065) (lf 127557845188696) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1543577607) (lf 3408207) (lf 1543577607) (lf 1543577607)) (node (lf 31338833174537) (lf 774698308798349328) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893197963) (lf 13289119814) (lf 13893197963) (lf 13893197963)) (node (lf 15906726061) (lf 14496235556) (lf 15906726061) (lf 15906726061))) (node (node (lf 95118293049477) (lf 3441021) (lf 95118293049477) (lf 95118293049477)) (node (lf 11142328850567594852366) (lf 8265006128515753967656) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16443482329) (lf 1062972122102333528) (lf 16443482329) (lf 16443482329)) (node (lf 16443654372) (lf 111061815083046) (lf 16443654372) (lf 16443654372))) (node (node (lf 14429642887) (lf 1008898686447255592) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361651925142) (lf 12885884992) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843421) (lf 76971182817292) (lf 1843421) (lf 1843421)) (node (lf 2023663) (lf 107764488110136) (lf 2023663) (lf 2023663))) (node (node (lf 1319063) (lf 13826023502) (lf 1319063) (lf 1319063)) (node (lf 864795044787617948) (lf 1004421473555382284) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15906676933) (lf 11945787412) (lf 15906676933) (lf 15906676933)) (node (lf 3473695) (lf 9002857882564526833714) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1122313) (lf 3359067) (lf 1122313) (lf 1122313)) (node (lf 1044936279962468488) (lf 981863891926204432) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 129757137682628) (lf 860288695843356722) (lf 129757137682628) (lf 129757137682628)) (node (lf 16175194319) (lf 945857082320945188) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892706443) (lf 10939760707) (lf 13892706443) (lf 13892706443)) (node (lf 102816619585683) (lf 100067101294636) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311441748167) (lf 747672307484622856) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528306077785) (lf 8117414160427787976742) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1946378259) (lf 107213927415852) (lf 1946378259) (lf 1946378259)) (node (lf 12416639145) (lf 14362312790) (lf 12416639145) (lf 12416639145)) (node (lf 70925010280529) (lf 93467883945996) (lf 70925010280529) (lf 70925010280529)) (node (lf 8657969217) (lf 120958896275516) (lf 8657969217) (lf 8657969217))) (node (node (lf 4362346525) (lf 1597564) (lf 4362346525) (lf 4362346525)) (node (lf 11806492703664705601592) (lf 122609640030228) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781927) (lf 97861903990804) (lf 16577781927) (lf 16577781927)) (node (lf 3244331) (lf 9002920936257845018680) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 1062970465587003472) (lf 1335429)) (node (lf 1368227) (lf 1080987068958376032) (lf 1368227) (lf 1368227)) (node (lf 1613893) (lf 12819152934) (lf 1613893) (lf 1613893)) (node (lf 7449976939) (lf 828753594659684388) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624254603) (lf 3211625) (lf 13624254603) (lf 13624254603)) (node (lf 8633859947400709554314) (lf 837755300919853084) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62128917192783) (lf 1004411581708681284) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507124990184) (lf 1062960569982205988) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 87970662154376) (lf 819744752848519196) (lf 87970662154376) (lf 87970662154376)) (node (lf 4094107669) (lf 105564793733166) (lf 4094107669) (lf 4094107669)) (node (lf 51133398212635) (lf 7453250292487068925960) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846119099) (lf 120957688315946) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537050976269) (lf 107214598537270) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150620029082) (lf 105012487421960) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876163) (lf 9002839847275296391180) (lf 1876163) (lf 1876163)) (node (lf 3227913) (lf 129755928952906) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 4630585349) (lf 4630585349)) (node (lf 127005875314855) (lf 8043483056850111528976) (lf 127005875314855) (lf 127005875314855)) (node (lf 1035941177349128326) (lf 891817740988891178) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68727060930667) (lf 909820588183601188) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9887652997286160605188) (lf 3252619) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 103915460059277) (lf 94569274638376) (lf 103915460059277) (lf 103915460059277)) (node (lf 16309248211) (lf 122609640030288) (lf 16309248211) (lf 16309248211)) (node (lf 16443662515) (lf 1099008059235991588) (lf 16443662515) (lf 16443662515))) (node (node (lf 3691175955) (lf 89620667662364) (lf 3691175955) (lf 3691175955)) (node (lf 65424633159703) (lf 105565599039546) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725987057755) (lf 9002812823478508863496) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007727) (lf 101167015591986) (lf 1007727) (lf 1007727))) (node (node (lf 990895282651873420) (lf 12886237248) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8389140541) (lf 1062954524547579912) (lf 8389140541) (lf 8389140541)) (node (lf 7047258181) (lf 111055640756244) (lf 7047258181) (lf 7047258181)) (node (lf 3277077) (lf 129757136912476) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764917767) (lf 3178833) (lf 4764917767) (lf 4764917767)) (node (lf 57728185999397) (lf 102264245534736) (lf 57728185999397) (lf 57728185999397)) (node (lf 129207314800843) (lf 1826896) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906676909) (lf 16375513124) (lf 15906676909) (lf 15906676909))) (node (node (lf 6346382602072256233604) (lf 3383707) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403384971407) (lf 119858042454056) (lf 131403384971407) (lf 131403384971407)) (node (lf 120960776290500) (lf 76974940848136) (lf 120960776290500) (lf 120960776290500)) (node (lf 8121147447) (lf 127554489745446) (lf 8121147447) (lf 8121147447))) (node (node (lf 14564139159) (lf 107213659013160) (lf 14564139159) (lf 14564139159)) (node (lf 4362543159) (lf 8855446067257749012544) (lf 4362543159) (lf 4362543159)) (node (lf 794719) (lf 828739301008506892) (lf 794719) (lf 794719)) (node (lf 1958079) (lf 115461069619256) (lf 1958079) (lf 1958079))) (node (node (lf 1269911) (lf 14631067738) (lf 1269911) (lf 1269911)) (node (lf 103916332482716) (lf 105014769303572) (lf 103916332482716) (lf 103916332482716)) (node (lf 7047274535) (lf 13288128532) (lf 7047274535) (lf 7047274535)) (node (lf 3195173) (lf 9002983983354093436978) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1188972292462395396) (lf 3178845) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 32438747504683) (lf 6715371533333206204444) (lf 32438747504683) (lf 32438747504683)) (node (lf 1062970471896088716) (lf 1004411580500721714) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040911055) (lf 1062950674377408548) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600842263877932630150) (lf 819744752043212816) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 837769598262853778) (lf 837764097012875308) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9076798002144061571270) (lf 828737101985251336) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66527500640313) (lf 9002893904764476096550) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6107127827) (lf 878304194132918326) (lf 6107127827) (lf 6107127827)) (node (lf 33539064487979) (lf 14630748250) (lf 33539064487979) (lf 33539064487979)) (node (lf 106390194929471083827036192) (lf 97865930522636) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 17248821441) (lf 111063828348996) (lf 17248821441) (lf 17248821441))) (node (node (lf 6510092321) (lf 1008919579315667022) (lf 6510092321) (lf 6510092321)) (node (lf 106115557171361) (lf 122606955348004) (lf 106115557171361) (lf 106115557171361)) (node (lf 66528037642343) (lf 846777889042399252) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359023) (lf 8560280143281303289912) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335431) (lf 3440961) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 123158389555296) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1459221259480481796) (lf 1004410480183771174) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7181262891) (lf 91264834125860) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624369291) (lf 3195245) (lf 13624369291) (lf 13624369291)) (node (lf 33538124898341) (lf 113260167282716) (lf 33538124898341) (lf 33538124898341)) (node (lf 1513262256791076880) (lf 108864469598278) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1990771) (lf 129749620490276) (lf 1990771) (lf 1990771))) (node (node (lf 5570224147) (lf 10940022812) (lf 5570224147) (lf 5570224147)) (node (lf 7852204053) (lf 123156980039726) (lf 7852204053) (lf 7852204053)) (node (lf 121510733439179) (lf 101164197019656) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 6936777505910978658346) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85835946946058649289785356) (lf 927848738104918074) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4362575931) (lf 860280996443275272) (lf 4362575931) (lf 4362575931)) (node (lf 1892547) (lf 1044912086343876620) (lf 1892547) (lf 1892547)) (node (lf 3178765) (lf 14764703824) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483200005) (lf 3342663) (lf 2483200005) (lf 2483200005)) (node (lf 8486322024707362447522) (lf 702640715028725776) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 58829979639883) (lf 12819251250) (lf 58829979639883) (lf 58829979639883)) (node (lf 68726792429613) (lf 11945787428) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 95118293049483) (lf 3449251) (lf 95118293049483) (lf 95118293049483)) (node (lf 103365704237196) (lf 8855211866882985787432) (lf 103365704237196) (lf 103365704237196)) (node (lf 8929206034056095482002) (lf 129757338239056) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315699) (lf 7453250308979743342630) (lf 16846315699) (lf 16846315699))) (node (node (lf 10256777044238822162438) (lf 878301994170105896) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101717107957927) (lf 131953878499386) (lf 101717107957927) (lf 101717107957927)) (node (lf 1567305453124927516) (lf 8117414143935113560072) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 2105591) (lf 111062620389426) (lf 2105591) (lf 2105591))) (node (node (lf 270351) (lf 963875884313002048) (lf 270351) (lf 270351)) (node (lf 4094009373) (lf 1004396184787566604) (lf 4094009373) (lf 4094009373)) (node (lf 7315693605) (lf 120952453365780) (lf 7315693605) (lf 7315693605)) (node (lf 3375389) (lf 134156257230956) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208302727) (lf 3162451) (lf 11208302727) (lf 11208302727)) (node (lf 10920940896786378440712) (lf 117657408552976) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 13624713357) (lf 14765514844) (lf 13624713357) (lf 13624713357)) (node (lf 7584211047) (lf 891810587452260388) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301723147) (lf 89619861889040) (lf 5301723147) (lf 5301723147)) (node (lf 1071961176664260750) (lf 11275305000) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134155184308420) (lf 74769206771720) (lf 134155184308420) (lf 134155184308420)) (node (lf 16577880279) (lf 9002812839971183280166) (lf 16577880279) (lf 16577880279))) (node (node (lf 14564139145) (lf 864785697394393132) (lf 14564139145) (lf 14564139145)) (node (lf 66524816023607) (lf 123159127523406) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843423) (lf 76971182948364) (lf 1843423) (lf 1843423)) (node (lf 8658067577) (lf 129754720993336) (lf 8658067577) (lf 8658067577))) (node (node (lf 1237135) (lf 16107462768) (lf 1237135) (lf 1237135)) (node (lf 516151) (lf 122607492284436) (lf 516151) (lf 516151)) (node (lf 108203214782563847118569510) (lf 14496235540) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3162407) (lf 846777890384609336) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9731907717) (lf 3408225) (lf 9731907717) (lf 9731907717)) (node (lf 90068884478223274941366282) (lf 8264898035527627112476) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 61028331806791) (lf 1004423675128807474) (lf 61028331806791) (lf 61028331806791)) (node (lf 1974385) (lf 990895278289027108) (lf 1974385) (lf 1974385))) (node (node (lf 44532435656717) (lf 13087408144) (lf 44532435656717) (lf 44532435656717)) (node (lf 8929061901273685835922) (lf 113261241024556) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798001593970114710) (lf 909801896485879816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445145505848) (lf 8560262118987189125158) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12550643867) (lf 927841589735833654) (lf 12550643867) (lf 12550643867)) (node (lf 94905178124558541550665754) (lf 16107110512) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1153045214564942040) (lf 108861046964236) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195139) (lf 129755526299716) (lf 3195139) (lf 3195139))) (node (node (lf 15100813469) (lf 113260637421646) (lf 15100813469) (lf 15100813469)) (node (lf 1153027620231151800) (lf 122607894986788) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 108807751488355205487820840) (lf 990895278289027092) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522863) (lf 9003074058645175894072) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 90119) (lf 3506487) (lf 8560280145480326545468) (lf 90119)) (node (lf 15100813457) (lf 117660831416406) (lf 15100813457) (lf 15100813457)) (node (lf 581699) (lf 14965932068) (lf 581699) (lf 581699)) (node (lf 131957033582820) (lf 134148203872276) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 2885787659) (lf 3539297) (lf 2885787659) (lf 2885787659)) (node (lf 129205167038635) (lf 8043555121041219354652) (lf 129205167038635) (lf 129205167038635)) (node (lf 131405532717255) (lf 1004410481391730744) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323242064) (lf 1098986069003108388) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10035389081661512712200) (lf 1080953530431176720) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 4094058533) (lf 11543707692) (lf 4094058533) (lf 4094058533)) (node (lf 15101272279) (lf 6789149491433807593480) (lf 15101272279) (lf 15101272279)) (node (lf 8255332443) (lf 101166478721066) (lf 8255332443) (lf 8255332443))) (node (node (lf 14698111115) (lf 1008906383028650038) (lf 14698111115) (lf 14698111115)) (node (lf 103916399583387) (lf 8855446081551400173658) (lf 103916399583387) (lf 103916399583387)) (node (lf 876645) (lf 120955675049996) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 127556637229126) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 3178821) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 13087244408) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736546106338197510) (lf 1004421475300212774) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943819) (lf 1062940778772611108) (lf 16040943819) (lf 16040943819))) (node (node (lf 15944059559941) (lf 3375473) (lf 15944059559941) (lf 15944059559941)) (node (lf 59926403964941) (lf 10469965852) (lf 59926403964941) (lf 59926403964941)) (node (lf 63227757748243) (lf 111063492853834) (lf 63227757748243) (lf 63227757748243)) (node (lf 7986896947) (lf 1044953867785797668) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161240211) (lf 981874339434151964) (lf 14161240211) (lf 14161240211)) (node (lf 11363716799950966112292) (lf 864791192066850870) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 138003407855771) (lf 120955406614536) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672121417788) (lf 8707709972986590625834) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121508719730843) (lf 1008908582051905594) (lf 121508719730843) (lf 121508719730843)) (node (lf 4094124061) (lf 882810539452432392) (lf 4094124061) (lf 4094124061)) (node (lf 1990851) (lf 91262015537172) (lf 1990851) (lf 1990851)) (node (lf 3375377) (lf 127557442535506) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13221601413) (lf 3293515) (lf 13221601413) (lf 13221601413)) (node (lf 31338833174565) (lf 756683910288834576) (lf 31338833174565) (lf 31338833174565)) (node (lf 12175328519691862294538) (lf 14966816828) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788193594314358828) (lf 13556596772) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9731940485) (lf 3375485) (lf 9731940485) (lf 9731940485)) (node (lf 1433647) (lf 819747499211669544) (lf 1433647) (lf 1433647)) (node (lf 16443482323) (lf 1062972121699680338) (lf 16443482323) (lf 16443482323)) (node (lf 8389566579) (lf 103365233573926) (lf 8389566579) (lf 8389566579))) (node (node (lf 12282159251) (lf 11274838056) (lf 12282159251) (lf 12282159251)) (node (lf 135801968418983) (lf 119859653066816) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810651) (lf 76968230027276) (lf 1810651) (lf 1810651)) (node (lf 2056431) (lf 129754318340146) (lf 2056431) (lf 2056431))) (node (node (lf 778263) (lf 105564055994432) (lf 778263) (lf 778263)) (node (lf 106115557187741) (lf 1004413776973873164) (lf 106115557187741) (lf 106115557187741)) (node (lf 16443580645) (lf 11408850964) (lf 16443580645) (lf 16443580645)) (node (lf 3359007) (lf 9002839868166017318962) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355901063) (lf 3424599) (lf 13355901063) (lf 13355901063)) (node (lf 101166412513416) (lf 9664692240) (lf 101166412513416) (lf 101166412513416)) (node (lf 14832672909) (lf 15839518828) (lf 14832672909) (lf 14832672909)) (node (lf 7449731119) (lf 846777889042399268) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745239183) (lf 113260637044803) (lf 11745239183) (lf 11745239183)) (node (lf 3691405331) (lf 1008898683830009896) (lf 3691405331) (lf 3691405331)) (node (lf 48934106488855) (lf 74772159561736) (lf 48934106488855) (lf 48934106488855)) (node (lf 1112522164304265398) (lf 8560118003799113007142) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 972878685320429704) (lf 1008900885470511148) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 66524816023593) (lf 123159664394326) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332555800657) (lf 91268860657676) (lf 53332555800657) (lf 53332555800657)) (node (lf 8658034785) (lf 12617121852) (lf 8658034785) (lf 8658034785))) (node (node (lf 8191210140627507527822) (lf 1015843) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1564847) (lf 122608834625556) (lf 1564847) (lf 1564847)) (node (lf 16040911047) (lf 846774590507466772) (lf 16040911047) (lf 16040911047)) (node (lf 3424553) (lf 9002902921859335503928) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1106053) (lf 3440955) (lf 9003074065242245660740) (lf 1106053)) (node (lf 319523) (lf 1080983770423492698) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 129757338239012) (lf 1630403) (lf 1630403)) (node (lf 131957033582760) (lf 1099005860212703252) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 9597722763) (lf 3309923) (lf 9597722763) (lf 9597722763)) (node (lf 129205167022219) (lf 100066027552796) (lf 129205167022219) (lf 129205167022219)) (node (lf 1071978770998050958) (lf 1004421476776607804) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 141303419347177) (lf 1098987168514752548) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 79724123619464) (lf 878294296783290396) (lf 79724123619464) (lf 79724123619464)) (node (lf 7852154917) (lf 1008900882584829996) (lf 7852154917) (lf 7852154917)) (node (lf 1794139) (lf 6789167505832317108232) (lf 1794139) (lf 1794139)) (node (lf 16846315707) (lf 111062083518506) (lf 16846315707) (lf 16846315707))) (node (node (lf 51129237069845) (lf 100066497855542) (lf 51129237069845) (lf 51129237069845)) (node (lf 138001260109979) (lf 122604673818632) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892581) (lf 7231952416195958210572) (lf 1892581) (lf 1892581)) (node (lf 3350935) (lf 118760812511306) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 3293509) (lf 872488965) (lf 872488965)) (node (lf 96218610196615) (lf 6862891436130552741904) (lf 96218610196615) (lf 96218610196615)) (node (lf 127007486173319) (lf 12819185706) (lf 127007486173319) (lf 127007486173319)) (node (lf 15772246187) (lf 828755793682972708) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887652990688889487364) (lf 3506545) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 59927477723149) (lf 1080949680529866780) (lf 59927477723149) (lf 59927477723149)) (node (lf 14698602707) (lf 1004423676739420234) (lf 14698602707) (lf 14698602707)) (node (lf 16577896691) (lf 1098999263142838308) (lf 16577896691) (lf 16577896691))) (node (node (lf 1946329093) (lf 1080971123422527516) (lf 1946329093) (lf 1946329093)) (node (lf 30239992635415) (lf 131953610063926) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029609626) (lf 7453286321284087955464) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056887) (lf 972870983906623530) (lf 1056887) (lf 1056887))) (node (node (lf 990879889489084556) (lf 102265521143866) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723570860061) (lf 909832137216704520) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876069) (lf 101158828146708) (lf 1876069) (lf 1876069)) (node (lf 3522833) (lf 129756868477016) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617319431) (lf 3457359) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999399) (lf 774698309066784784) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772377291) (lf 14966898758) (lf 15772377291) (lf 15772377291)) (node (lf 16175177957) (lf 14764703780) (lf 16175177957) (lf 16175177957))) (node (node (lf 10537246853) (lf 3506557) (lf 10537246853) (lf 10537246853)) (node (lf 11142328850567594819598) (lf 864783495485456424) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443449541) (lf 1062972122370768988) (lf 16443449541) (lf 16443449541)) (node (lf 2023543) (lf 11140726822) (lf 2023543) (lf 2023543))) (node (node (lf 14429905047) (lf 1008913530189774888) (lf 14429905047) (lf 14429905047)) (node (lf 9076653869361651826838) (lf 12885917760) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101304989) (lf 747674506507878412) (lf 15101304989) (lf 15101304989)) (node (lf 2023647) (lf 108863999754296) (lf 2023647) (lf 2023647))) (node (node (lf 1319055) (lf 14362001443) (lf 1319055) (lf 1319055)) (node (lf 105565801365676) (lf 1062972117002059788) (lf 105565801365676) (lf 105565801365676)) (node (lf 16443547845) (lf 12348489748) (lf 16443547845) (lf 16443547845)) (node (lf 3490079) (lf 9002893911361545863218) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740061023700435124228) (lf 3391835) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1044936279962468488) (lf 1008885489690476560) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 120959836651660) (lf 860290894866645042) (lf 120959836651660) (lf 120959836651660)) (node (lf 16175194287) (lf 972878680487821348) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222791) (lf 734172510832263184) (lf 11745222791) (lf 11745222791)) (node (lf 133603213631667) (lf 819749698234925100) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804250415303) (lf 765686706262540296) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528306077753) (lf 8560136018197622521894) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 3959660571) (lf 94568939749420) (lf 3959660571) (lf 3959660571)) (node (lf 12953526441) (lf 123159932829786) (lf 12953526441) (lf 12953526441)) (node (lf 106390194929471084095537232) (lf 6936741460621285212172) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8657838145) (lf 127555966140476) (lf 8657838145) (lf 8657838145))) (node (node (lf 6509830173) (lf 963883583041880142) (lf 6509830173) (lf 6509830173)) (node (lf 96718788228421268288241696) (lf 129755190755348) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15503777959) (lf 972875381952888852) (lf 15503777959) (lf 15503777959)) (node (lf 3309867) (lf 1044936275599687736) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 9003074085033454960744) (lf 1597573)) (node (lf 1400995) (lf 123156242038880) (lf 1400995) (lf 1400995)) (node (lf 178127595151426) (lf 14966636582) (lf 178127595151426) (lf 178127595151426)) (node (lf 8255283307) (lf 846767993437601828) (lf 8255283307) (lf 8255283307))) (node (node (lf 11476787339) (lf 3309929) (lf 11476787339) (lf 11476787339)) (node (lf 8633913990596238000266) (lf 105563585773596) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750412305) (lf 1004418178778546244) (lf 53331750412305) (lf 53331750412305)) (node (lf 140753663541484) (lf 1098989367538040868) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1204243) (lf 878301993364799516) (lf 1204243) (lf 1204243)) (node (lf 7852236857) (lf 113261375242286) (lf 7852236857) (lf 7852236857)) (node (lf 104575551798932480008470554) (lf 765686708812726280) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1130536563082215610) (lf 127554758180906) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 51129237020685) (lf 864793393975787578) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227824150619963546) (lf 122604673466376) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876131) (lf 846753701128798220) (lf 1876131) (lf 1876131)) (node (lf 3260681) (lf 134153975529546) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409392645) (lf 3227975) (lf 1409392645) (lf 1409392645)) (node (lf 100617059360903) (lf 8264843985735028801552) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035945575395639430) (lf 105014769614890) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68726792478765) (lf 93463857414180) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 86321394720907) (lf 3375481) (lf 86321394720907) (lf 86321394720907)) (node (lf 130304812884139) (lf 7600833269868454576168) (lf 130304812884139) (lf 130304812884139)) (node (lf 14698569875) (lf 122610042732624) (lf 14698569875) (lf 14698569875)) (node (lf 16577880275) (lf 93469628776486) (lf 16577880275) (lf 16577880275))) (node (node (lf 3691175943) (lf 107212853706780) (lf 3691175943) (lf 3691175943)) (node (lf 93696104730989123407855654) (lf 113262180548666) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332555816989) (lf 6936804508817045258248) (lf 53332555816989) (lf 53332555816989)) (node (lf 974959) (lf 103366038880306) (lf 974959) (lf 974959))) (node (node (lf 990895282853224588) (lf 12885450816) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 35738221912093) (lf 122604942032908) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047258149) (lf 5369004052) (lf 7047258149) (lf 7047258149)) (node (lf 3293461) (lf 134155183489116) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4765048839) (lf 3211601) (lf 4765048839) (lf 4765048839)) (node (lf 57727112224777) (lf 105562780467216) (lf 57727112224777) (lf 57727112224777)) (node (lf 8634058124478159274122) (lf 14966997074) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1080994218402152620) (lf 828760191729549348) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1171471) (lf 3473791) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 123156577386536) (lf 131403384938639) (lf 131403384938639)) (node (lf 134155184308434) (lf 6789032397843495747592) (lf 134155184308434) (lf 134155184308434)) (node (lf 7986896983) (lf 129753513033766) (lf 7986896983) (lf 7986896983))) (node (node (lf 12416458889) (lf 819749701120606252) (lf 12416458889) (lf 12416458889)) (node (lf 3825655849) (lf 1008911877969543232) (lf 3825655849) (lf 3825655849)) (node (lf 778331) (lf 846753699786424332) (lf 778331) (lf 778331)) (node (lf 1827007) (lf 118759604551736) (lf 1827007) (lf 1827007))) (node (node (lf 1269903) (lf 15033720928) (lf 1269903) (lf 1269903)) (node (lf 105565801250972) (lf 1564692) (lf 105565801250972) (lf 105565801250972)) (node (lf 7986798663) (lf 13556596756) (lf 7986798663) (lf 7986798663)) (node (lf 3227941) (lf 8560280139982768406578) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1188972292932182020) (lf 3277149) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 32438747488267) (lf 7084306414808068325404) (lf 32438747488267) (lf 32438747488267)) (node (lf 129757137633420) (lf 1004413779524010034) (lf 129757137633420) (lf 129757137633420)) (node (lf 16040911023) (lf 1098979471933243428) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 837759150552727568) (lf 1187857) (lf 1187857)) (node (lf 1089973376620322978) (lf 105564659515436) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8191327264458147414166) (lf 846751500763168776) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955258445950943288) (lf 8707755006783841157158) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6107389979) (lf 864791194952532022) (lf 6107389979) (lf 6107389979)) (node (lf 32439015923739) (lf 131956428636256) (lf 32439015923739) (lf 32439015923739)) (node (lf 141302345474265) (lf 101164465455116) (lf 141302345474265) (lf 141302345474265)) (node (lf 141303352131776) (lf 13153992772) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1319069) (lf 1080977171206242382) (lf 1319069) (lf 1319069)) (node (lf 141300197728441) (lf 1564708) (lf 141300197728441) (lf 141300197728441)) (node (lf 66528037642341) (lf 101160438923284) (lf 66528037642341) (lf 66528037642341)) (node (lf 3408175) (lf 8707854095871248138296) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1597575) (lf 3473729) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 131952335061104) (lf 1368103) (lf 1368103)) (node (lf 1459221259480481796) (lf 1004411579695415334) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040960235) (lf 945847186716147748) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 3244397) (lf 13624500363) (lf 13624500363)) (node (lf 24741897609229) (lf 117658213859356) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513271052884099088) (lf 1004418178912763974) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 7986913395) (lf 134148203872292) (lf 7986913395) (lf 7986913395))) (node (node (lf 5570453523) (lf 13087506460) (lf 5570453523) (lf 5570453523)) (node (lf 4093943829) (lf 131953073193006) (lf 4093943829) (lf 4093943829)) (node (lf 138003542139091) (lf 103363220307976) (lf 138003542139091) (lf 138003542139091)) (node (lf 68726792364093) (lf 9002812842170206535722) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663781805736280084) (lf 963872585778118714) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738222026797) (lf 12818907144) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892515) (lf 1062926485121794060) (lf 1892515) (lf 1892515)) (node (lf 3195149) (lf 15570108496) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630683653) (lf 3162443) (lf 4630683653) (lf 4630683653)) (node (lf 8486285992611741450374) (lf 6715371526736136437776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 50033081278475) (lf 14966734898) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429788193594314408036) (lf 12348489764) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10537246859) (lf 3506553) (lf 10537246859) (lf 10537246859)) (node (lf 129754989961386) (lf 774711502937882664) (lf 129754989961386) (lf 129754989961386)) (node (lf 14832836819) (lf 134153237332048) (lf 14832836819) (lf 14832836819)) (node (lf 16309182643) (lf 765703201487142950) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237139) (lf 837761900606865448) (lf 1237139) (lf 1237139)) (node (lf 101717107957911) (lf 12483231802) (lf 101717107957911) (lf 101717107957911)) (node (lf 1567320846287716380) (lf 8560136001704948105224) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 2105583) (lf 11946033202) (lf 2105583) (lf 2105583))) (node (node (lf 221207) (lf 981890282822516800) (lf 221207) (lf 221207)) (node (lf 8389107757) (lf 12818939916) (lf 8389107757) (lf 8389107757)) (node (lf 7852564549) (lf 127550328438804) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 6936804531906789441586) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355786375) (lf 3227987) (lf 13355786375) (lf 13355786375)) (node (lf 101716168335497) (lf 119856431841296) (lf 101716168335497) (lf 101716168335497)) (node (lf 15906611403) (lf 14967079004) (lf 15906611403) (lf 15906611403)) (node (lf 7584211023) (lf 97861903990820) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301723143) (lf 92369916026920) (lf 5301723143) (lf 5301723143)) (node (lf 1071961176664227982) (lf 8265123222106065813544) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1761367) (lf 9126969352) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 6936804525309719674918) (lf 16577880247) (lf 16577880247))) (node (node (lf 101165808402568) (lf 13087637548) (lf 101165808402568) (lf 101165808402568)) (node (lf 66524279136297) (lf 131955220676686) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827035) (lf 945832893064970252) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 134152767569976) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564823) (lf 16107044931) (lf 1564823) (lf 1564823)) (node (lf 516143) (lf 105015708942356) (lf 516143) (lf 516143)) (node (lf 16040927463) (lf 14764703764) (lf 16040927463) (lf 16040927463)) (node (lf 3227943) (lf 8560136028093227171896) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11342520453) (lf 3440993) (lf 11342520453) (lf 11342520453)) (node (lf 90068884532266470469812234) (lf 756690507358601244) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 61028197556295) (lf 1044940128856637490) (lf 61028197556295) (lf 61028197556295)) (node (lf 62129856946281) (lf 1044938474622779428) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10035172900632860393480) (lf 927831143100301328) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 4094107699) (lf 117659287601196) (lf 4094107699) (lf 4094107699)) (node (lf 1777753) (lf 990866690986508296) (lf 1777753) (lf 1777753)) (node (lf 113643749955257345633878072) (lf 8560280133385698639910) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14698127515) (lf 927848737836482614) (lf 14698127515) (lf 14698127515)) (node (lf 94905178124558541550600218) (lf 16107143280) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1013431976714764448) (lf 111060070252556) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3219847) (lf 134153572876356) (lf 3219847) (lf 3219847))) (node (node (lf 1319057) (lf 113262784905294) (lf 1319057) (lf 1319057)) (node (lf 9445602264933595545760) (lf 107764957872164) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13282160193960349040680) (lf 1098981670956531732) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3375413) (lf 882808886426894396) (lf 3375413) (lf 3375413)))))))
set_option maxRecDepth 524288 in
private def p32388 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44c8a4c061047d0b7611d82410bd20b723e4c7c90391451e01f841ca28b171c30491438b361b323f3c8bd0fcd201645e8804a28301840f3513f8cde1a4a89ec1ff022544ee0be81aca273080420042d78eb20b5c0f3513780d217bc21c513581de03ac015441d880a1072899c59d003e08fa898c5550ede15c2897cddf1eda06546c3512d87ce039c82c512b830e038c0f351298b8a1832893c1ef110e067c3e2c8250f8944560fa9114a24b07fc0af45758aaa15d2891c5e50c19448633586690b59447e1f281430691447643f88bb917a22ea88dc5e50c114466209840d09b1445e2b087df22121b8427d51158aaa1dbc2b8909f159d444e208862f0b5944462ce801f04810e561f18394a21f072c0ea815e8fe3205c3f8510da20a442e0fb81d50361442602e8240a20f17b42f48758a20b07dc0af5103855e3542880c8970f3321e43cc50ff82860d3a87ec40f0bc610d2828c2150bca08f23fad0510fe943ee06c82ce8d4f176435383310b1a08a43c78890872f0f8c1cb50f982fa06ca87bc62f013e0a5a87ac75d0d921c9216fc3e705bd43a61f081fb07f502ae043861b015643a487550f38b6a1802878c2db21df19dc33985aca1db138428150eb8422021c13f441f854e107a201c7750805227e30d8211010e227c13f90e9a09e1e72873c75f0e4943960a284f8a1c70f8c35886b507314106204861d2082437a20dc03b083543860e581d502c1437e108808d04fd1fae35984d4883f16ec30d84050422021c01d827f0fd6107a417c879105d059e0e581d502cd1ede43c87b6a05f172c36647b9902e1ee23f6c5990b361c5a3efc5ef205d1eae24d81f30ed6155433083df01b20dcc43d888111aa22b43e387f511a61eac45590db059e040c08286870d1209cc2ea804f010e00bc30d85b104fe1fbc3f68879116a1e2444587df001a163411481350db2072439c816b0e020e5a86ec7750412100286dc66107be036416648a99192232c45450d981ce04421f8c76107b207d41dc83f0a1af198431d8686a1ab1d8c1f750d38aaa1dac24d8572a1a3081420050cf880a106e2dd841a913f021c44f4585881e158c2b08438822b1dd42c2410f822a073c08745858aba08242c2500fa19e17042de900ea19f3a142dc8e8682d3390c1248ec882cb05940e68168a19b04a425e433987ba0ce2865c035083601c4864c793105142761ec909ca18f00d420d50c5881e018c0798438a1870cf481742f1805640dc178834ca183206485fc8d50fe942f66d582491b8542ee43e90b991961efa85bc76b0aaa197c242868920a2212a85ac2052167039c08950b19c923b3c1248d22847f085411f502f842a40ba857c2491d3942b61f08402a157081408a50a982e2146a853c6610d1142963308221059d123e2b180f3091d428e38684b50a5942862aa81f5213a15cc84fc82111072214441509d83ea0fca84dc14304020dac0b350998e1605dc1be509787c61c4c3348758a12b157c1f187150eb1424e35f812905f106de0738205021906d60da81cb036d41fe2c6907f0c8942462ed80570851423e124908d843a01cc845c7d50f2723143c950898cde1a5a843c05100e91dfe41480510efe1e4c03a5085a0e21f5a841c2570439227e01780fb015d1e0e3c1889f0c8142063bd8826a0ff226c4618888a0fb1a0483dc6190c8141e610081628f6b07dc0b14787905a1e1c3da8130a0ef0e1c0f3507588361914839c82b20e322d444f506d8352042c06a47eba0da1faa837c6e5029e0d32836c8c3104d20fe41f88c30fa541ae2df803f083d41a6347868d0eb1419e372814f09f1419620586a3023612b2831c8a50f694186059905f907e230c3ce505d8cda1a5a82dc1cf039a0b7c3a6834ea0b319bc16f469b81260352323c55d0b09190e2f282610686019412045878c8e161c32146958d2a1cfc34d50578c32191282ac5890bfd123e33c848ea08b0f9c16e4005800a000c82247e38ac6123a3c7c78f0fc520ee43c883aa0a71ce434488d320a323544534833918620fa3bdc77b106538d630d86191c69413e46187eaa09b20d4420504b828a079a430c78710c141262e98426a08f180444ac77f112920d63bf8834a08b18642225043908622d442f5041888a1e2c3f7503f8c8a211e41f88c311350b661f382d88f171e2c42347dd91861f7281ec8b50fd940ee4409039915a1eaa0a6c149029a00aa81bc14b028e00aa81ac141027e00aa200c3e1080140ce06c8104a0631a5c2e28698a05f01a4120502d8abe1124247502b878e07ec2004b27901623544634acf87b20fc2563c0a901fd2b16562836306aa0d845634ac5958a2c9c1ab8ace958b0d641b28ac4a05335b41568f189fc3354472982a71c553f761568d8c843b083410e4fc7842a166c1778242862f0c5c7e38fe09f933f747e482ff0626397a7e4cfc9060239ea7e3d0291d020c047e643179f8e0c5c17f83131cc94096812831706263952814c30506363962813ce41061e3cda7f0cfe11f8f3f1c18583211cad3f1e73b83071f8d409671f83211ebd3f867338fbf061e3f82811cf710d023dba7eecfc11cd60c1c7ee502180c201940f3501f86da050c0b24419880a1062668d01f19a200bc0198d4699a3407c66e803919a1407e0188037007a334a80ec2af054a35b280dc2a5055638aa80cc1f507dd) (ReplayFast.packedGroup 6 0x7bc24d80a921a6465444081c12072040a05cc0c5017200aa8f4c081021d479e3298694a3cb02048f1c1ff0219478624d918ea3bf050c1a6518b8cbe462a8eec775041247328edc0d923b32b3c8ce8102a3af1c3c0c082f3073147561409044a3a7062429751d18ee215348c051cfa1721f228e6c36f2159472e3e288d09ae30ab46b84f3382ee1c2c1bf4d739ae60ab479951c9839e07740b051c783fe04428e2c05d047d470e8ad8572a3831dc48b551bf8bca08fa8ded19d159d46ee2f1848aa2c719b407486992062458c24851b98cbe120a8dbc1710a721c0c28d51b5889214ba8cac1ef232946ce0fb81aea363113405051af8892123a8bec70511ae198413a88a7217e202c8be82cca35b0324088515183fa45428d5c8af0d1146a60ae90aca34f11248d2c1890e2a14ba8d1c74d09f51cc606581108d170dfc13990448d0b1a2c3988684a3431db4567519f81d204428cec7ad1041466e0739044a3331dbc5675197832e37828cad0d3232742ec0d0519181ce45c28c7c76f159e463684f8572a317036c241518981d244da8c3c5c70c1946164498688a307032c23b48b1904622c28c0c2070b0545fe8b98574a2fb07041bf517ba206020a8bcc50d0c8d45de32f8688a2eb15cc8b9c883115d45c63379044a2df19e4822516d8406160a8b5c50d22d3080c32351678cce0b3a8b2c5c922c7178c3065161820a435686a86888f8340e43e0515f878a0bea8aec7030a3122a64548726a2b71c9c8acc89110f9455e8699155a07604128a9c2511ca1100e1f08402a2a3153c2c1512b905e1f323f8c7f10f9d445e7ae8f071e9a107c6bb510380b2016c0f350ff8f121f3287dc5c50c1143c60e4888ca1af040c34390d58f5e22c2865c66d0921431e05f802aa16f19b434850a981b60412850ce430b7e3952847c7610a7615c283ac8930d0d41b633782daa0b704a435f82faa0931c942dc87268f570f8c3d542d787ce0b5a178c3e505e14106202907485bb085416e503387ca43fa353c20f0d4d40661f390f0958f101486548db8066423a055c2a70155236610a911691af1d7c86b48d587b24282469c495216d232e0f58ac69193157c895489f854e227a462c08d2081230e1559102917b0f7c87d48b587b24352459c405218d22b63b986969157155c85448a583a2416a442c407209121e6021906c87e70f641f942cd87be0b3213dc21104f509fe108827e84fb084413e487183e240ca2b9c5550ae510a6203842886770f7419d4229841e08a2113c20f044d08ae107822a859f0f7c16744458812111219bc3dd066d0dee1ed837a904b0f6480c43ef87b20fba1f6c3d907d90fae1ec83ea882f101420b44ab881612aa213c407084d12a620584a88a2f155c28b451b8aae146a241c55b09051f1e41287c6904720944114815904a2052404c82510111ff641287fc8f5f20943d741c9910a07223e1c8850f8521464428850902f221443847ad910a1eb209ec8170279003640b800c8fb7205c3ed47a5902e1e923cdc8170f351e2643c87888f4721e43d1486390f2218a449c8ad1155213e456884e8ff322b43fc47e9915a1fa2356c8bd0d59219e45e88669123232c464486f919621ba406c8cb10191fce46587f291172354445478d91aa1e32436c8d510d9212e46a884a90172354405480191aa200243bc8a510ed21ae452886a90b322d442c4843916a210a3d0c8b50f41215e46288568fa3230c3e8477991861de242ec8c310b91ce646b8738911f236c39c488d91b21ce2445c8d30e711ab645986ac8bbb224c2ee458d911a1632444c88b0b191f46444858c8f9f22442c647cd911e16320e4c7cf03911f2e3e681c88f8f1f440e447bb8f9607223c6c7c7039104f63dd813c801b1e3400647898f1200323c2c78500191e063c0800c8efb1df400647798ef200323dfc1ef0aaa15cc43e88cb0f7e05bc0cf88c90e0a1c9443d88d510160c441bec3db06f90dfe1ed837e8a33155c28c44eb8ab213aa242c55b0909110e2048442888f1024223444188121102256c40b095915c62aa85708adf15542b7513183ea44c2201c2090805442610a9108a1cb15848725113842e444a861c5ef2185434e0f990d2a13b1dbc84e50df8c3a437a86cc20521b1433635f90cca0d71014835509987b64262848c4072121428e2af90a2a0b30f9c82c42db87ce0b6a170c3e705c1124e2b184928523085c1484295842e0a52149c217052514a62af852888af104422b448d8ac61232245c563091512462b1849086970f941a5434f87ca0d3a1a8c3e506a10e661f1839887270f8c1c9439187c60e42120c215048108f610a823c848708541214297842e0a5a17ac21905e90be610c82f8897b104c25e423b842a08ea21bc40f086d13f62b084fc89f7158427d44f98ac213e21a4c3e506910d361f2834ca0570f8c81542fd84320bf217bc21905ed0bee10c82fa8533085c14c4439881e10e221ac40f086910c620784308867103c21944f58ac213d227bc56109ed0ff61f083fc87ff0f841ff43fb87c20fea2c0c55d0b0144de336902c8a63157c298452d8abe14b2295c55f0a5514be2af852e8aff15742bf457d8aba15f22c1c55d0b0544462079136a1ef085c87b45ab8b564442833c56120cd424e10c9092a0df0f948374643842a190a8a7c5c70d9945363378698a297)) (q (ReplayFast.packedGroup 6 0x32e40cb8be8a6b703ec6295359895620e64308838a117422c10e53578ab603840e453558fa61dec442535387ca0f9c9a8c5ef00d2090a9a7c5990032090a9a6c7d30fb21f5c41987a320e2111405784990c814d2e02f8436a693023430e8446a68f20bc20e534587c60f949a1c1290d7e0bf29a0d339015d4cfe3fe888ea66b0f8c1f39334a41b0f8c1f3920ca67b1ad417b533b810e02ca99cc7a10fad4cde0ef81d102c14cd60498290a667174c0288428a663178c21b532f8d56047c255532d87c60f84059818d07a14cae1f283e72653017411d53278cc21a1a992c3b511694c8e1ed870511154c861d483b516694c7e1d1813b0db60b941aa8339116a200440c51d98eda07c48ec4a5ba63e296c5ae849914c1296e24d849514b54c7e5318b5f092e2dda98ec041082e47de8fb821ca637085c10a82daa46f1af491b53198e0a1c9a7f8cdf71fe20c947354283805644d414153178ee2460298ac203028a160439e84faa627081c988c7710c8d48ee070923aa61f05140b0530d8e7a1d3434952a18a6a1c0c3b081ef24360f0495041b3819207e40d9530b84020fea984c04f260f00d403a90c908314c160c487150a594a8e3b092a2a607038c072802aa60305ec0bc924b80fa492a97fd19d07e54bf60b7870506f94a36104928ca5f71b8c1a852f98ec214d42b952f78796100292ec1f3092e4972909c3c304ea484a97ac53b03414bce1298e50a2b3456439552f19ca609547dc52ef9a3a3d6c12b8e3e8d0721fc44088bb11261bf439b8682a5b74b6c5be52ed892a2a928c9c1ef02e214dc8c98570961b35dc1568e3e950f2a1c586853715152a1e29a853b150d45de2fc9176a5d7053c27e52e98e06470a7eece551fba3ef2973c6d30df1049e093812303cd4b9625784f4a5c70f8c0be81e6a5c329945be849916c14b7e2a880cf084611da96ec73b0e1e1c4c81885aca5531c0c3b781770a3621cc4368823102a231c4129099060a1c92275c1d7084a122427584a30a5547ee2a891fb255200aa96dc49516c14b6633c80f3092129365268b12a5af0a7c5fb51b182f603b48d852d59c8235e414f8f08a53304ec94c52d3873e09d479952d189362de2967c37f159e4b36406881a961f024c9654a4d961e126c526526fa4de1072965c62505294b2686082cca33307d48cc52c796f24b16532849716c1491e0f890db0eda42fc40c83f2a3a74a540c491d3072d184644592468c1f183c2c78610a587036c0f58497243640ee81d8102a4b31dac0f99258a58304ec36d81c9100e0ce295fc0ef046e0b7a3e5c7cb02054af602180d4a57712bc27c52ada55a060c17a52b9809e08a295bc4b709a94ad633c929aa5670b640ee8350a55b424c95682f6a56318b414b468b8cf21a2a957c7030e4d4ab635e852ca557051c1a4484f909e220287cc0d3079243e2954c179035d4a9e0a784faa54b051427d52a38ae24a868ac8724a3871d848e1529fa26a0b7a94ec0d303694a6e07982dea18f15440ea8141027e46cc8fd90c6a5331b6c19c5297891e43dc8b7529588a2061c297529382ca01fc81a8162a517112494552918ebe07ac31d80a921ad4a3e0c181e6a51b1dd42c1528b8e761cfc944c52f250f075c3f1528586d242b493dc73d0e7e49ea8e5d1cb03414a0e3ba9178a50315142c150758c76126c3b090d322b6220439a90748f7f14ec3df42838506411293fc37f0a36205c409527d83ae14ba914c4850906174c9148446a4f708b416f81dd069d49e62579066a4ef17bc0348436a4eb12bc21b527382e60df290cc3c5243145be079916ea4e31e94418416d825a05b2937c60124db2254414523987c648e2935c1d7022549a61db925ea4cf42e40d0518f83ea463a932c0e30221474e14a82910c5e474a931c86f10f949868ce909ca4bf2b3c0d087c31041497606d8102a4b747dc20e52598cbe036c86b52578ee644e292ac66d2411494e3b990d0a42305bc90852518cc242943fa8686a49f05e40bd802aa49b06040f35211875e4842925c079005549260bf81b28f9740e43e5484d90de2132923c8a70d0d48be33080d910a6212c3d787fd114e48ba922c66101b221ec44090bf2072224c917d0db245e040a921c7a5114549063b183a323b148fe13a8f08a47b1b743ac523b8cce120a91cc70f072a48de35c8758a46b1dcc20052338cce0b32918c1fb21f148be1538686a45b22543ea522b9042220c2ba52298f161f32913c713072d4896257852d0e8a13e2911c0d90cc2435a910c3bb0ec62b3a90fc0d9020548763a682e0a43714ec3b08572a43344e4140873b0e7e0e5c0eb91d4a42f2204449903910f642fc06c8661214e22f41288104a3d70eec8f552158e8e0e5a909c16f24231c141bf520f8ee2160a906c6250525480e33780e70d32480c089504b8ac2412a905c763240d48263b98698a2a31dc48a85207959e1c9c902c8911035480e1319058a40309d41bf479f8166180444a879e8d17035c0e0868aa3ff153c0fe850d0afd1f3e3d287cea36b05fc8da51fd82fe46ca8bfd17f0d0d47ee06781aea2b71dac8ad90d2a3f310ec241467385b20b7c3398296a3ef1f6c41851f5a17e1e9a8f9c1dd02bd47c60708484a3df191403a879b114547b629d80c4a3d707b429d91e0a39b1dcc0cf51958e2a14c20cfc201239905b60b6819e818b) (ReplayFast.packedGroup 6 0x139c27290f0a77715845b553b982ba321a64cc51119314ede44a85fa997f1ad465f53b58aba15845b3849516d14ece02b85db084d4ec635584aa9557157c2b1847b0a222aaa3c2c8610f094ebe3c0884319014eb688e86fc8b0b017c2c25061a0c2111a9d5c5610ac64dd29d4c46b09a94e9e08d8130a74b0dcc1e853a38abe158c9d0c09f0c5e115a9cfc6b505f54e7634892eca73700dc08d840b0f0e106a9ccc01901a9037e06e80df0ef14e5e2b0855f26f94e561249308a467038491952c981c2199c9645185a30a0fca9c9c76b0936434c9c8d1730d114e160278ac6a7071db41f65185a30a207a9a3d2050e49225e9a38896a6fb104c866537580be10ca9b9c7610e55481e3b18703240d4dc630c93698b762f429b3c21504d14d9688e86f8a5db4bb454e535b86da0d3a9a9c41724db49b42ff422780ae089a9a6c80d06f933ce679830f06223372679cce1064a33ca996c58b09594bae044861926994ae608d81970a224cec256885d0f39497e1c090f6a4b71ee409852418b3609028fbc2950b3208fa5d3c5b1174e48b410e508d88f2127a842c479190140fe04480ae99b3056c0aa81e6997f0e0417d4c818112320264ec5d300a2109a640c61908892e4e2e98b9298df186c15390ea98db0cf41204c318baa4ae25f7c33d05f12f8637292ea97b7022430c903f08892f5601c803319b12ec65fb8bb117aa2f6c183830d17c12f6e5ed831f18dd2f7e0b0826502c52f565df8bf718922ec45ea82bb197d2f5664e8bd517de0c346404bd58b86010420e88310fb630c45ed8bd505422f7a618c30d18620a84636506b848a0dc265fc3e307c20f3a651c1ed24bd327615a93349933047c64c4bdf8b8601041f283e1043a0c04122837117bd31b62e1804107ca0f8420e88310fb6087418c824506e231b264cc6ab0959324e9ab888c98c3186c3224c5d90462302628c897105e105a626c76907e530d628884ac982b07c49204bb197622fda5e1cbc3114219125f4c61b0c812f4620e90730c812f0e417906a97770f8c1f2933c976b008417a4bb197ae0f8c1f2832505ee1ad46344baf855a08725d5c0890a22111a5cec5d300a217fc0398499084d1dfe3bf8c3d26e230525cad0850c812e4e02893948eff2fdc63085b7041a2e543bf8b93173a11742338bab080e174c5d7821d0fa61f5c3ea9071112a2ec45d38ca71972186482b87d10e3a1aac65f84c919652ec63bf939117392eae3bf8b9d08ba11a45c98b9517ee31842db8c1526a6328c64e8c990d02186432088a30fb60874122825726562eaa5cecc1526a62ebc5ce8c4c975f31845fb8c15048a095c5d74b9d98c22e745c98b9517ee16dc10e87d5112a314c5d3c5d30d0217fa5cecc65177e1dfc22d846517262e545fb8c610b6e30541f283e7173a4cac02e8245048608742cc87d30fb220cc3d18ba7185e4cec5f48087182a4d4c626936518a12e9e3bf846517262e5460a83e307ce4d3c15b8299010a02cc62e819b18852e765c98b9517ee31842db83e307ce2e7c12b935b043a1f643d1936b015e2e74042937c973b2e4c5ca8bf718c216dc60a9353177630d45ce8c3700a2095c07d908c97272e4c3bf4ba580e644042ff4b93882a2fdc60a8ba517862f423bfc77f17262efc5d2cc1505364d3c5fb829f185d2e4e5ca8bf718c216dc60a93531726095c10e87d90f3220bc9c9908719252e4e3bf8b9517ee31842db8c1507c60f941f38bb1043a091412a8307047608f49958b93174a00642cc8ba7053210745ce8831010e1e949964bb1972a2fdc63085b70fb220bc20e8c488eff1dfc6244ba3a6ea1f623bfc77f172a2fdc63085b71746095c8fb939297471dfc5ca8bf718c216dc60a8ba3043a09145d7d32b173d2e8e5fb8c610b6e496a3bfcbf7182a0f941f3877f00ba090c2cc936717ee31842db9385182a2e8c632477f972a312460a829b269e2fdc63085b726a6107441388330efe2eac5ce82a1176a118c5d78bb1011a4d9630e847b08891dfe60a829b269e2fdc63085b7270a4d4c12b877f186a2e8c150936497a3305414d934f17ee2eec1509382978711a422e936927052e565fb8b9517ee30549b98bd097272e4c9b98bc2a72b11ec213539397ee00cc20e4c61a70a31829c8c46918c94e3e2e985fea71b02cc9219056a71711ec30e879d106611129c4d04d08894e1e3f787a326754e0e60a829b269e31246328c2f08d20a7c5df4bd1a6e22f445ef830d18d92f4618c9382972b00f45e88b94a70b0f9460a83e720a2098c0ef81d104c2057a9c1c30126e22f6a9c0c035083a4324039537f858a0af49bec62505314dee41d87cc8fe318743f890dea6f31e6c8435377a09e09fa9a7c3e307ca0f9c149934f05214dd63cc90868bfb22542fe4c71a64e1fd445e4bff848601741384be38b421b325d1d37117462ffc638830d17c52e8e5fb8ba3061a2f5a9b9c25f26554d860288c7fa6c210725d1d37118fe4dcc122825726562e8a9b9d31d07c60f8414d920d18620a741e78c6ea6e30f8c1f283e705ee0bd42cd936f8036090a9b6c09305314dae04380aea6d31d2c1f1875507ca0f9c14d93670b3218c4121801905214d9e1f183e705360a841498c2e8eff00cc3bf5365861a2fba9b1c62f013e0a629b0c8310f3601d29afc61b0fa14d7630e844497a300cc0188bd097d3))) (q (q (ReplayFast.packedGroup 6 0x8243ba8580978f024c14b4b8783fe2324925855f251d1cc607482050e612e0e32f9392955705c45554b5f83e6125c97c4aab83de0682379c76725cd15ae4438823213911f62ae855f16de2a8429d8b7488830c941888bfa815744440e981db08fa1104264856b01562f3466184d1035e2f6466581970be632dc55586f3195902ae22084d117b211f42208b5f082a4f940558c0c96bf44442b58b5f09c214cc2b081d303b62e0c0d78a9e970713842ae85610abe2d9429b8b6696bf11042648c568ad71104264911108ce15ac22e87530e8215842b185f308d21a445af8cbb198a32bc667868108f613845c14b5f970e1d4c3a085f30d2210942b0856316be13842888b59276a32a25c3c5610abe2e1c2708b64970f1d4c3a085f30d2215742af8cc7196a1a042b38b868ad711f422084671996117465684c919861444888842508ba15ac65649cf823630d2220c44117b115a6270932e888311f44e78569088207840e98c188ad3162c88885690882273c02e8c4b0b6a00fc20e882910ae20b4435882710ba15746038bfb02320c0c6098bfd098e2f1c12f8c0d0026159c041850515ae03dc2fc84a08ad311f42b48c1b98f60c3460545698882273c23e8c0b063215a46444c198ad2058a609c30d181213849d84bf38236046463c4be386d6058a5e3c5610abe2ee635984bc97231ad45f749cf88fa4f9223fc6b50d9911f623e84cf189511f623f8bd908fa44422c5c30d187d11f601f85b5083a20c43cd8bf902ba4f4c23e44a98ece464a23fcbd917f20c64620447da10e2e82220cbd90b1630ac88889cf183a31f42da841d104e1104614847f184a11f461384cd185a1a8c2548c2110661d4c0f2846b1772308c191808908f6306c22286130c3a304c15b8b9105be0a4a5c8c381062230622c5c47f184a44444e78c1d18fa16d420e882708fa309c2208c29099a30b435184a91842101c9ee86190fa208345f944a9a222101c9ee93a308be304c9af8c2a8883273c23f853309b644444e78c1d18fa16d420e882710ba20cc23f8c25191a2e446108511095a162c2548440972311fc61289cf183a31f42da841d104e20cc42e88310f4a2e445e38bab8b222f8a5c8cc8d1772065c5c28c212746304c99d829f17e52e16288932d1755273e23f8c2508fa309c2658c292222074c0ed85f318464f44610845d177206bc0cb86f38ea61d042ae856308b64e74551447f88fa309c2b0855f0826433460c84c3170911f623e8c1d08fe2f62254c47b184511f65ec8c7d0b6a44445c8840727ba15742b085530ac610744138831105a1dec42e87b910d6321c6148c8d18ee309427084ab0952273c5ac8b6708521a9438380df00aa04c487686f302e207bc0e4878d111a21ec23e857298ef15842af8413219a131c63b4c8d8ac2157c08d8119184a4df460c4c8798fa44442da841d10621ee4413877b27ba15742b0855f190e2d945b384290a6e00240984c87a22215842af84e1184a104c8668c19061a2fca63ec04117e531de60c8b85862230b223fc55d0ac2074c0ed855f170a30a423f8c2108ba2ee40d78197153e2a8c55085010f092e1688884ff0ac213445c28b6b098a1384612447fa2222e442b081d303b630a423f8c2d18ee13245dc81af184a065c2708a9e88ff1bb423f4c7788ba30842b0855f08ce30a426493f118492e1661686ed184d15a63a081d300ba097c19e8c6d06e2166c17b8401067a1d5c0f293e081571d5c0f28325063e0c6418680ab185a32446458c8500ba097c19e8c6d0b364f8a055c3190156133c9dc40ab861a0c6418f8c8f015630746468c8718e6097c35a8b84815707840e9816322220c3418f84c909a215a40558c46970b1d4c0f2805d27d502ae055825f182d15a62b081d303b631f463c84e10ad231dc22e81af27da2f022b4c5610abe4fba055c4d1099244442ae85610abe02ac19e8c25185213849f9845d184214449dd856917094fce614856103a6076c0d78bb927db065c54f40ab8d6a1344022803d0abe158c17c82f70042006c1b9838127da117422d84570b32020c63680f71852304c5dc8c2b032e02aa9f6c4d1099244442b0855f27da30946148c2127e313849f7c51116c94fb635a82f707020be400d875703ca0b72647c30d06320c7c3a981e51912309c6478c7b04be017435a93eb867a08ec17b838120894fa60189086a7cf03ec05651118ac2158c6279111182d4f960f081d302c14f8e17b93e187020b729efc01b05f14f762e985d1189e15842b18430a7b7097c88453d988d211ac2694b9b8496095c5cd53d781260a529eac46b18bd4f4e12b8ba08ad732dc2b58ca0a7a314442b553cf867a0bda9e6c04108392f1e2af8563012a115a5afc563198e32d46558c9f0d0211ec5af4bbd977a4e8c5e3535f842216c49af53cb85f20e62658ccb10a22331a9e4c6810ace2dda9e3c7c5111d107e1b9841e91b7013c46d4c3b855a0a7c61d53c588f64eca938d27101654ede9db8828a78713845b553c188f6226c4198c80a77f4eac60150838b6e420a9dec5b704393266312829697bb07d43b783f3213e44c25e9cbdd061e2f4a3c2caa70a6e2de22b5c55f0ac611ec5ad45698ac2157c2808b64823f102464c811f0f09120628a851321e111fe2ae85610aa6157c2b18b6116f22dcc5b5848108fe15ac2b485150a26) (ReplayFast.packedGroup 6 0x32c08754938a022d12a48c5c52899523e2dd9380a91b1d1c3a685a70d8212e401554838eaa1d1c3a9873f290551b6048808f03cd4e3e02380d485ab1d543a982d305aa4e3a83bc7550ea651b4a1c9076a917003c00880f4a91304941c182f4a90f018c21a53f1a7724fc2a42c09b03cd520e8838242a9032df42808b68a8ff0bec1a8526b839649aaa3ec4d509ba1acc366547ba50a1362a3cc029004e475c8905477829e4a141a8547583ae0e62a39c217043226fca088996a8e3151c294545f839a517a593cb27263151be0998350a5eb151c9824e5d8a76397497a546d8c520a4aa35c53309b54ace10b821504324acaa23c66b0cda1d3437f81450a12511c27d912128d3007421a546783e6125c2ba546588d61a521a5c59b0b4219ea0a5c34d0696052c11f546383ba044aa30c0c90aa24a9c0d7545f83ba0442a2cc7470e9a0bbca2c8350a8bb12c427c543b8eba50eaa2dc4c521c950ee0f7943aa8b307541cc5457896a112429454558c3e195aa29c5510369514631493d6a8770f0429d86c9287615c2a27c5df0c1151362ef86068ce319d433846ff8a121bfaa25d4470b592a0e1e08a82a89308bc03554478826103c27a52858432104c35f85ac914b0da4942822d11495116581849515f925b64b5896d0b5939861888e60a8871afc26c472f842e085457a46ff8962439237dc6ff0e5e1beaa20c0f503cd50f63648767287928c60f78a30a87f051428492baa87b15bca1dc87f10fa22ec44886f90e6643d2a1cc097052950de382837aa86b154423b543391762244a15c6c92855452e8e2914aa8630e04149542f8ece15d2a16c64f0d2950260a78350a2b31d9c36491278a76486c1e091589cc7449c2b94e5da17615c2610cc211cba398c7594ceb99d65022a15c7230e661be29b9c89126e550a602f848c9cc70c441928e62a26314ec1dd91308f2707541a8477d8f261df28c6c76f231a2092a13c89111714fae3b585749cbb30846df4c25984a39729c7d3eb03cd44060289101271d509609281e68e331c644455423829e0d3a688c03300823442113c5db044d4ffe09293fea84307b49b5c3bb116921be437881aa67315448d94d35892a2aea699c0391a664daa001c039000634ce99c821c99d333a41868d3299e705c48e592ae99d733cc675830d1a69507ea01852ea78f15549e392f48f7f1d843df50f3886a03bc16c4c5198a243caa0ec1ab07ad506e0328240a8330c446d44e5d9d1e36cc1888e5ca7eb02449fa5417978e0f1c34d5415a0b60d42a09c17b030a0f52a08c1890731503e034823ea81b1b245be540b8e7e067aa04ccf31a05501e1f7940598ba1bf29b2c6c926ca15d29f5c1d727d60b62a01c18902fe0f52a00c06709e210da9ffc38305f54ff63c88072a7f70b946f553f98eba1b2437c5399801e4e625edc6c917b54f8e9f18aef06aa2be29fbc381178d384e1888e12a7eb068c06a53f384ca183a41dc36f0c1d1f863f0883b21214fc60ae815109f548ae0fa922a8a0f141c21853ef80a24e029f6c03119f14fae1c3809b0ce54f8e1ac836315d504360ee810ca26344c484f8824a4571dbc9158824a203440403953e1840a42b29efc02101a94eb606483d6a737049c25e40b5a75a15d2058c1952735000e05a800301614f4e02f90fca7a344742ba4af581ce0b62578caf1076a0e7457a4af195e20ea457d53cd81ce07e408953bb82420be203bc03510621e6c03b53b980be10d29dad26d08394ec600580b2a73b0cf49ef8c6c842705e4095411f8426047a3f8c4090fe10a0e98d8282a583156496052a9876a4aa296ec74725b90bc62d382f0a08316ec8204c2983e230a2974c53525d14c762e1931c98e3198463852598932496297ac1ef25e9474e38a91d2a18f0734863517d875a45f28edc1f123b51efe1d487be9833049460c4c0783e6301a555c53715552ebe01c8baea6bf16d48a3535b8076107283ec5b120f94d5e1ef9356a3db0f0c8f651e183e64782852c3df21494cb62e193cc84fb0a9c13e4fd184c63f4297ec773215930d60a58c34a10700cc8414c3184a230c297bc14326b52f560208bd4a5e70ebc97e522183da4882941c2092505486e0f7921aa36b152c8da441b880a106a412c76f10492c3e15c8b0ea5cf03a486552a78396075c088528fa51e4a9c4d783a112694a9e1d183bb12314a3e4cb89c9075e246a934c219042e464e1e783d722b705f41cc50ed8b6a22ca13ec0870c3609f2866c673052140ee22680ed09193f6637292a69fa3171c8914e0f8bbe17843ac4e038a76456a6f8c1fb25ed332e2a48cca9bd71b5419c4ccf8126023c822484f8ae6213c2424ccb895e32ea662cb6f14be125c5ad4cbb82fe14b20fec1fd0afd32be0fb816099230c6418e8d02991f1d343a386c1224132362ce85950c0d32260338432990f07540e681ae98fb179c21a4c7780c6079a61ac233069d30b612c92f298573e6c69280fb1b0930a61f590c11179309e0fc80e503cd3096612830f061a380a612cdeb064a3f42610cc211fb20c946f84c21861e0c347074b9f8efe09245cf4c1983b6076491b82fa9827158c07481e68de71404379432985ca0ca2338c6710b5930362a284492516160c0e581cf0a5e1d1c3f14c0781b2126c81d90d297fb07bc3b7926891ab1dbc46a4bcd81b6126432f84848b03)) (q (ReplayFast.packedGroup 6 0x3848b355578cce088445e55558b8a181a82fc65f09321a1a19cc1f10671320681f905f19010ce697f810485cf0b9c19c55538cda50663b88698a14f1daca0c50a58bf21d9406c90a70fea4292a0cc1f3093615d2716d4191c593bf60d780a317613b8e77e8ee304aa093c70855518c46115aaa7c5eb0eb15536a9b860eaa9717941334df18eea37c2aa4c0fb1b190e76990839caa8f43840d75545a4ee0b7c33c94a0aa874c6c015913500ba0b7a170c21505c155060f894d4a89301eca24521da43a0d425dcc4dd17721352a9fc1f1159d0e765a7839d16814cfe2ad83df0cce4cfc167553da5fe040aa9dc14302bd54e6a92848aaa6f099c2f28606aa6b153c0fe54698b3e51a2a99d53115ee0ed4584553187620efc5a751bda37a041aa43c59b290d54be2c785990cad54b619e812aaa57020c02c805f092154a624c91d89dfb3d6c77e8e3eaa4f10c4a92c43700c61f8aa91c05f01055016a0283f2900707ac1e180a919e506ee0dd81b9100506fe40e8819100a202c0df8338a82b053c7ec906724a25052811d0231ecd54863a3873b0d2d4b3e0a18350a3430e7c13a876d0cc2468416681bd03824b3a8d0c7f7217e203440c837f03724682964d2c92331547e0558c62aa3b178c305551b84c2183aa8cc197033637428cbd1971b1129f6573853914f9545e5bd8b4907762a8aa8acd89053e3c5aa81d035170d53b6018841ca957170ca8154778c6653b25abc76716ad517636e945ca8471d94a5551f18cce47c25d7c5bd175d1bfe36e86fea81f1b94a1152518bde503a240c55709013fce1ef92509dc73b541238e509cdf3fcc737824b1dc543ee34690faa0532ddc5b8853715493bf61258ec49d4f3a9c12a824f1c413a9e75382471df915c63b38570a03b18fc83984169feb18fc42b889c9c47093c12a8e229dd73bac1258e769dcb3b947fa824b1ce14046a6986f10dea3eea7f0cfe11df640a414f8d8a9e63092c76b4f2f8bbe17243054d9f9ae23cc46cf829f1d3935be3f3881c9aaf40741578d57054235ba157c2ad055d3be6a3b906698fb017c63e4e9b82a2079a6ccce9b1df2366479790110b6e092c69955139c9a3eb41258ed0aa233edc7a183111bbd2af602e94fe956f2adc55e550f9b12092c6b3550daa123dbaa85ce491f3e092c76755099c82092c7634f319ae23cc2a83c5e9047945d63b591750d0d22c645894d69c2b385468e5505aa0a5116a228b049ae3541c1508d70aa0f35741538e36aa0b2bdc46a8b02a15f2b2c46a8ad695672acc55f835d15613bee7f082a1205135166a28fb8855f0a9c1578e309a8b34ac12b8e529a6b3bec8578d44956f34d455b54d5a34222c645894d4a6bb02349ae50ff9aa236ac0cb8e4ea02f094c1248eea9dcf09347144e2580ae43fa69cd03522492bae2df8eb286bf0d9c1af8aea9a13094c6824d078b823ef2680c5b7202d33b67128d071a0233b41278cf49a0f341c12a82471a11341e6838d389c4b385412c824d04a6389270acee71c2a09447394ee784ae092477355038b7616d4758500b8b6e16f42e1900aa9ff17a411f4d078496341a850d0a10b82170c7bf4faf9e260a847d74d29a2a634a4a7f8cf0a2a7540c8a98e10aa07095c1248ed4aa0334a412a8cf0a9ff095c1258d04a9fb34ac67882a11a1934966928ed104923932a7dcfa105423c4287dc5df21f553e678b8f6f053a3942a7bd46324d6044c6099486a9eb349472682571f59536e1d094da95a72b6c56b850115a535ce1508d72a9e71864787407780ee22ca7ebc2191fad53c6028804f1ded53be028804f1d95339601e8ce4a9db16ec8074d0f9a1e0a8467a54eb9c920ab46c054e1a0365382a74ce511e2e0a847dc54e79e160a8472154e59c8a0a8478654dfa9be2a5c57b94e387562cd280dd01b1e320a7472954e19e123dc41508e40a9bf537c1db83a115e5537e54294dd873e2a4aa6dc16f1945536640887f9246552fe3b494bf07e553465a494d11695535e3b683f2a9ab1db43435173a2e61a12a69cf571f5a1bbc7d854d1892a2d0a8bfc76b22fd533e0fa876f0aea427c8cc54cd91624682699c29f1a65532e0658470a99304a426c54c78e0605c429c8518a5b74b6c5bc54c580fe09c2a25c5cb08fd4f4637f850928954d963b393648de71d9c28093d10de53f0e737830d1f8520560ea81dd014240d2401c8031bd520261ed86d506b20b944478809102a530e6f581bf837e0df2a60c497168552fe62e86faa97b31749fc54bb8ca6526aa5cc21705794d3682d8be08453015c1144b17892e2c5a401d34d10052c9e593921091331ee444c4b578ed22d5a6facdf51f7e0c3473354b783ea15d27ebcfd700555296138826900f6090a8a0c7550ea652948a08242816b1d9c36985010169501e36a835d280d213e3b0884ea9231a34a48508ba11601d2a5ac547097a1362a12c3a915252d5e3ae8b569faf1d543a98121284938367068ead061a3f5aa59c285014119ee2cf85a50cf552c62f38438a95f1ad417c54ad81d21232a55c7670ed22d52a54c5c32701501e3b49406a94f039403554a580ca520aa51c5c9289952862f38430821b0734086549f986a0bc254ac39d07660ed454a5463839a518aa4ec2c1058a0f2414c547b8d6a51eaa4dc217058152664f289d90a02274aa4bc36316612c662808b18a92b) (q (ReplayFast.packedGroup 6 0x57b60a284f6abd7220481c925cabd30ebc98c44938cf2103c20880f30925579e336848aa3eb49748fa9232abcb1f7c95a4e6583ee4b8a6e0c2010ee60dac856430b86160c846f9430b9cca37041858dac9ccb0c241918e64abc70adc1eb5403aac6127a3f6d40307161fb2af0c6970d32577e2f19128a2770f2489d55dda26229e2aedc5eb0dca4d2aaecc15d2a25575e1b5911ea9670614a5955d594f21efc56455d3892a2b42731c1ef0a6e398aa81c50921c94dce03e9502a38714ec0f791c29bd3027422b4c7d8cda31f2400cde910014dae29d936b07764dcc40d55d18c3e18843ac5441a8da510277cc6e51df137be7058dbb061e37baae7c6550c9a16b2926c2d1249a3262ae6c73d2159572e87785ad0c4a4112ac1d5cb2b06117c26a55cb88be1372a55c61f0c4a466a958d2b107ee1d62805c12920cd3a1680594ab1d0a16c474155c9879643a2ae3c44b0fc5571639f919a9deb1bb477a42938c4a0a4aae1c2b72595570626f84aaab7f00ecadec5b50baa4ed2a5ad4b509b956ee73986ed1ced560e3599582947f29041ae8a3eab730b1404982beab6f1cf43a6869885273264149809705bd52c633694b0ab6b039c16f55b381d25642ad8c1ef0a6e15caad7c62505722f1aa17c1f3285d56b62869576ab57050ca0d48c39186394c1548d8aa8131b94a0455a19e920c346f2480190023a1a9c3d38718dd3f36100953a894f0144205877b0ef2129c9994dff8b36164c3034ba3a106095c5d14c9d8ef632726f3c30f06420c946f34df39be60c3418f8fcc9be737fc1838df2a37b07c41db80a9237946768ce8100aaa30dbc985552987821b24395551982de0ebc0d04cf38a7233ca216c66d085a12429a6d34d20dd1fae3f586cca35308048d451f99042214424c865f01b647e406d84991042207c3d688930206417c05194c38c6611ca91ec561247952162cd85930c1950ce07391ad83f246b297ac4af25e94e463b8931708d61a5a94cc49929a9498e0fd95a08307060c25b852a85fb0e0c17e410787aa1002080c101037a041a8b9c76302e214e4651507981b654a283ac57324c6146a7e7c66d0d31234e06d88d29c4b1dcc1fe4e01892e486a6f5c3111ca934263b993e09833541c82886988cef039c57a904503ce19dca0d4b55877e41d25a9c49b22e6434a5a8c3a903752bae148809729092b8e12382491a39270e6848ec4916f198445ac76b214e126c9c848998ed6429c24d9244901f1d3455e834e901311bcaa88476900337a47e7830d1c011ffe2da8aea8c1316742ca86088f67167c2cb86088f0716642c8860685c3085c1704693a49e06b230ac037032a02ca2c0c5bd172a2eba256c2b724190e3e0a183e50eb20d441c78c1886f70d6c1108ec4866f54646a481991af10ca61078e24864f15842b19470838f11ec2708b5883871d8c1b188b5103a50cc40d41bf8d4612b20ddc35905ca1b54382875d0d9220043ff88b7118e0ca419386f70e4600f42d881bb101e4bcc1be837b038605cc30d82a1101219fc09887830f6506ee36487050eba0b941ac8801118e1c8c31987250a661b5445b86f70b6217cc3ff832927f213fc193803d037e06ec45a832b100a0cdc6f592990496175409981c7026a202432c867f0c2a22642c095770d261ab61b790788d27083401e8b5513862d44349873d21ca4aec2518b530d5a14e43e88acd8f6204c2349c6330d251606566858106e2080c0b148998a7604c444c85fe959b2b8c56687730d2506ee1ac82e503752006400880b298556a68908698a2d745ac28695a8a8e3178c218516ba2d6156c2ab8b5b2b52080cad485450afd061e0c39470aaff010cabf55a98aaa156c8b58b5cab430f2c91a51cba3961c928b5d16b2b42151c94555a78a1a565aad2c20507f556862ab85552b422dbaad1c5c70c0d56862ab855916ca142cacb52878a9a081e103857ea40b4814567516ba2d6151c943516ba2d6155c2aa8b6ea50f1554943916b0aae2dba943d5a1089212bc943528988924a22ad0d16b0aaa15645b3559f889211b2acec1e30921566e2f1934aab33317437b55838822172cac144558b36167c2158454a8e3060c015444f889e51c222ac6710916124422a81dd2ae216b2988c2032621565e2a69576ab2b122c246874d03ba13f2ac9c1ff29ed49f6245848d0e8e49f2943c5290a561d1c943519583124652386c70d0e2216b2ac8c66d0fc5563e2df935aab1b03a4248558b8ee245b2ac4c0e9238d561ea2686070bc61242ac2c5e10dba16b2ac1c6230b59216642c8836ab03215c420557f812a00aaabec08f012a1f8aabdc0730f36216a2bec7710af9022e827808b04fe05cc3bc44478c32111aabcc76b0ae546360fa918caaeb01a4aba5577840615fa810c7710cda160c0e784909cb740841214de99cb60c941878de8aacb1dcc33795650d31150e2a1928caaeb17bc21a557396121b2458355718dc213ea958c3892561396e6d883111cb555a633790592ad20b6aab7c5990b221832ab6d23705ed55963b9819f21ba19bc3b986972062100c2ae83e12aca18348a886531c1e0e241ea46b78d761adc3ac556b8dba1d6435d84fcaad303ac14b55678bca0902ab2d55f05b5558e42c882aaac31ac43578758aabf0984891555d83d60f0c05481a0a8af1c34a2b555b83e255661dc8acea2cf) (ReplayFast.packedGroup 6 0xa63b08975081a104c083402592ea4fe41a9836306b226e44bd85a700520092083d46b0add00962ac915f2615007e7838e3f053e35da00bc5950b4e1b342068413002e0f041df89a11225005e2d385950d9a1034209891f115626ac4dc89f5123e27e42d189ab020e26e42ca8017003e10342ce841113de090c01284710cae47343b993e10105009601292bd01023b8c4a449ef935626e4100810713de44ccae6903293df27e42ca8411123e26ac4dc80250b46005c2068081239a035432b8470923f27e44d589b90b4e165436689ef13ea27ec4ba835313ca2764a1d891e93f726e4083801f0b3a3f34121826d19da25224fcc5a70b2a1b342068413134127d62ca859d0c1a473430349ab8b4e165436689ef1356151c206841309b526ae2d385950d9a1034209946b12ea445450c8a0b13560d8c3648959284e4fe24f7c40d082614342a684d2939b1d84aad909f28cd26c6073913c935b020489249518a1225424d5c40f08261b4c36a8be0934b1dc434b49a18aa2136a4cec667192525d620984ff12ea103426985a70b2a1b324cac65f253125d62a68975293126460fb81ad131b07540b1498983da481a4c2c2c505820f1414c497f8eda1a224bac4ff12a1257e3b183ec92b31c0c3b1872492ab022401c85c3053e187420e9377104d254620784132bd9253e0548ca2926f24dc726493d9f5e393249bcf13053e3612499c1db0eb124be72682471da124ae0be8390924b0c8418f8e0a9247169c2ca840d08261b3426c49178aa2134a3d5c7ab0936485a487c0330b7a2e5410e48c18ec23972114c5db0451201e0a2895e837706ec4e644938c663bea0ddc40f0822579a0dbc0cb0579041e08381bb1372169c014849324320bec073801f0b2a10342ce84130ab21b34403824115ea0b7c39f90d127c20ad40db88ab82ba1362403c0e7033e55448f2873f056a466a249c493239a0dbc0408c8d04e1124e403919b01ce0b7c2498205003e1674120836b0ab20e041fd480781ce081439f8401100e0b5439f93e1040a054408948078e7e4f8407383e7003e167416c940b05ba31b42ac4493840a00942d183d5052e571420041bba866041e4dc95f1020e06ec2a884928c13379c6f945ab8c320ca2249c5ab092624dc487892f0b4e165449986090d9a17e43648fba89270dbc47e85ab125e124c49184990a6624dc201892b0826080485683fb0e7a24cc1cd8359287a13fc28090e5124916ae19588070b56473448745ab8ee619bc2d181fb24c640ac97e95690b56098434c48078ee6007c2d1859d048a0904af9801f0b3a091412090592aca23f424989231256125cab2892b039e48d41cd92fd06a607742998933100e50f449b4807881e104c27f850109ee24920f2c76503c906ee08389b9037657c20f2c0db0932197c2fc9160837723f429983e70b4e007c2ca80250b4616740dd8807118206ac1e383cb052e22ac7f086570cde55a48b8854b2412079438b826120d223361a2824091832304455836b0b4e16544ca83bf06de1b344c8893d0d92086c74048c1a43237c493188cd11820dac4c648cd86d62622460d0d310fa22441b5899512ea264438283a921e922ae1b58958900f07ec2ca85a325fa572432b85a7005200942d190e903560f1c14b82fb1fc215644ac41bb8926169c0148923122e0804452836b25fa243c49784990376486417d8558837724bc49b85950b46244c32b821b0c763a72083c9b92be2041c90c88fd092606ec06d89ff133a201c5a889fa8377124c083921911fa14cc0dd88078a66169c01482fb0ab225fc4c8899512ea1d743648705075e1c9446788830a8e15344c28b5f13111566100836b028657341a641bb8926156490c801f0b3a1044209832b07ba06ec0b5817102de26944d8899d0a621c0439d8747135a067c89c83c10eba1b5487a83590d92090446688c705b622ec44582b70dee197c2f9913f1355156620784130aaa15642ad89f513de142caf641bb865648640f58493003e167445588871182201c099813b134206ec4a8824112a906ee4a783af0376286470089fa9343103c20989b1135a26841ac86d527f213fc27b48078b4e165436688c107ba0724403881313f226c44d683590daa4fe427f911893f357bc513835927f522ae1ee832b243207ac249801f0b3a1f1c099813b115609044aa89f913422d4450249f9881e104c4afc50909ed255600f85950b3a005c4aa80830c1a34a24a7c13b026643741cd894f134206ec502494f881e104c28584f6915725444a7840f082647740cf88ab140125462078413140e22ac0cf494f881e104c8e6819f23721cf427e87bf134122ae39e84fc820f257c0c68025002e035447e8493020e55944a889f91156253a4fcc0a9139a4b0c4f64951a39a041e47e80a9031a009400b80d503d614cc24985950b46195c4a881071b1618ec4ff80db0932040c81c888121a6477450e410781520634208841313f2288c1e195f9141e465408392c3142957e60f58171034242e443e8b5f23ba28524a8c8fd031a009400b80d50b2a168c32b80a912a235446c5863b043625524a8c8ab12a157de3e08aaa97c326245f08a00820f1dd41048106abeb18ec98c55f3a4c640acab455f18b4e165420684130d9a136aaf7c2e525e546e624b849b13f122ae054821b1aa121368dc884d1155))))) (q (q (q (ReplayFast.packedGroup 6 0x28543b18ec7188a390478482210596091c4ab83ed281220644b1932312771b4c4b648f186660b0c1d288f112de256c4798a150ec607c4a9f8c45140d23c61d294b906ee034c9474377803a085400a8ec71c8209240418d1e86670b0c17083df0432085410b8953127224fc4a58763036e23c47638c451e123cdc06c81f114160b2c1bb882110320724991813306661b3c1a8893a9447210c9ae4a15942a25722a4c17f0a9246ca503c82110320b841ef8219042a085c7638f091e6e088416582c906ee255c99181c913171b3ca374975935e14d44d1494b92a60e8c49f448393ea4a3a1ffc1f703610b0e16189530f26264c10c8217072205f449a82e104420e944e4821507663b1a161c219042e0e440be83a505860ffc1da891a87ff0f04161c3a505c20b0c1ff8221090624e2161c219042e0e440be83930e021e4c0c4897712ae260c48a81ed0a720b0a1ffc2151c2e086476d8217072205f41c987010f2606241d283ff09060d5c1b88ede8907086410b839102fa06244a0894b121a1d8c0f689fa858745cc161920a87ff257449c896512220d6c29c830f12e90e9610c8217090606dcaa88a0712720e941c9873b07fd0e9624181b7140e0b844c595511272088410c821512b60e941728eda9317165c2d2848324a606dc32b88251315281e2cb85a50906494c0db865714091e4e10c8215042e0e4c1c887450f2525ae4b58b5112b5281610b94e09317085ca70895689075544241497d8d923dca4b8c825122923f60fd9248858718cc05182c2904b086410a95d687ff0b842d482190b2e08544b7820107fe25ac366836b0d92255c1108edd1de20c1c7144483802a007404185970b3e251430684828edb246405488f684f309e435346db81aa27fa32ccea71cdd182e88f893a890b17e434443a5874a0ea41df895a874b25bc1d289ae8907085469444818ed6197c86a925c87431394480437981a6526a170c9710eda0b843978a23172a125c571890685c31db4305897105c2086410a82170e5e4c6c83682d911e21d3432c873f0e8e241c0eb81dd25660e640cf88f7042e23e40fa837911e60e7c7888e49054253521bcc8f903ea23d41bc890b11fa0d548c6922b0a6a13fc95d890286f30e6c4fa83a085c3182c4b88219042a085c98d82d90e9a1d1c0eb92b307320b8449f893b05ca3cfa170c97105c226d4a05931a85c31db40f980f70aaa25c45038215042e1dbc17084810906289c8cc8a0526360b643a6865901ae4acc1bc897c89070b8410c82171e7e0dd47884481972a2b8c24083a31441120606d81f3042a085c98d82d90e9a19643a381d703ba4acc4c5848106ba287a240c76f07b220948c6922b104214cc27f8851090a120c212843b09f614bc5018a0d0db604ec24042e192e21db41708219042a085c98d906d05b21d1ca3a89a8972b281c10a821720da27da170c76f03e6281c170918f233228144cd818913e214d44fe4a058a6647e2170ca07042e0e6c170899b140a256ca5c82bf014618cc92c4a05842e281492c82a5055638da502c21705460aa471b476d940a25c450389f30c1625345718a130cbe156c10c8215042e1cbc98d82d9120a288c3a6873f0e8e035c0eb92b30732261c4d38379033e27021bcc3dd0432085410b876d03e23cfc7888ecf06ee0de4197833121e12b8e10a821720d9182e4b88215042e41b44b88a070e5e2b8c3058a23120e125c4fb460b8b2e167c12282150c16542a571c9710e5e091450282151426288c3d9950a944728144b88a0715c6288c4824ae3940a25c4503849b093227ca52cce5f1cd60c0c6db43a191f223dc1d088ee944f47848c78a23892a23fa50ecee91ff2092c73a4a198432085c8ad4a158746256a507c95d13920eb44cb42e18432085c1c8839303ae1d1c170499583e22652505c3a32a7d281e079867905c128164b8931b042e085416c81cf0e7e45e2500cd81053e39224ffc21725a927ee10b82bf057a18cc0518cf293f308648048e7d061e3f2a4fac0d3297127be2d485970d99247e10c8217079224aa396c75f0c761c8a0dbc217036d1cae3af95f48313062448f40b9802e07fc3958079249602e4932472b802e043c89e80e501711ca6395872d0e5127b6176839893cb179413191088c5b0e541c8862d27ad2786074811293b32dec551853916dd203e337880e93a7170c2da8e508f0f00fc3c349c39bc6394c1868f4693733e8c4d5cdd913430c94724499d807e046c3c3c787083925ee022808292eb1d8c9a383ec92a3409c7b945db8bb60ca219bc337225d25266cb9003032e37ea491c1ef03da07ac52c491f8432085c38a8398922707b40f588f891fb23d447c890b11ee4c7c48048bf83ba058a45cc76d230922ae24d922288231dbc2084899871a0bea3bec0db092e4554a3346f395c6270a2d3c5db02360ca22d1c83326b9167606c91cf2ab9165601a8c7e8adf156c4ce456b8efa01d2209c49b0d0d10462b594b6881f16d49af85d3225510360fa83630de506ee6d48dc9061e372a083cf071c7e0a847ae4017802e27b2014c1f31131005e00b89e512a21b4c4e94025876a0d8c4124017802e25d4491850d13b21d842d385950d9a279401288bf1172220c4488029020e23f4a3390a703762782083c761081a103c20894ad0196532c23786330ca614cc2a8952925d9) (ReplayFast.packedGroup 6 0x5cad44be1802e550a5cfc017249d2e5600b8d38970f005c7eb4815802e2052338c0170ce12c9e00b8b8695c7005c6474a15802e492a507c01726010a0e00b82829417005c9814a07802e47ea502c01721dd280600b92dc93ff005c86349fb802e4a4a4fcc017224127d600b901893db005c81b49d1802e40d20a6c017029900ae00b802a8b5b005c2d649a38aa243e235dc6bb0a3e12f24c1c71d0b0d25fe4bf8983042a370a4bfc9ef043225fc610824b133f37ac71e49939d860c346e1498b861a3d124c1cdab049637824bfc219042a25f4714830d1db925f610c8215064a384a4bac037190125ce4f189d70a0227424b6c5bb158d257e3a38698929735a41258d92926707644994941a54e4ce2395c5930e5523060f788c0927f07c41f949318772257a495c66112fd0c2e1cd830a923f00ec20c4915877645ca173c13505cd18a6077944885ab0b5431445838b52160a478d26903650bc62d482f091a306044f648c7973e2fda216c0f108590bf609282fc8fff170c3ff48bd8ee64222433c36b1f9920460f894d68feb151ca2b47f1802e0b1c17091348f271d74a15476d8b525232395c59b28f51b6e3198d728c7f0d4c80846298c5241da2c1c6df293d155e3b091268a370ad4a0b44eb84221fc2241c3dd2581104e29a92a885e31b7c17843f18bd24502126c6f31c2238fc1268cf0874b53ec724439394023c421c8c219042a50244b189670b52165c2d2859f0a0225b21bec5bb0c7d0dde22b8472866303a43f142cb9ada0a746a842c9a332430416742af8aaa0b841ef8219042a1dbc8cc8821103207244c5888a836f19843b590db0fea104a0d9c023002a06dc14d837703661b6c1578533059606dc1708331262e0b2413a89988593165c2d281b70536195c0d982cb06ee0b241d282171e4e18ec4d4892d138a48449669220866306cc15782cb059206dc1708331123214ec4d341b385c206dc0d9833184ea085c1bb8f08836706dc1d282cb132e0b243b182af0a660ddc14d85970b4a0cc432b9151134e0fc44ba881d104205fc43387ad036623dc4ff853305c2086410a80a308c6476c92e852b0a5e159c4cd84af0e8a1d1c89b848b133e07742758351027625ca157c1b7042e22f41d282cb06fa265c157837705923db42a7854b134e268c0fa920686fb0ddc0db82e1042e120a157c2cb06ee06dc1708217055e48fc48c42af855e0b2c1bb82c9036e0e94170837d132e09d40b792131026204440587c30ff2231caae872b11f227148c4923313750df61578377059206dc17092211032206c85f880b0fe6484c1c8837d0542151c73e437d8592488440d889106fa0ddc16487290d8627e21c8c2af05960ddc0db829b05c2165c2d282171e4a48cc4cd83911e4e0acc32b91890ed90e4616582c9036e0a6c0118217002a18ec6ab89a901aa1184ad942af85960ddc16481b7074a0b8410b839307220e940db82c906ee0b2c1c982e1042e0abc4cb848384ea3c941bec37d08d60cc21c9c2e11236249c48c870304ea4b4c0bb91a110262044405892d102e1fe440c851b24660b0c21d95b312410e464df89a30ec609d459394db055a38c2157c17106ee0b240db82170ec607b41578ca285970ddc16481b70432085c0c483910f2605f41658393130624540f6853922e60abe15792068727155c10c821707261cec1c8817d03120b242c1853323020dfe241853b06fd160e10c8217072205f40db837d01460b2c164876302d60e4c38083771946160c45ec63329c1160e3b1872711a2208c1f6835d1261155e0db8219042e0e440be83770536008c00a86da8907249c29a892886ff14e450442cb86fa0b2c198ca05036d0b2e10c8217072205f405183a512360b240c489bf0a721e4c4bb81cb02d60e4c39d870106ee0b841ef821508d6160c7e58f251dda270419882cb0ec24f1a1bec37713fe06da1bbc2c9036e0a6c1d28219042e0ee41e18a0f1256246a164c1b7074a086410b89c905920e7c1db89af125624d2164c1b705c216a410c8597042e0b244d782751e3a38c418786cd1e510b2610b8f0905920d4c1d289c905c2086410b839102fa24d40f683eb1032062450885570f26264c1c9870107be085451287690daa222c1658ec6859306dc17083a51392086410b837704ea26bc0c483910f2605f4508816b132624d42ab81ed06aa0b2441083ea86ef086410a82171d723c74790832d223e264a197c7010e061c14a3942c985c20f7c10c8215042e0d547df8edf1e420cbc16481c88667206485f882107be03640f888bd066a0722161c7632a7e4884477427986fa09e41bf41b7874a086410b82c3036e25bc1998a1507760e440be8910866716a42cb8376836f0b0c0db833326ce085c15f85970b3e194c30343338b52165c19989f5126a0ecc1bbc3770d9a3dca199d4b901a60cca1bbc219204d0cce1a983b506ee07b43b189fb042e0afca5c8219204e508440d889103da1d8c319936b06661c8a1bbc3b50b52165c366897d12610cce0518219042e1c043828393134e268c0658653181a23dc4d4907913350b0e16183a5139216a42cb89c70d9a25f2161c3a512ba120c1d2895d1392247c1e0891a836f0e9416181b7139225744cb83a929720e944a080cb06ed06de47881b705c20ccc16183a50b5208642cb85a5042a167c10b896f12b6)) (q (ReplayFast.packedGroup 6 0x1540ce81b913ae0a6c17080d903660e6c0f9820904ea04b41e2899b135e199c29d921b109e21ec43e90bf109642e491d816d2586459c05280a711c60b8410580570f121fbc86f9232825b07cc2aa82e101b206cc1cd83df11ca26ec4cb8667031226fc4e481710a6e486c3b0832f025a4ba213ac1b30736463c29d853704e908260d9839b123206241e2893512360dfc8c741b9833a01540b9801d05c206e44b389a7125202a40c481eb243e282450d87a902e20dfc85c955c8373008c0b9801501aa067402a81b30736085c0f981b9122224640c48927126a124c97441b983e60b840dc82090152487c81c8881243609d64d78189142108264ad818912c906e60f9855505c203640d9839b07be05c429b81b912c22384333896f24361d849748703025b213c950887b1bd6398c30c888b0d9604b20dcc1f303660e6c17080a92bee487a0cec05502e600740d9839b05c20f7c47788ff11ba241447b81ef0ab603843338189120605c429b817511e6242c90d876125d21c0c42792a110f637ac731863d0c6e222c096c6c712fa10fc097812d0bae0ca20bac189120614dc0b881b307360f1447c890b0ede4634950831d1cc501560b9801d00aa23bc0dc890480ab05d40b9820903660e6c17083df04160364157855503e60b0c329949b0146040c3d387a9207242fc42590b9110209d40b7921b15561e340ce89fd11da04bc096923b23e248cc02a82770d3d09d61f482e1124209d4aab8970858705cc9d281b2855f0074104817513e605cc49488e914363ba402942759236473448641b98f7e242a0bac17303660dcc1ea417393d206cc0ba83c707960074170839b037205cc4f98967134e09d491987f7101a50dc1728825130d05ce0d983c7079606344cc89cb0e0a1d842aa82e107be086410a866702e61fec446923304ea0abc4b1940905850abe2d485970b4a167c49d417385c2199c382876103e6155406c83df11061eb44288b5f28ce4974854923b23e200bc028817305d2139444787fd055d0ba684884290bae4cfa0b9c409011206cc1cd82e1041620f441b87a5001a210c05981732692536490041b983660e6c17083df0432085447f890511e623dc2ad86670ec21c1413a92330ff61fdc3fc888310a2203439c91f1286e480417281b911ea15d4a0483a082eb082400e81b307360b840ba88ff120a23e42ad86670ede533c8cc918f104220642998851247647c421d890b0a6a240c0bf81890a5623dc25783a1264505d617489c9143627f417081b307361dbc8ed919910421eb4438802f103242fc428918f299e199c91d91f12466459c04481750a260abe1bc856e82eb014420481b307364664411876f03e6155417080d907be082c44784e5212220f441b800d10864d240ba82af066625e2174c2e913ae150c4da45ab842a0864a0489bd0a02271a2a1c76103660e6c1709199231e476c41088190a6a028c3d68851217e21c42a1856f80da0b8410a923b23e248cc8b3934910921e3c858822885d306cc1cd82e107be0ba44e089f30ec6156c33391db2a7e208440c881b10a242fc448923b246615bc4d383c9143206244b3870114120a9c44592af0a2a0cca2b7d3230daa285a174c2e103660e6c3b082e92332463c8ed8821103214d405187ad10a242fc438802f06f2150e2a489f086f348ec8f892332aae4d249bc884885d307cc0d9839b05c226ec1748997079206244ae89bf25f24ba443d8881217e40e491982a724b90ba61b981b3079e194c1bc42c392de25ac4ab4209803a241c104892d05c227dc333855b142606cc1ef8a210ec20b0c4e283cb078e25a44d4870504ea48cc3fd87f91106214439c946716be47c436784e509fe283421292e514050b0e5098a210ec206cc1cd82e1231e476c29a80a30a922832104c907003a284c4fb8a2103660e6c961853b0152463c4b489c5078a1efc4d4401d80460b84163801d01ea47fc8e0867b13ee2884483892d03d60b842ae83df0b52009c01185a505860f8410487750b5626a4382816f0a86062c38b81e70eb204cc367856f0eba287a029c16f03d6156c17080d903660e6c1ef820b02061f2c3d387a9217e202c42590b92466459c979923b2a32067413b805305d214e4097869f8f02210c9a445ab83d606cc1708189078a28344b481710a7202a4aae87c1243d0b0e5108907125a07ac17086670ab623ac0d9839b07be0f444e281890ec60b0c50691db1042206440d87030a72029405387c3102e214485f889111161c94393816d209246dc8f891670bb21a7c2d54ee9814652ea49cc26b12713b768ff89049db745f447b4eb9a2fa269a753c1d903a23bf2740c9d102c131de0338c76900714e44014e6f86c607c445c4e5f83f203242a88e5d973e06ba71bc09f0c5e0a52718c1f7221e06b2709c21f220e1794a8f4e0b81e200aa700c39903ce0b448a44df3a4a2123caba4df180be25ea6f5c17103de41d26f3c49b03e6455a36ec4f51fb21b7417c4dcba6f6109a6e4c59f0b2e18326d4c06b00550e2e1c583d090c7218c4504d978b7a236a3f0c7e1045135ce01880748bcf179caa743bf877e43d26abc4b90d6a04aa69cc363297a4c9200bc01726e5328e00b95ca9927005cae74c8f802e4a7a646c0172afd1c3600b870c88ab005c22a4c7f802e56120c3c017030d1a4e00b8692988b) (q (ReplayFast.packedGroup 6 0x38f200ac219042a00520b9c21919d505be10c816d9ebe38fc1878f348117034c99c405583ee26348d9405383e6040a011c0d91bcd00764ee88fb0936275a00acec31c220c3c76c4001802a277447d8001003a125c4e5401da382275a00ac00111f612644e5400185c20074029805502da00040f980d90ed61984429884b245e1ff43d788a721b60b3c0828103264e1a24027802f0c3616c412891ee8003007402a816d13fa014c0f982e10ed61554330918b179a00540ba800122ea45fc289851502e50006170819d087a10fc20480d9041600048698de7180e2e0c43d802f00a216c42e9886d0c8a41fc44d87070116129c28c400185c206740f985370a261454000925d004640e444093ea800310240f982e101b21dac2aa866103660e6c1ef8001116e4fac3be85b110f6485c0178051217e202c445938704f20b3a000c4250ed61554170866107be086410a84ff00021a2482988af114e1b3c2729357217e04cc0b782ce800317cc2d885d312fe415c44d88a1113a1dec3d188952676180400085010851067621f81f301b21dac33090db23ea1fec85f88830f5a229cad88105264e1a2401785b1271905d6029816d03e600743b5855505c2085c01492450ae6144c28a8023014635c40b9c4ff084a0b8433083df0432085463886870c2222bc36784e526ae04cc0b7c33506a213ec4c0402383e60b8406c876b0aaa19841ef925d09021f2c3d385f309ce42fc445897f059e0cd43f0401582da007402a89fd2316014c0f982e10ed619840b787fb115e436c99386890b6200549a48023108a491443b853f0ae5005617080d90cc21fec1678bcd00ae436c8c5808d0ed622bc99386890b62102400a802398c2211c9a44015831a0b84330876b115e1a242d885f30c361fec167855507be0864011820b002a0a6c15382a101aa48a46a9897f0d521a9c446416f85c227f40f980d90f5a040c082876b110615cc853855507be462c5e6808902de139c0e481910a7e21d44198447269206da0b7c0d90cc205bc45390bf21b60b3c9a4904d212105be33093270d12111c826933282db0154485412d895e13da02ac01d00a61dac2aa82e10cc206cc1cd83df025a23fc02a8a27299e46640fa94d50a6a1c6c27f88211032240c44588510d9e47c421284e525ca240202ac2e111f20154477921b1102224c46b88f302ea1efc47b412d803a014c3b582e10cc219f40d9839b01b207cc09681730d0e45fc45592e9115e229c3d68851217e0414017819d02de09140b6419d85c226ec2d5837912ed05be02981f3003a1dac170812d02e622ac06c86610d0e22bc3d68105005e229c85f8851014645d429d81b307364ba48bf867d0b2e169410b819d0cae3f842b282e102de0e441bc8956833b07cc3b582e102e622ac06c86610d0e22bc3d68105005e229c85f885122ea14ec0d9839b25d245fc63885650aaa0a6c1e5820902de4c8c5e6837909ca1f820b9c1730c7618cc170853b180e028c06c8de700da19849c985f303e61dac90d9217042a526c49c41738c760b8433080d90ed605bc0b991ab05c2036433081f302e61fec16790db0c6a18e431d876b0aaa08542f9827510a61ebc082810300da0944027819d04d6237a13ac2e101b219840b987fb059e436c31a86390c761dac2aa83df0416462c5e68409011a015c13a8251033a497460387a70a6a1c6c44592290db21b5c3f0427585c21fec86d918b011a102406c8661059e17542f986350c721dac2aa83df0416379c29a871b12fe4d24914888d10821b44823419d902606cc1cd82e107be082c0178251270e4cec382879d111a022c13c41738c6a18ec0f988830f5a214497c8105020600bc8c5808920c105be0d9892113760f2c4b0412d85c20074330805301b21dac2aa81b307360f7c8f5954123b2289ca679199059218ec31c871b1042206440f888b0f5a42fc44985d910e2436c495802f04a2021c375879e80a70b8400e866103660e6c09680d900a605bc4e08a1b2a824764319863b0146526c4b3405380a600740b781b305c2286c49483cb078e3ae44b3416f80a647fc48e412d80a63b74477405583660b841e583c71db623ca029c2e1003a198402a805311fe23dc485875f025a209447a8b51121104b60b782e101c2156c0d9839b0432085448988f9159e208440c9357217e4c8c09982cf0d9e0cd41a888f480a70154029818d07aa06ca029c01d00aa04b4029928313e5014e0f58053143647744a9867d042a1ecc512915303c9014e2ad81eb05c219841ef8219042a1d7c0b9819d02de1c148ee88e900a6028ca4d863318e2417c30888af0d9e4d5c099833506a2261a0dccde51b9a0c3c6d5419da3ba269a0b9c67d02da4a0c4a6416d8f6625fa096c055031a0f440d9405593d200740c4818d05c219840d9805507ae04b406c92912506259a096c75f03660e6c170890311e61c0c29c863b1152235a02ac01d0ebe06241b982e10cc206cc1cd83df05360f14489805511fe240c47c855b01c205c43818539240e2b3c42686391042206440b8851217e222c8ae91f12466175c09640558312015429c89d480ab0dcc02a89b4825b1a94275405585c203643af866103660e6c105954123b254fc31a80a5014e208440c87c30f5a214485f816d10e2436c167804f21d61fbc3c48407179a239a00ec01d02e6) (ReplayFast.packedGroup 6 0x2e62055c0ab17f608a619482af17b2318ca8f822904960c9a199c2ad263908a61148c4b065302142688c5e8453021462f84cd18b60abca8f8c63049616dc9ee822917b200f40428c5f098e107498e8827106220a43bd87db112a17fc33e8329289611fc2c785850a320ab45e584e717890ca6157951f18c6092c114832901562f045d7829f190630cc196c5cb09c90abe00a82ae84532f6411480150b1508a60428c5f08ce312ca8f8c6304964f740428c5f0452119c7428bd926be20a444a85ff09d63152194cbf9188e0c7c5ec42c38066013c1248074855f02ac61f422780420a5a055cbd9055e089c1888c8b010a317c26680aa855f2f6418682e3010a317c1618c63055e1334263951f1836302406f93bf17320e440278d730f3620c487684d118010c9e6318ba11896013c2da94ed219235ca161c2e3055e171c36682c3010a317c26693e485870994a424229a7aa02165fc808506322f62113cbd906322fe20f0c03100ea4fa419441db84c6448a0e9c83310ba2e120c7c03526c1037e27084e710724cba042c085188102ae0f081d302c502160558085043e14cc06f951f0586135a06fc0dd09ba171caaf40dd8842557a055c08501ba02ac3a987410aba157c2b180df0982063c22e84690d2211f40648a5b198232d46548cbd0327144438e8b74831f14cc0e981db035e11f206fc0850156129a06ec085015614cc2b0855f0ac609842f29123290a55bc89485c909b612f4010845708d902ae10f87570e921d04709951f04c2461a042cbf908520d4c10680ab18c60c9c06f8085044e133c2618be5183a32545d48c97007a046c02b8249080e421c3c887970ef61f743bc906321224ecc11480dd0262063c0c9830d0905089e9f28085844e02ac6318327085215742b084ff12e60ccc132832d2ade183c2648c4f18ae19f42ae85610abe13845b28b670a22159c042433389fe4f9206fc0ab18c607842ae856103a6105406f84ff12e60584196c5330ac2157c1328bb90026006c0418e5f08f9037e06f822782ba316a06fc227085202ac1a98c5b0d86130c60b85c3082e20c43dc88270ef60104202820d0aba154c2af909127664e545c78b9717660cb408d84e9031a063c0c980df0f7622ec37d8542844f02ac6318327183e089c650815d0665089e20a84ff044d0cce9ca8bac844f14cc26a9397044d0cb65cb93a71765089e5f3830d18e902165f5803d080e08342af8563196a32a4611811b2746116c22e845700ae30e465e8d9f010a00342de861b11461902055c429044e133c055824b0d8607840e983330a260cb2199c1e10aba15840e9855f0ac62dbc5b28ad506de05840408b73168e3314206432d88522f64113833505c61324267803d0156092c196843f193e0ccc2498cb48667116c22e843d06662e9c65a432d99420cb49d1845b08ba333436d8ba7196d10fe288840b08522f6411383350d6a108410c87530be61d3c2f885ad0c26132401e85b70156092c9ee820d087e13842528c9b0fa2116c22e87d30666087221fc55d0ac22d9c29a843e866b1324267803d015615742b0855f17e60c3463d8515066a31d45b28b67212214dc92d883c8a2b07840e98513a7560582113cbd9085202ac1a985330ac2157c2b1851309aa2ee49cb8117003610cc28a803d0b6e092c20b882710620c343bd87dd0f7231d409880570452089c4429091031e064c07084828a2710a4055824b02ba144c62545438f0a2dca29fc53514f5146666384e719491456600830d18e5144e9848ba089d71a0463344e789c24242272c625056e195a23ec55d0abe276423e85370a6a2aa2253c53309b60b0e251855f0ac20abc9be82c317d9124e2ae8561092611ec6568cab0ace13845b344938aba157c2b18b5d16b6159c1964447888e002c0df443f9702158421f84418a022db221fc55d16f510f62b0855f19064df4663442998d62fe41f5c32517b10e8651e8a350a6a28da1c8c21f173609445cc437f81b6197c31d90d686f307d428086d31a710cd663c84e118e90cce19a8333274630ec60782a717e90cce65882ad06650cd65e78bb717960a842888bbc866730142888c08865f11a426d432d995a14446614329809e4442174c01901050b0e664832518110abe1578bd317e10abe2208c85061a304213ccae70d922b9213bc4cb28b5082e5028c8e836f192432785ac833b026c0ab8e9a82e70f843b986b682df1b740a484f6802b171c23f400180020054336816f02e6372434c417382de00544f78219042a1cf43b992cf036d05be4f7819d02de278c47d827512f200548e6819d000219b44f7827702e6099434a86990ca6082a13bc6d5239a0854036826b0be626d43b4893f103a22ec37b86c913d109d610c821506da447a0cec015043208541a991cd223e09d40ce836312ed09d619583590339082e39d88f0833b263c1aa89c6803b086410a860a802b23ec10c8215002a447c1b687b312fe251200ac01513de00740db4015802a20944bc4015833a27bc00a41759caa38f41888daa802b05d40b7836f05c20054110894482eb005410c8174833b27bc19582e1002a08840ce42099aa235d41878d8c836f0dc4562816e833b251400ec59f0b2e181c17080d903660e6c163821504d65294036835302ba26d40f883eb10421eb40829597003905d61968f490636)))) (q (q (ReplayFast.packedGroup 6 0x98c2e487e10fdf2d241aa8b2c8fc34bdc39e86df045216b23e7c31b1b9d13862e4812f00ba376418b95a714b613840ae879f0f962b146e747cb8ee646a2270d5a727a604bc02d84fd1bb2016402e87c10b9237746ea84e10ace377c26284591bb6071c6eb44e1a7a6375402e8dc317ae006c56b8b6716ba2c74270847b0442376c6eb8b2d0f3e52140ab84bd0a4a124a36cc92f1ead08a6334822889fb172436c860d0982178427e47c1a0b23cbc16f47bb94ba29842808a648ce70a6c3398291072611a41d247b38ca60b0423993630f5f4c149d047a9864a37ea3d3c4e505f11e7e81985e10c191e5e1cd8a9529a23f22293c62b08ad10360ec812f00b601649e986d909ae10342938932871f1adc30685e1071d1dd638f85868e73295459b849716751a9e39c87530eea1e24353878f9486125c568478994a6125c59446a786b608843534775962e29423a9d4c114ad1ce6a8b8ad714c22cb45ae8b1d16920884333835b18511bae5338b63092e2dea2edc70d0a5d169e01b92b888a355bc14a43779c9a37741868f40862f01e409742779caa391c7298e111c9e392c1078276825f0c5c260812f08a21dd433d859f0b3225ec02281ff06ee169c0848bf70dd5169e088847301c6282c25b845686ef011418b84510eea19ec2cf897b03fe11a40888a0b025205d218bc4511c9604bc2288e4f094604bc022897b0cf6167c72f87750bc217942ef859b0b3207fc39c85a7021202ec01584d702ba183c456869706ee1d0c2ed8125062d1ce639c845108d2354239cc12f008a128c228897b0cf6167c72f87750bc217942cd859903fe028c2d3845b0222038c0738a0b022e135c0ae860f206634243298e4703a60ddc14a80890f3a2b140518daf1cce007c30a45a78946169c23945db83ce054c26b45a783fe517c08892a701c6282c22b812b09ae4c1417b815d2065111e82d91a526f909de2dc86190812144435188890b1a210c4308446825f1144022897b0cf6167c72f87750bc217942e880f727a6119426284670996116413b873909ce04bc14d85a71d1e1d4c1918e7907aa0e0461245a78b4e176c75481c71d39176e08d84090c321e240e38e9f1aba176c70e47898c32046c2048e211ac23aac2edc089006e1a8c2dc85da8b4f102474c8ea31d42387c23d85b90c32083c02b8dcb0d8e2d8a097c12f08123a3c6ad8e8d1d16386435185b9006e40fc30c820f0f9d04be204812f1d3e357474e8e991c3a1a8c2dc8089006e18642d3412f88f61e2454e8b59025e13846af8c811d41139e7498e911d2e386c74484e102361a8c9ac84e68f1335844ba8ea88e7336dc6da8dbb1b72071c6d9471b830a00aa228c04512f619ec2cf8e5f0eea17840ff845108ca1314233854d099609dc38d85df0b3e07fc0a8860f0e8222b42f2860f225a167c2cc81ff06e204440718a0b05da0f449bf82990e7224947b5478587c21dcc2744609863e0c846f24451808a25ec33d859f1cbe56b43ba867b0bc24f4c304867b0bc217944bd903308a2183c6848ac48c13057495284d702a205742ef897b0c1e18241b890930ee61a5c329877d0f032b4c10d87068efb37bc192830d1fa918262f2859f03fe01141f292fb0252282c37544518eea19ec2f085e50b3e166c2cc897b008a07fc819860f225a342422889d10056058c28484c106ee182417b812507c64c140f38457021211cc3298295003e0de65838b0915fe2bdc1bc8b0286ef0f441eb93050ca6032c1bb445181764992091c4d702c6048c25e81d513a2114429747758cf61d662e491428eaf1d5c18c83011bd91d5e6fb830d1f811d4e6ad8e8d054e38ca3a7c56713b11d26a7087068e830444953812b14151ce67f087068e4f07fc38dd45f02c51c1e5838aff0a022c0a37dc53b0a6a2a82375c11108ce02ec26b812700551b760c2818100551a962e486db008a1a9236dc66d289d1b66ab8867a828f051c09546d783ee283c0f38109035d1b4623195b28d97073c8f946b787ca050c0f346a983fe039c0f346a784ba35bc84e46a5ab1a54aa34fcad914862b5cac695d2889f12bc22746878516061490a90448cf7172430646778b8a547232fc38120b50196032806103cd0c9e1f383e5064e1dfa320c66d0fc6123ca1c46398bca27943478a010b5a1b7c21f434587c20d141a1856f0136079a31ace551f76095c6964611856e50c2305c653230518060c281e6810b02147004173810a05ca2ffc08518ed179e04285e6833b02140ce45d9810a55b22ebc085249916ae04294408b170214ae84585810a39922b7c0852561158e0428cd88ac30214575455f810a19da1c7c085071d1576042956a8ab70214a364553810a1ada28cc0852ac114560428e5a8a2702148bd44eb810a309a274c0851c1d13960429236894f02149714127810a049a252c0852471124e042910285af021416b4483810a441a23ec085212d10fe042875883cf02140f3443d985a5402214c1f928c1103604286b727350fae23d80512af6127a1c8c08518ee10d219ac58908890ca602e8263237d0c9e596822116390abe2808b1904422caa114c6490d2d0786a3f837081570dbc1eb408597f20fac635808518be131c2668bd904520ca4055801518c6547c6048c0b180200fc2da841d104e20c43bd879b09ce300c0f085850b1e11fa0f0c39103c2) (ReplayFast.packedGroup 6 0x169c1d2809308ce016c0f08353107217240228081071e011434d8217024601ec0fb8b9f0361048e0499335042e0d4c022887927ea124c01589fb13a2130416a861102460e0427ec5a105ed0b6e02d811f239a20e40f084a700b6169c08f80810002180c1a985c9008a0b6c836866f20b2323c0eb81cf03ba025c4fd84cb098204ac27e85a105e60a5a27ed11308e50b6e41c81e1094e016c2d3811f0102000430185c90fc2569c16d93e287f31d6452542db9fc238dc239855107ae230c33d8f66823f0b6c08f85c90c0e17842d384a703c20d4c41c885320664f8c188d4eb1f410b6e08f85c90c0e17842cf85992946169c02d84a703c20d4c41c846709fa020403d903302460e949f14123808a1a6c9eb8bc703ee27fc5cf87b5191e06c426083810c21047e02d955100b602041f085c90c0e1a9c27483f903c20d4c2cf859b0b32528c2538839008a047c233851b27ea0b6c24985ab028a054c091411f83c20d4c2018a5b07c2172430386a709d20fe42f0859f0b32528c2d3805b094e20e408f93d3008a01ec3f78021191e223435692a5111e11cc40a84d128620c42447c59f0b361164091c6cd024522362d3852502a6026404e81e68fdf27ec26584c10a4a115c3d9c1870a591a9e02d873b033d19ce95287068b4f129c2e486a7023e0784253805b062e2234000845b08d220e42e4868f0d1a180c09795a700f61f843f785a70ce607640f1920d014119ce23285190aa619ca2d3c69d08b611942348045005612e42d385190ce71ecc26b45a783c60f8c9068ca7179232cc61b8cb90ce6169a446c5c9239a1a9ea9786068bbf07440f18110825f180c0db405b825e172441c805b03c20d4c3cf85df02c6080456245df8b9220e40f083530f3e183c3e58ac489cf342430744a78bbe130427384a710721f0435380cb254e11cc16093a1260a14b49b187472b691f060608473013e0b02353c7c10bbe129c0f0835310721724022838f2b4e056442992fd0fdd19ee52d83531c4a1fba2efc5df062f020418b45df894e1f0442995212b4e07841a988390b9217cc022806d00022234097867b0f3e006c02d85df0f0a323c0b181f70d4d223600087c110a6569c444c1e11072172430191cd0fc21fba429d5a714b613f418b47ef8fde4b143c4835d0ea52146386852889cf4f4c26284cb2bda047c41c81e10f82134426284cb08b24f4c428831909ce392c0e38e4490a30c6472643119f460c4479f47c183c2047c18c8e48871f00044f6834f071e1e5e39e874d0d2d184609f812a8a4b132c239438f82860e3a253c1e106a6047c022846908ca116c32984a70a4a1844040807b0f6601543e084c90f2d1fde0e789fa8f2f00043fb879702c6072c0e7944b02563f2401582b701411e5e00081dd028604fc4e8881529660bd415b87971ecd1f0629287c08fef1ab498582b710291f0608f874903c11ece267874986320c7474f461188ca56b2292c4a70ca613f604087f6871f0d3c2f0860683c30e3c308826503c2129e329860e83c3184413285c9290a1b341c7861104ca183c2e4860d0bbe22b42f09485025e20e402c87c127a6016c27e815d094e149422e801b09ae12f48d281e08a4b055c132847300321834ab7860f0bbe115c34b8743092614943d944a78c2209940ab838f025e006c00c85c908ca119c2a385510c1a183c2ef86970e86124c206818a88a33dac1918fb0881b0b041c382c4871f1844132812f107201643e0801908a22144ad3838f09a211942338fe114961d644dc438f8c22099442881572b4e057441c812f00b21f0400c845127a6016c27e8045071e11a406a84a7081a24f43398a5b0e921a5c3aa849327ea53823a4c1570e86124c9fa8748881b0574429438f8c22099442895a702ba20e409780590f82006422893d300b613f41c7839310a50e3e308826527a604bc00c883900b21f0402d84fd10a20574ad388890c22099487d95a714b61a3c20685c9025e016441c8157071e0dc2206c26502ae057409785c907c2124c30694850d9a1784206488988a23f84429ca4b0eb21c1c7cd47598eb22bf2428c61104ca0c5a3a5c74b0a5d213e19295a0909b53947c4484b9c9e3c541508fb48c2318441228839025e006c08f8e3f061a19ec2cd85e120660be479a4611823e18441928e3e8eb3125c58146119072047c9e985c90c22117422c845b1ebe133c26487af0eb220f416086cd0d5e1ad430384f50afa1c1c7e1483da742444c98290a326c6181c0eb90588007065c2de800290731794131867a8c2318447a9480d961a3d72308c11f0c22134423284671cee3ff46ca8fed007a16f415687fda5d62eba308d3d31e9e3d7c7a88f59099e13247ab8f5508f618423d7c29b1fc21ebc87b4611838e159c98a8b5c89c31894308411f89c2020408f8dd88fef569c52d411f823e1fda3fdcdab0ff30c6c6f2411f8aca296c3fc84cf099637946ef811f0d1e1fea08fc4e127a61fe46ea82631b86015c2608ddb0996377c6d584cf1bca159452d86030002172411485ad023e1fee6f1871d0dd5047e5eb846908b61a346a48dd709ca022401c811f1b991fe62e484e104c600042b28a5b0c061f848e692c504ca4f4c3fd82290b5a1bfc3fc47fb8e7a4a943fccddd1b9e1404a49835d16551fde27095a714b6473427082652b4e373c52d86030002)) (q (ReplayFast.packedGroup 6 0x278c02090cf104e20a43bd8857093e11e49e9884d278a3c3c04a801708ad285e1d288dd8186284cab7829b27ae2f1c89680e7012619bc2f288dd227901c6038805a816f284c14d80c3107253846e480b707ad237602188dc90b727440b1474f8e9e537454883ad153501c68b286a4800b11ec24f885510b620cc3cd800500e1284e14d88c31fc2030c50890d901ce04440fc83d6942355bca1c91c6941b2b2ca678ad694133d2c71f82ab1eb928165658ad715a22b0c1d892c894072efc63282ad17ed2806284930e93c7539c7be42919c823dbc68f82570521275e7208f6f04ae347a4d2ccf1131b337c1868d1a907330bc63282a117ed1aee35d84d8846f08dc01547ef81360a5c14a81810cde2f823a7c3b729c50e7e1cf8b4f075a2cd21cfc3b9073e2d02061c0c313ae18b69299530818709144eb808123d2030c13586950cfa03dc42782919c823dbc68f8f630b6e00cc88040c3818647a404089d724a603dc33e82450536180c130912d052211a4587926b11de1fbc31682cb29be07e4a7b84630e9e38446788e2b1c8a391c721804f08f620e23a7c29d1e1e3c346868d1107d518b67208ec71a3e3d8402794a88523030c130912d0c0618148f4808113ae494c33e82450536538499a94511c6e2694ad9953128c649ac0d980f71ece39047638f711a3e3d94027803307d63d8c87e84eb291e3d8423385db1eda0a443a78f6a8523133c119cf73064a3742061d1e90102275c92981b3048a09c413386050c06030c347868d11ce49aca318b0f0fde08cc14883470c92278a148c29b131a537a119c4691c82347c7b085c301ee01da061c08104e2099c8f489d724a6091414d94e10c5a2804119822d0522030c4544a018c5a494c454898da4d6087c3bf81f9279a2632316c0f71ece39047b88d1f0b7a00cc31680771ec118b607b867d08ba56cc7b2957507d63d8a2ebc5d70c5927f6617829d17ed0b2e724829d1e210a8e96a82cb05520a8c71549f3853648344f948c3918639046bc82ad1ee1275e8e689d693ef0a6c9d6442988520f5a4f9cc2f25ae2efa4f8c5b50b623df24f2c03f1b55278e1a689d50e7a1d3481849d785364eb48f448e38b7a341a3a4c8e30e920c6c70349d58dc60d324e5c20125f9272637191de938f13a4894417387c205cc28c84da92171394485456f87ce15bc00880190042559c64749c587020bdc2d08bc6851b0a341c086e306a1270650383d6937f142437389198a3224624dec17d079d26ee2868164936b07ec97e49af81360a5a4d4c4b309ed269e2d691d71415267e8df802b12b623424cdd12325f5266650a8a0b22791bf63b286fc932f1d9c3ae8b8a818f031c05d8b94922716fc2e194771d691c3e1cc870f1225263e2e385190d9926362f28514930f14642a984d8930354bcaaa497da01641ba493c5e32ae111f61f1843f08fa249a483c63118fd23ce387839891db274447640b78212042c0218a0f016e241a2b0c8f30ac125e696588f5241a038c0f3497780860254646814d024e13e238ac7152821162e2c5871692eb172c5d5865692e31464817496f8b4a165c32b496b82b606ba4b4c44d0fc5246e59d891b1659259e1ea8205285a02ec063926b12be4824089839928f2039410c802a92bf1cec4af46ef9b421bbc6d1496586d209c24b1cb2f16a22df24b0c5ff086d2576032823a92b71d141c2835092af120c28a4953a6de0be24a6d34f039e50e42cc8514927b1b8c21f493b8bfe10ca49cc3f5068924d60218512925f2b4c5658add2bba2b5a496c29b07ad24ae241824082df424c0b749298c42249e38785ac924b48f437085ac924311a481784dc8efb37bc3be8e611d5524762d0829692372d445bc49198aa6136a489c7130b59147628e93a0922336443768d92921b06ac34d490b8aa604aa484c5e708691b8e37186df0b590b8616382e107ce0a2c1c3890793a2079a315c62b087d24161b7827092070b1c17082d1051622da480c6250b5923fe2e9888e91f704ac3f848f9887e0e6427286e691ef0e1c1e648f5870e026c64c48f3870e079a478cb2506b22d32477c1d103c6044a466c5ed11990d1e10f877f09ca0d1c2c585ac91db06040f348eb8b76500c45948e983ae073c0d848a991d222a454b48e987720edc55448e78366039c651866f232249ac25295ae91cb53b43c3883100121e6c6b945d78cde333c0218be107ce06ccad785d7030227b409089e5072a1cec34c48e38e9236da42cc859093d12762b3849d2ac61062470c1f72095076e2e281da91bf174c45348dd81ce042c8848be103021ada46bc2f30b591ea63d49004916f27442c247ef83661fba455c25f238922a61e18b4e914f16d49da48a382ae05442ad419da596025e04b819c9143055c44ec15103cd223e2da926d26b52236102811091130cf49a84853809e17545d2462d80860174148d3d7012616643168290909f1b44aba4839806a01cc2d187908fdf28041cb47598da24f4a353c483048519ee0ac815303cd18b60d9802b04860604176862c8b4f2e7c0f344a782e21c0c8e54317909e267a16dc059285107860be81ae82470c6418e8e54823f1c34293405b80b6129c0f08839023e048c18b91cd0b924f8c00086030fc1048e02d808105b6119cad68001023e048c444805a8a37156c015438f93a21ed2091c2db094e) (q (ReplayFast.packedGroup 6 0x179c4b0401796122bdc5428915160100160ed807324a6001400b810b04a22c3ca9880b684a31a3c2e2912d0bca239a05bc0730216076c00280171ece19f407b8f09016e23bc2f195928217005c0ed807324a606cc08581090bae09444fe80c901761d3c03c8291808623b401542518bae464419481db000a01cc128846301850946002875903b5030e7848f671d8e3d8c5108f64802f076c002801701862c3c2e9912d03b601cc002867d01ee213c14840c3802e01cc061867d01ee4644a7c85d31c82347c14885b7006649441288ec6802f076c0399253002e0324454401783b600142eb846900e6464408481b3018619f46218f610c5a0174a7f9419019202ec23580170df63db2316ce4112f253e22ebc1db021601cc002829b161e175c89640b788c63d8c05b8f6483b7043c0ed85d380e618b20edc00500e60a8c061829b0ba6076c42945d3853601cc15180050c4a2664953867d1ede257c42b8f630ba63d8422d8465262e3db44cfc52f0df5174e2e98e411af200e410d88a690af01cc14d82a3000a18944cc80c30cfa03dc63e94191ede3d9c72088571ec2116c2328df31eda54342504857a65a1fa44148ec710ae4234aba4999a86650e48d649798fd23b1a4b9c23b05da00aa37dc9d90df62aa429b8b7492cf3b7c1258fde92971b7433d474b83b21d2a496ce7d1a7a095c80348f595ba0ee4565489787ca27b401581e7024a0d42070c0e1267d17eea2f8740885338ac72280b71c8d05d62da88970bf501ce0ba829b00e610a490490b5021e514447a443d887a4bba47ac0c912cd15762ae95710b59223e453888f11d701046aa44178b6a4edc20b48b38dc217c20a4c14913511db61238f028daf252c6aa407382ea0014061829b0eda010c0858109017601e403982152656274436b81e711ea0b72039c079000a11ac98b84632b6602ec23481090216010cadb942d053619f407b93ad07c248243b993e10f9619ac63e93f100e61fac4b988b291bb19bc55e48b3970e00ac0938ae28edb10a4953807d000a1db499c8465262e0a6ca2f81ff13e61aa44bc91c70c9205d4a1692090f9619aca2383d5126e25cc4d3476d8536517c00281ff254e27cc354897902ea1924a168429238e038c0ff919f00fa01e4a2f92a72b6e48243b993e10f9619ac989893727e225cc50589f91aae1cac3b64429853610a23f6cd8d1caa0a7c78d46d780fa370412d86b68c7318e4af6904b024e504c50a463980fa1f2c12d867a8c43543c6a844eb9c92376418c8f5282eb05d40648175000a0a6c27583d50d1e188485a868d07c2263c23490a1227a039406191bf01ee44a4af08785070a2694a778ac71001188600282050d1e4f841f080c305360424894889d0fda1e12275c9f702e907e61f181e682d305a4690407380e63e6a0bad2a726720a6c002945f03f2436410289790d1e030c346810f2bc2177c45987450f964c4c9528937131e0f54569821b070a05d20fcc0050bbe517c953810f018618e48c8892d03f213ac08880e31166188403e94851b921b5c2a58717133e0dc4562801e91670014061868f0bbe271a42ccd7b1c860a7c7854639a8be18e4002829b03f250cc4bc4639800a171431282170186043c2ef868d05360f4c31c8853a25a2842002c0050d29207e53f8a7506ba29da033c067028a10e23f4c0410baa092c45347e5915205f41cf425184a2214a12dc079141e083636e83d2830f02740c38456816f11ec24f958126b90236354914a80e73b447c18f8f278a11ec42c40058186284c33e8dc911ba02dc023916508ce172403880c908ba4c5c89180050fca01cc71c8e271d1a288474a40738fd202ec07b881f04b6529c01581171f2a00cc10694f1081202343bc879110aa01cc24f824908f63bda40fc0331d823cac796824907d51fa678c8d0b1a8228846a147e5a02a34d4250ca7915ae14ec56e400581863724a4280b70b9227e445691231426119c98b916525ce1174064807111ba464433e80f7000a38d450b8e2b1c22213450c8e4684b702ec4e84005854216f412d84a11d7e3aec75e80510009128615082491409096e68b8d131a32345430c847b153a287c29d8b5c816f266472980c311ba464405b85e50942096c4f144a1840a452a12dca1711ba464406180b7237e012c89185af043e26642f9867d01ee28941a98a2711d6523c459825b10521f943f48857217e207c2509167213a2c52513d191065233c2512ca17016e23748c880c3237e012c92892e72246171c1948a13133219f407b896d19f633bc6818d0f0c36286c67f846119fa11ec5a18ad106ce2d8205bc999016e394a510c61d1431287e7fa849e816f030c509899917ee285c46e8dc9290a19f4a908e2b13c6384430d80b7115a08143c2866d13f2171c72a8a1b109611847238a19109a4f4ca7b4a1b8b761c7480e4a19811a11ec9c493c4816f23744f189991c2203dc05b94fd009e25b24ccca1911ba464406191bf003600640078dc91331286650d8a1911ba03dc4f18ed70b87170c02782492701286e46e94fd143202dc0618dc9290a22b44fc85c71f7a0c946f140b791ba02da50cc8dd2322030c6e48a19237e003c00c801b1331286633e8a13018655bc6e488dd2322285c50c8a1b01ee0a8475b89e3009e0924a474a1b91ba53f250cc2a101ee042419488391d6e) (ReplayFast.packedGroup 6 0x1af635e88e692ef1d944cb46a583de423a227c711089d1a1e352805a81d703ac34346a987ce1aa20dbc345036d18a60a08628868b0d14000472f8e5e0002128c21f04a116760f5859c8d071d94341455f87ce157a4b9c76522ed253e1db894e92db0a9c9c34581855a1602372c6e52829259e0fb954692cb373c71f83251ebd252e6d58dc7053e352211cd06f04724a12499cdab1bc60ab46a44925ab561ed41eb491b81260ad49b6802b050f060414349079c8a391c7088e49144238aa47ccdd31c860c3479c48f18026144a476cf7f1c86235e1928dd28e931d247f848cd88e2115c2a3847685d3004417447ef952a1fba42bc71507a11fbe9908b4e8f0b275410a83488d4f266c306460b858214c414c45db830a2852298c2c107020b121aac531098a176a164c8f106aa525a002c6a700090a2614482c0850f06cc1438396821704940f340058216032c002420589422b5c8c68aca821708140858071000a0b24160860b08e256242a393a08eb329e456e83bb15951d0e010818527951bce0a292a50ea215722b7c56f154d1b6684984da8da31d7436486f68d77246c5bd46a781020812143c28711ae0e52333cd57205d18e62a98850829b053427c425b84b643922ebc4af0a5515be5498aa916a22a3a254cb81154e1efc59f44839642088459843f181360a621bccd271da609247274345800a032ca5d43298d761372164c65300090816a4a80048217479c002c00505920204072c6cb227902de57b875902150096492843e800b009410f877f06a6001405b81ff05fa0b2412f826106da44f4087895f2b6e039c35393510ee203241af80e4816f00943b9820505fa02dc12f826112ca480c93583f124110bf610f877f00ba49ac03240b7840a494c3b98025042a02dc46691910cde039c8a683450add02de10f877f229646fc4af8482804b009400291cd016e2ad2012c353000a0bf4164836d23a217cc5818b0715da2c2457b8b570daa1b24acc802485fb0b24040826a859302dc0028ab483b71d645418afa83870ed40e140e5950a2c24581913115ed02de12281db016e03942f295ab05910236ad581ff011903960ed80e51a1207fc00282fd2a760d6a17ec6f31c7d039605b81db048a03942f286430593087c3bf81ff24d60232072c0e503fe076c002810f019247440a1835302c213fc5848b07160650ec54240e5816e09146e494850592076c89681ff13c2001407b913d01ca43f483588ad13f217245748aed0442341476b8ec929de25b2164c1db118e44b405b8245000a1714346868f021e028c2318dc92ade5784164925307364e4423580c905fa0f548d28b0716062c042548a848593076c05b810f0d1a07fc1a989e1000a4e4419440b783b610f40ed89b10bae050c1bc82451b82087c3bf81ff03b62784002810f24d644f44af914b0ab6019406b8483016e1dc45798b0315fa2ba457b8b090752199c16445d783b626c41bc8245043e1dfc0ff81db24d6257228dcb0308222bda1bdc66f2a0d0de60ed8d288653175c57b42fd8e0e0d7c12dc7451249076e03e807903fe09140ed825b065255bcab3919101ce1fbc35b425b84b609140ed932b042a01f403c82fd028618e41bc919101ce1aa404d8b270ba6283c0c58c99024a4c341a6437985fa076c10a825b048a47142cc858f1392050c46e941903fe01e403e932b06f6342400283790d6e471c092851a86f3091410a80e312e64d341bc463983fe0bf40a1825b02c50bf612281db11ba50640ff807906f6096c684800504820d6c17e85ed02a60d7c7ab425b82a209140ed932b00fa18e4194956f04b518e600281db02a20bf40ae93131b8201e412288cd03fe0dec952837886f71b44aba42fd848a4cac03e8079048208ec2cc825ba3221fbc35441db848a0014896825b290a37240ed874d0cd619b44fc85c705fa3424819837a85fb00140ae93f126261c1c7268ddd064a3ec20edc1db2626057431c41db83b60bf431ccd09225a00141bd8153048a096c3cf834f0b8a1e5a17ec1db0db2096c03c82fd21fa0914ab78dc9000a1c1c1af873d206231fa17ec24500f207fc97387430a12566a0edc24504b655bc6e49485225a01e40ff800502ba1d0c87e81db10ae1dcc929836b131e18e43be909305ee0bf4a1888e72bda1e1447c48e7870a0bda31cc07d03fe00143838149141618e242bc00504b60de40ae824503fe01e43a18151124e4fc489487968e87372407495b325ce467cacd91630e7a1d0c4bb425b800a096c3a6866b0cda3b8c0ae93f12bb24c4c383425b9dc6215c904825a90af1d0c34c425b82ba506400295130e0e215c0ae815100fa01e40ff859f0dc213e42598a0b0056079c0c2825b141e537ca86485783fe00140ae95130e0e1b44adb93f08da3467c368869486f72bb4574837b15ed214e6d5824b1b85051e25f81468b1705fc2c5484f87ae3d2a2ebcb0315d22bb457e909d0442175a2c5c1d9126605f42c54759876a0ecc545474f8e9e1d6473f82531a7d1d6612a825919ed1d3e7ef8e6704ae34da339c6731cce385c1278e7e8ce7259c12a82471ddd0fb63b483ec8c5b1d1448345e7830228522ebd0c122cd0d7e27f867286b70d7c57c835b15dd174e1f1894a841b2e7c10642518efe120a0edc751266e31649e9867282172bdc9158b02816f0cf48fb839880e7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47248f190e106a60dc40a18caf07a208141b8833d187723cc81781b89873265452d8c379c923e7c12b8d22840b34a460882049867134c849871510021bec98e8e4e985b1bec614ce4f263a3de2613ce4f1f66095c6934c25a1ca1d440124c239d8e347c9848f60874f0e9ca128aa8874f0f041d38b40983f2d2c5bf83bb154930765c083c1154d306e84984d49823290c56c849b15ad2e360248c10951f154494e44bd99262e3425e4a8d951e2a345538a3314f242945524b8d88563f62496cb170df624b2070c22101c125de4bb87610ed62e3260bc0ed1c1522ce33888b2982320540b04c0fa59e0dc2459c42b1165302e52d8322981344ec1ce4c059dea3bca601cfff263a39ea5fcc7ff0b8216dc806492d925a39f498e9000804b051427c873d00492fae2a98c928d0717e434140258e8a1d340124bd385f204fc0b0448788de121c4044a3f85ee0d2c2ec48a789b2207e849830a8f531d143a687510049049609282f886470c8c3d4425999a609646b143ab87560f0c5a0426f97d609ba297d30d20650d6e5518497153909be5fc91e704dd08163ac820484df2fe400280010d2a193c3248bfb17f214bc4538bf904de272c29780050cfa33b41ad8d671af636243f48d5086b70d6c51f80a9103d2ef637886f51b4917fe5de8ab48a5f300c5fc826f139633b42ff80a312be118c887852f17a5300e5fc8694939b2b2c56e8ad714862ad44e68ad08bff2fe4a3243918bfe079c1c880ed00552fae0fb800500022faa600cd791ece03ec68f4bfb8dc640ca5fcc9cb17f240cc36f85e1036e1e5a5fcc267158a38fc7a68d1d272a3b125fac1d709212fce4e89104948f004c9ef435786ae291a5f8d4390ac12fb606780bf13a12fae4ff815e91eb23d455a437d8e3a0df25f3c1f1280d2bce54283af15e52f966788d0d053e33521bec37d219d2f866a480fb1bb1229e70a867d17c2229a520ca41245629125f0cf4d1d8a56fc7ad48a7914e364a5ecc61b26d11d4e3a98b48914f335c6c780351ad217546c988a71b1d0df6839837c8a7f14ec29f4bd395aa29e4565891515b92f3e69d832519c526c633789b0979b03440244bcb8cde239a5e4cb8915960d8c56d4063886e51c403195c6978b5494a3840a1814220546d44bc19fb64c747334ba780362e9a559cfeb0dda3fb21adc35b156526565218acb15a2265456c4bbf88ca15f25deca43015229e25dbcad90c762b725d6d57517592afe05d91e28f1f1e3c56b4ab1828a3f64ab8824084b719242a9825a948f2afc1ac8ab0947f28fc52347138e2618c25c4c36106ca2d32577caef19ad2e168128b8517123dca577cd9304ae35521abc36506ae2bba5d9c49101e246fa1a7c6e3069d2eb6a078431191217ac1a74ba981522a8a5d3c019031601925d2c5c922352e8623d8b5c9737151c9444911922236525ccd0171ced29a629c8a68972f419c3ef84f509ee17b4a0d4b958cc245fa5c7c0a915552e2e2e4951c860b0c1471e4b89863639025c3c10b05f52e168128f4a955f19c42454aad955a28ec24d8aae96bf535c1f9942317112c5e5af8b4f07822a5a0ddc1bb162e0c341928f1e95cf3f4c704830d1d49149e9828ae68a4311dc23885210a4d2e0e5a685f916952d8656e8acb07462b225afc3b507662aa25a3cb4f169214d45a349e1a9a20ecc4f047a98f5239ea5a1c77b27651a46a588690867f0cfc1c181e686170c2c4a8451782e2145a594cb291eb52cee3408de2966f06a40d181e6966b0f9408592aa9657163c8a143239bb20c8c7d14a7b94f636aa085c12102152ca63408f5c8be356dc0db866b0be12c663a28cca962f38b471d4b0f8706069c1e84b0d956a2c1c2fc8b0494ab0b0452a82c495ff1ad429882f695eb0b7457a4a839baa2a0c7c541f9a95e1ad4092c125024207e417b4afb864a3932091c12312c92be68cb8fb295d70c7c57240579c22391402b822a8ad3391472585691c7908ae2ea822a95d33f841c088c295cf32ec1e84ae5861a3cda567ce41263a3d824fbc9f726592b1e71f8dcf061a3cd255bce37078a4d8a315c34b0a31189e313862a95370f2c47e4a958a8e4ada446c0e911192a46338893c93db0a6c4f649c5943227123fdc5991309048e09187fa95170c3479f4a83864a391253fce47064a375a53dc3231ca9289e5138e5094ef4dd49a58675066129d61258ed894bb544c55b8d9894ab0a041e8423384663902529c53105f52946298939e9327092c4c94a359c8e4d747154a279bc20c947dd41b9862e06e22aed1a30ab9284e0208a12927b0f9449e4a25a006366c0ca8e04943f579496c4a198082148a50bd4432969284e01c803d1a950fc60be83f094233cc47294a05898e11da4feca0b111927de84093b293eb153426e49ed9c6e3f8228ec4710a3a11da4f0d2ed154527667698fb30496393a4d3c9a71ef518fe31f94d31eb61bb47af49d58ce212424e2cd7b006e374a154cd891ca20aa47b745238076354228fc5230a3e11ba4d8d2bf050526a6266846e934f3b241258e4285bb4cac02e932901ce0b724d2cf6b1f620c8c6ee498b9bc2262c728499b8b160e2a4ccc14328fd120624a8480932f073c45f469383661a4a0edc8a903b5243615a890c92f30ad44e2494d85a22532097c345025d239e98d8c8e88ab163c22a472b8b421caa397c72f13e9) (ReplayFast.packedGroup 6 0x40bc49482b707a2475c38d88f2933708640dc496980e605741b68c47037125460ae947c8fff2fe43ff8e870b663a0a49dc5d50b6a3142463cc1709211e4e7bd931d1ca10096039815d00491cce1f182f48bbf1acc26a8c0f08d644e44e282b70bbe269c4e9841d104e262c41989931469177e14d89c511f24c744e9841d1b5638f47238827061220cc567935d056e38aa012c0730e6605440ab86550c9a032c8e392a70bbe03a435d9469004a12cc05c47358056305c4b4473380e6017c399902f16561bfc21b473380e6193432a89b903721ccca9180132b4e136450b8a5b08564a12399c36d188d1c8657d8ddc8db3305c646848c8d77304c49d468387ee1dda2f0c62b205d01be019806e8aeb022c9a844338db206e2045d16f011503beaa280ef01e610ca20cc72f23ae0b62045c4192aea163c879407380e614340454073811601cc2e286070b3640bc4fa456f9caa3b641248d2c870b31fc952408b8116032c039808b10760aec0d982b90b8a0a6c23180d3162e0e1433b911b01850e1612285c50c0e166c2f18aaf18a9022e039883b00e6022c3bb85c50536183c30394910b3617842ba84e90d060adc4cd83850aa225aa1c2c3d1070a30ea086c0132969022e045860f00e5022e03986bb011604340ff81608117000434182b70116259c0fb845f1719022e1b6829b00e609141308683056e0f446198373048a117c8508beb011625542b78e111c864c2467846bb8b8a2cac3034683951e091414d8928833706640cd8d4c8aeb3124463931d17ed15be98e89511a6506f6694833d037101ce039928300e606f415d90ab00e60dbc1b581bd07ea0adc1f0856f14b630448b78d2924a22574a838bf48adf01cc1b7836b037a0f2c1e286330d76300c2b784a922b22dfc2fc8f9e8aaf2b74aea8ad6837b01cc0de80cb215506f60398633037a118c069836b2aa244e439f855714b63044247848b24a234a22abcc030e423d9c1e08f9f183a17e45bf41bd80e618cc1a9955122721cf40de8c11151e155c34187330aea2e02399c73509361ccc5514735954a1cce1e08c008aeb15d45bd468394c6299c5328c391465155e2ab8c3f16ee2a8c3418b788aaf299c5308a65287628ca0dec36b0c6606f42ab8a8f22721cf4aa8872103d61ccc5bc8b7d1702307429d8e030e6a45d2399cc030e661a0c5bb4733980645642ba47218ade4864546457589fe2dfc22085f9028a4aec37d8b528aaf299c5308a650d922a3c39941bda2721d6caa8836b0c660d4c0de8575151e155c5bc8b7d1702307455381f31c061cd48bf45578aae2ddc551868398722dea2abd42f0aae1b2462b4557a85e315c3418557154915d656e8adb15ae45640f9872114f106f689c875b2aa2298454787930aea06f40f78a3b145228b451c8b511fe628bc90c8a2a8aeb15d45358a49147129ae8ac853b07824ba47b6854714d5292651d868314511e4e5248a73147a29c43418c0a8e6728cc2ab8a668e4315d443e889110fe22ec62b86c926ca1e4c39983a90e4214cc29a88fd24622ce262bcb7f0d062b7261fc49b16fe2df4a1d8aa498730f042fc8f6e85b31fc416c4c0b83de15d2601cadd15b62b5c8ac8a7897d73c2c5cbd31d1c5501de07d807696c3080c286816080e7569c0394aeba18a0b7a4a8c0fb1a4108c601a803f19b901ce03982b9021e08c2494cb17159d08c603982b704e608c44948353125a34a414d8a8f162e315a496cacb15b2290c9238ac292530a6c03982b7048a2b3c5478b16882710ec209423180e60a0410b86330eee08c449682d305a22544aa285091251254631992d9073a30e2496cd29256a2d8461c492987ce55142f78beb172d08c63bb807307ce0adc10b826b04620b4c649851909ca0c2a102ce431ef6095c690407380e6034c10245e986122bac71e420580e60d4c06585e904d608122f4c0730196118c235865505760a6c2f48b17125206cc59584c310a224b2494cc0b08f245bc61f8245159d17a603980cb08c611ac15d829b0c662c5c4a8864d0caa06cc14d863312521acc8e48c93180617a43f14929843e1dfc0d9802524ee24a24a8cb17125a300c8b7927d11122542601cc3914b609146014c57a4a224a2625d27720ce4d4261fd251187d24a67208d1f006624a261fce411ede347c7b1908300a24d525d1c26b06da4d42494ce411ede347c5d18f628c531b8c6074073821e01ca293c48d091603c4a7f44879caa4c747bf4419a2de55d4397948705b1022e6a8931d1af501ce61f80730b961b343bb80490d62133426182bd0a4e24a475389710736334423f80010c66056c284808b1cba075c0bd804b0c5218ac23c848711f2262c20c88270ef622147228f3b061a3752494c39b0b961b343bb84cd05360f441f190e3039607544948c4b0c55315652d8c4f9c924c747bb49559c923ddc6c08f1112aa3e32039cc3f057a012403983c90aa2136c82d81b88c5345bcaa28629187101ce32a87770a12056c000829b07a20f8c4dc8a5b1896117c0dc8383070a158c0398c1705e62aba625d1a70df6309c61449298caa0004319916f187209ac11782311896324c494874d23ae1c6c16b48fb85b2075c0ee88fa835b075c0e781ac989708c41178c9323ae0a0a61fc2bd21c230fc1b68c47011630ee61d83d0988f512c84984d898831bfc6494c3f857a)) (q (ReplayFast.packedGroup 6 0x169477c40b981720f5a0c4c4d70312176c37d95108313062425b45db843212dc9be418b821202ec44e8719024e062a25bc1ff096e232450a43918bb60e4238cc1090ab60a42046c4d1099e1c6404680c900a927be75682471dfd023600285cf099e1c640b28081127a13440ff8163027e050ca57816501024a1c0a281df03aa2cac366808d21461bec53589ef1c463832535cad315cd27be7388fc5061a37e249ed51d0d0d1c6626784d10e322a3c38c84d103fe01e403e80c913de3972398ca871449179e0c285e68e33133c54685cf0d9a1bfc26784d109924a1c00285cf1656181c36686b10b522eac23f86c303fe1c643bb837105720f940a1893d011a05840eb8abd164e19e45488ad30df6383454494810bf22a7a38cc0050b9e2cac30386cd0d6216a423f86c314d601e403e87b315222b4c37d8e0d1512520438c85f90e622a7e5c08b73154e4b6c9504a918df62b9a535c5cf0d9a16a45354a8f8192259a546c0812392020489e4a8995a629c65bb85f916f129ae0ff91c9084629c238ccad30e321c1a2a1ca6b0a8529ce56a853714f129ae2808a6a94e32afc7404a6b953e14dc5b247198436393a33fc67f0e3129260ee812b182d286e50d8de294772ae455d85351581274e4e98e430b6e3dea51cd5151ca128d601084b3029905be7ec816e914f35f46c488df1af50c1e1838dcc845b08b495a47a799be229c69647338e661e9a518cf971f6e14447d54a2f9a4203ec6bd4347868e2fea516c653004928ae7248f67063e3762143c021050e0a624d0c1f125fe03fa15ec2bd1f390d1e1a389c88ebf26849ad46738ce62f023a7c74f1781103e29a840e86ff1d7c1bf4a298f524f421cfc39f15e1280e05f91b092ef15944bb49f38ec655624eec9f3140525360eb894c9203085c48049bf800200144ee491b8e7a26fa41ec5c710791eae3b587aa8fc3085c48d429187c60a421a2c3450fc102161f180848b3b0f7c2ce462d8e9a18b21aac70d06a905ce3b98172851b085c146419da41a0672253c539094d0d1e10c8346881f0ee488a437f89320dfa203c407081d08e611c940e944b2c4458585391511160e2c182351925066e0cd8a248c031364a6493452686305c300802a85970b2c7b34a178bbe3b6216bc6e705ad283e1b6953a8297166c36f814a93eb327441347a98e7a1ea24d0c03b24e1266e0f98a30932b2acc7f4495b82160bd24abc44709ad1d560f187550fc51d2e6fe8e7d064a402231cc59b0e9618e24a4c7e3091a19d421b48a7864a33c23a0c6bf02521c52397c0250e82116c232872f02ae05742bf89b914b60b6c4bd47eb80ba25ea397c02508b61d0430789b90e5e47fc52d85271a523042397d5a7004a116c45383d10b9a1d0439783711372055432680010eee296c29382b912b60bbc548472f914e0adc012846508d2116c3a080010b9a4724abb896706e20f4439785270fc651643384741804a0db43f5845b08ca1d040ae88f189ae22ae84981b88e8309acaaa94910bc6122c3a048a7804a119494e84692b4e0c8c19b8aad162e30047b986c914791fae012845b0c521d06ad3872f94b626e238dc6bd2912255a314c26104be0db42478ba30c51149e24792510a4d1c5660b86710fc51abe9ff81ae8c53122c24680612905177e6e183251c210e764d08fa2869734346b680fb1e21066e0cd8948857b349c07d8d868507475c1e84187845e0a0a061cf631d8e3da406f8f3680e73dbc3768f72804b01cc9f9807302a2055c012807d0186512c81780cb0b521acc3a040c380e61c6c01280c306d60f840ae815702a2229c15b83f7078a2bd40dc948905ee1764609834a804b1c6c03980c306d60f840ae81570c6600941fb83c50796043415e85cb205e2cac3f592830d5e4f6c22f818714b611e42ef42bd80e61c6c0ab80c307c20dac01283c503720436a4488f105e9009638d807301860dac0ae8157004a18cc86e84010e7e04342e58b2b0fd62a3c9ed845f0916296c0c3d50b18050436039815d01860dac45340c380e61c6c08680c3073a061c2e5847f06e240bc36f8c0e830f0adc0a8821505ba061c15e439d80e6030c03c807d021a172c0ab80cb0d262c5c23f84bc818704342e5871b0186193423f80010b960ae631483708187030c38d807305d204344fa82b9057b2cac45542b98576271415b829b22de23e44e9841d10621e9415c83d1031a47fc52d8d8126763c4215cd16f0c9a0dcc38a84572b4e296c4aa40c38e3601cc1748157004a0d4c39782b9057a034c2318b1701850ae631982b9256a0a041ce950d13291cbe38d807302ae01744fa8083008612f46048b16897b37445728e40821b01cc0ae810d133606e4a6480b887170f941b84187856e0aec03c807d01ce52ac354916f141e0e2c0c383d111a252cc50a410d8e3601cc0ae815702a204340dc89f50caa0adc15d872f097a44ec82d84d8897b00041e883e30706144c0f380132916136426e872b2126151c25e472f8e561cba4fac05d0106004c496cbef0b3631b2494c5f90a09043638d807302ae0094086829b12d22c5c4d1839c821b057402e8ab11252020c2cd810c857309cc15c8625053224b489d8b172a1925a6a868ace9253017463681b88e370dbc039808112d201cc38d85cb02ba15443f5471b80e600044b485cb048a0a6c03d807f08fe) (ReplayFast.packedGroup 6 0xbc44b440e582a2042403c81ff164e062a05bc08b019602da063c5b9178502de0c280b90366022c0638005016e183c046808b01462ec40ff8371216649ac4ae81471a52038e5db8ab4816f022c05c81b3018e0914046808b0a1a142427f80b903fe00141a9836f01c6546c3c18113216603a49eb80b713c2308a05bc2cb016d038e122800501ee09ac93b80e3022642cc17e80e9129a090ca22952f29c1038e05b89d311523d8468f93ef1ec502e604580cb017207fc0f180e3011603949f0873f0806020427380790722058c09f80e703fe058c0ea8081021201f400280f707aa0b8499484eb1dc61a7a1c8c0b901160394084807d00f20f542e985970b521b3409141e38a1204460a2816281c7038c1eb40e58172039205dc08b03fe058c09f854101762852073d34b14ee167c64640b9800a023405c8025011607fc07383e103c60424088889c83c702e4073863324d6051c0c2d1c92279051e1b783e103fe001427f850d02aa20ec3548c1312ba34a456b8ad1158629e456c849503de2e52073c005011a02e401283d681c7032c04540b98116032c05c81e303fe022c08481d701ce023400280f707ae0dbc41d895d1d0a34a455a8bb7030902e6045808d03fe44f403c815101462ec42ad889d29120f5414885970b5202c636681b8811702340ff80050116051c8e381dd01ce44944d681630a1202e41a483910162512c5c240b1858a183c05888c3161902e600291c703ba022c0a380e3135a07fc0b1912501d21424ad2850d01ce078c0eb808d265202e41d5829b0c1e2b143398ee30eb10eae30792cb05463b8c58687928173569428e80b9158a0e1e3f78f4a816337847bd8d891f723e9c0588f6e85e30bc41d58aa9075a2a4a178caf31611051e1c3814685c307fc35b82e10abd051e08792a7011607fc2418147238e07740b180e303c60774040807d00f207fc28486bb0a420bc4817812286930d241a685ed22951486002860f056e03dc16e8ee30a420f149f0873f0d3e155a290cac5125d051e04581470e4d13563ab8a58828f120c0878081254e022c0ff81530d52135435b80e3028e4f8439e90330ff6452a0a3c10f00fa4a9c0ff84d50d6e120ca4d8a0b254e043c03e808d08ee1b940a344d5a54e043c0a986a90906023429084d5299514862848483011a471c0f180e301d2147600294cb119a1ddc2cc85a10dce189a241c48307ae0f84087808100fa01e4953808b011a07fc00280f70a12054c33d86bb0c1e1aa407193e10e7a1cec39f8521047614749658ee30d3e0e4c55a452181c620948198a0b23ee23441ea451d8476183c2388ee313da2ad2241c08b0e4d0abe157848289ab2adc16044b794e22b5a1c3c50d250d0e0e9788f5c822300144b7838681170234002808b004a0b140458005011a009408882c1021e054495386a9156e532a088c111000a02340458025021e0544a4d83d107c614c450285fa82230234087815d000a022c01282c1011a13640ff811101d21472045c4b70706043c002808b10760dac04681ff227225d45958bab0e761cfc46193db2b6a4a9c0889439072e0e9c4b444b781160fdc1c1800507c202340ff811121b2223407185e1175623321c3c5e707a90e0e045836b021e02340ae818991561362045c10f02ba4a1c1eb81b3021e05440ae835303fe00141c183e501164a9c35b8c1301c606242998975118654120c4c08d09aa12dc404408b87ca06cc04684d9011606221c1c5a5021d08de4fa90ec830b3df476b93851a5506061e68387030206141c18237243902e623885211c6e0e5a046c0b9011a048a388c9ef1dc9176e9ba93b90dc2540a2a0c3d70365032693b826c817302e40648941017114ae2c2852b036207645c3452b83461adc17b4323a60a43dc14b87110a5102e605c815d021e011c477926b03fe42cc08984c102aa001419182450c1e34a410a895d2a5a282a191c0b902ba23bc0ff850902aa49ac35d810f09821434265808d000a03dc2a0836b06de14ac89c83230e7e1a7a295c0cb08d2117455a852b037225e437d884a8a8302e428484c10a1a132c1a9808d125e05540ae926b021e011c0ff81130bb606cc505812b21660db406581db0a821d2a2edc15d021e032c1eb45418a821bea27ec53109fa182a2a0d1d325590e2e0cb8540817307fc05c91c9022502e61c585db017201f404684650a9a119c0d9913913fa230c162873d146a1c1c4d2438b81020e2c05c85db02a202340ff84650a9a119c95382c51826001446194451371176e0028081103e02e4262807902a202340ff85db2a06419caf6873d0e8a1d444848c13291206e240fc5c91279176e2ed808d037117ee03e807903fe1c642fd45db817201f42ed836b0dcb08640ff83d1161e0bb450586b68bb702e4040807902a207fc00294890d5208ec2d283e107ee079c6099169021228fc1e28381000a03dc2328fe10e0e29722d2c08106e10e469a285da840f0204994910905ba1aa42cc89ae8173023426b80b9040e0dac40f4207817206cc040808d09ae05441b8838b040e022e040807d03fe12cc7ec8a0b142a412c0c2809b01161b92103c08d09ae06262ed830a8173023405c836b11e102e6040808d09ae01f40a881ff06e20e2c1e880b90b1e165c103818909660e447ec40b9811a135c1e89287031212cc05c859f042a))) (q (q (ReplayFast.packedGroup 6 0x14000847d07a9066e0cd85c50d1e0014000868d0c061c342d684b521461ecc0ecc1d9084624620cdc603084e17143478005000216b434680a1094a1304211845b03be0a5c1518a8503360fe43aa87e309ca0b2a252c005000216b44048509123210dcace44278d1e45b21f3c1b515090cd6419877b00a211ec19a842687cb14ec5344113950e044a1c2c5bb0b2905de0bb927e85d71c24175927286bf16b41a3c23517f50d063b8914c86533ddc3c38dd8864f0d2417c4323803a00045f642f181de4b6212dcc110749077e0d986dd094907467f58ee10fd239a2070c039055a4d045d740c38e7a0d0439940ab8ed20d9ca0240a18ca60284301868d0186074434785c5015624042a984650a32135a061c25b0d1a1a3c0e880a10c06171405589010aa6077c070826105e22f1406142f188be38dc04f8323256a2022061c0a101c2096c346868f03a2180c2e280ab12021464272855304c211bc2a8877d06de076caf180c284b71a3434781d10142180c2e280ab120214642a993d8815702840e8868f0d1a02ac234812f08d6154c28c84d2815702ac2be81df01420384132800505e20014000870705460dbc14983d68157077c05080e104ca001417893110aa21c1c05582a283bf02840e8868f0d1a1714002800104b604ba070c653014203840ef8551239a076c1eb82c91e95077e050868d0d1e074409785190aa6135a070c0a10c061a3c34685c5000a00040708649068d03861b680a18ca60014070834903a2192415780a10d1e1a342e28001130e06dc2f186f312e20ca2070c1d10c920abc2e295df290a06dc2f281df08c611ac00295e70afa0c9c00087010e8a0e1407043279a4a1e3c7cd40e18afa579c002800115a642c41bc856716f22d9c5bd8b5d0eba1b4c1498a470df64694ab48999163a0384596429393fe32ba0efd485036e179400280010c920284aef81d1055e1d14347868d0b8a0a4c84a81df26220d7c1c281b70bca0014347868d0c662b4c3dd832716f22dbc5bd875d10062a8c2c59338864f42c400286330ada159c24b837908be1544af38a9d198a200c5b141df9856077a178cc2b126e292a149c1b70bca001432481d10d1e1a3438b82930a3e263c48b82f107aa0a8c29140a1977e0282157c68f138d0286002867308d2028461585c52246077e6928a42814300142e280010c92577c1c2868d000a000433986532bbe116c23284690b8a448c56983790846472487089670df646940c182930141074635b868f03a2191c62c877f03be0f941f39129124e2b4c15783268d6f1a3c0e8864718b2077c329920d185e04bc35b86bb17ee0a7c5d846bb83be316435b846913b91adea2e87068b8703ec2e146af803a548a354c05d0d3f010c041468780ba020a1ecc25700a20f62339cdf10d0d17f65d785810faa16242fe40b3810e40f43d0907118de02cc1d78c60813b027433d464580864fd417488790a25189e39e8773181d182611985fb8c1229ea2f6c705075e470a2f3d19d102117863b486f68bb3013c12483d88ba71abc0da44e789ce10722d4d33b24863182064d34b019116967728e230e21165eadd86f50de23aca2c2c1b50b0a0f3a2afc5930b1e4e722abc68117a115065c382fb00420bf2291cc011495148610f92b48a3b16e4362907e844f3f84574822705e913b617a82f70042247213fc61b04fd139e5098522828f051c1eb44db858256e414283d0892b3d3498e8e3e890700640088083803a020a21fc43f068217621ecc0332115085e10b89d107550f3638f864487570a5c14a87f10b090e4653280a9154d0e365828a4b09362c0a1a4c0130036020a17ec05901e90b8621584fa85bb3d1468d82571c790b2e0eb8a4885230f741ec8b24850710ac514426d9aa2335412b8d88840f163c2c9895283ff1494238418b8b9a00920c2cb4b154a2dc448a8b7e83031a04582416b92f215d20a3c2b50505044e58585391621042e26e84db09da111a084c5b90b623eea074c61b29e5039e03e826c81cb0e044ad40cba23a1bf2063cb7f0bf22e0205ccb730bf22dc205bca79154e17e4552409b8c36031a046c3d729c1022e489900e81033c8c73882a11fed01f610f877f2a76443c28a407981360e3448e8b86803b07fca308005016e0204307808b016e0424046814303fe0f942ad80b9003a4a1c03c401d80fa07fc42d8215003901e604580b7011a032c1b581ff02121adc0b5807d00f2050c1f2855b014603944bf802b0522042c1e694df097903960408ab5128a29e456b8acb164e29cc5fe40b9811602dc084808d028607fc1f2855b02ba007410a808b016e04240ff8079010202340a183e50ab60a440ae807d0056042c1a485590d6e032ca6f8181179237d200ec081065607fc59a8ee3003a285205bc08b019602dc002860f016e02340ff814302c21434a9d83531402219c05c833d01770f5c0ed84bc817334a449740b7811a050c1b689ac811b001405b80810c1e022c06580b701ca02e404695a50175039605c808b016e0234ad28081021201f403c81b30ba62b14a6f8f4a811b022c05b810900f202e40d981ff02a2023404982910196081c866408d811a02e400280e5004a0afa072c0b702ba02e40d9808b014602340738bb101ca4ea2073c0b70116020404682dd02a201e405c81b3014607fc5d894e10e32) (ReplayFast.packedGroup 6 0x184600e8a5a8b6f16f42db8fb880a703640294601848a23747714409881202249d745eb84ca01c22f4ca2d0581174603d807f0055168e5eb85a3177631a41928bf68b4730f41868bf68b1716d4937457d9b1603ec7d0414d8f5205322b8c01d148515b69d881308abb14042b8454faa923e8a291c1ed1899147e08b802a86870d0c4ae40b981722b521a8d5db06a1142e7a58e4106323742167c661059d12163b2848489c336ac6f1829b055624cc15084e11ba113be2938a5a841b014410644e1a7ee371a269c0450d0d12d600d8013010505de3858176895b004c51a44a58ee24172061c74d0185084e09f821285c31b84170418b8ca2062a244c1f5003a266a217c1f30f55109e84e8b5e882f1f849eb43e380861b62031c5e300c5086610c874087c30e6c2f4437b8bc62f121a7c54b01a62a6a198c69902261a5a194c20325010abe28689fa83bb077434a91cd03ba1dcc34b866b0c1a1724a42914f1b82077492b87730d2e19a4a90905d000a06e417b82f9070240ac1e28743148e23320eed1cd24ae37041f081dd290a0abc81786bd03710776904868d03ba19b433591cd000a19f4329832922a20454946850b0f9611ac232843119a217fc45343298ca607746e091cd06f619b4337874724ae19f41948ecf1f3e392419887e91eed0cc622d846508d2507c7ce8a3b072613840dd4329800a1e3a0eecdc1239a0dec336866f0cd61d344e592570402001400083290f960544a89931103ba194c1988c7d27e21e04ac18906866347344e58dc106f6495c19487cb2622194c327866f040205440ee95130cd21dcc1f080050002116c6f8855d0f02241a194c7731b824734694837b0d31096e27780ee83cf54dc13841dd8c4a0adc2568bf083a3178c0899128837739245458dd8824f00b433a91c90fc50496340890e81632d5c5bc876f169900b633a87e301da122c215842f0bc617bc198848f0b3e166c2c784792b4e02c4093802d02ba06ec0e88125257907467f087072a26079a0ddc15d03ba073c0eb81bb03a209140f3870705461ab44e041e7926e36147d68f8f1c9a3c4c01c935d107e4ef20e8c15d1be20d2436694b4837705742358920805b123c05881270cea1f8c0ee81cf03ae122c2f185ef06621d5423c82690b32163c2f7859f069e144c6f8804302c611c42898df10bc617bc021952f0cfa00b423784cd0ffe0d242e8859b05f2308440081bb082e10749a98365104e168c0e840b18cea1f8c0ee81cf03ae122c19887550162079c2898df10086058c4d48122816319d424583310fc603b4217848f0b3616642c7825b0652182c05843298ca6166c2c7802512f60dbc366872e84b7166c2c786cd0cea122c2178043010617bc2f592f70b3e1f8c076802b085605740ee81cf04b6119c0c184d726fa06e212dc6010371079e2f785e304d106b6474846b0359049e33a85991c6e50e43f14125885610bc2f185ef07c619d42cf85990d2a1294092957d27ae033c015812703ce25ec694842723fe096a0f3c58f08ba119c0c1859f019e2e7c2cd826b04d205740f3937d0d9a135a0f3c611099206e2093c59f085e04942f184a50cea55f40678b9f0056045c1f1859927ae028c34a818d1d0a07dc5f691ff1762079c1948489071a11b40d594e0824b10bc33a8127094a178c34a8489089a0494a2944a5894a034c1f18599089a5272252c0d3085e19d4093c59f0fc6075c0e780ed140d049633a87e3024e118422e80cf0249049e1f186750fc638dc21785e30bde3f84093842708ee167c022847d973e46ca213cd2904d62ad2093c4590a9e0e34a858c4e824b16642c78657024a06a423b41258b3e10bc5cf802b0bd617bc44b812518a604fc0f34125824a47fc1c641258b3e10bc5cf83e30cea1f8c71b859b024a20e4093861087c74ad42f792d8801700dc20e88310f72002c3af4195806e18540ca800b801604c21cfc033043a236c3e9849916850836044802f01f60cd49fe41d9808a020a0cfc5b70d0241542c0419b86023d220bdc36d05ed05ce1348251294904be49b8a390dda1fb2089c12f08d6044a097c11308ca0834097811308be1a343478005000205cc3f1875503ae07744858c1682e7044c2a6800501421a3c34681130ca604bc1228465099a05cc23e83f882e7133423e8c4e822702842e2868d0d1e0014000842702e6004400c80210ca604bc39a819b08d2133c22d863902f611f41fc8a8502263e720bdc17b2365066e346812f0d1e246432983e307c20e7c1e78c4282e704bc0ec86530d1a1a3c0cd817312320f5c0ed8c42833704bc32481d90ca6109c30185c50d1a1a3c0508005000211a426784c108b621440cf84a51f3a11f41fc95e70fc65004078819a894b11f4543419f8ca61714301845b000a000405084c110a2133c234812f03b2109c346868f033e289423ec9dd09ca06e20cfc65303b21a3c0cf83d7162e3db20ecc6530d1a1a3c09781d908d206d48d9819f1379077e0eb81cf035d066e00280010c0617142d6868d0d1e066c0518469176224620eccea71231066e0cd80050002180c2e285ad0d1a1a3c0fb91b303b239720cdc0050002180c2e285ad0142066c0ef84b9098200ac106c07f0091077e00280010c0617142d6868d0d1e02840cf81df0ea21b7c35c891b084600ac106812a83bf1a3c30185c50d1a)) (q (ReplayFast.packedGroup 6 0xcdc1f340258b46015c00580251ca21a3c1228d291dc6055c00e83251f76262c18f86b52a1a4ffc06189350581030e2d1868f0016394402b80250186269c1228d29063e54344c583251f763ee478b801d069219149cf841f0c41030e0058057004a53a478b8ed5048a34a4771815d008a1abc061950b1f0e007434a8a21071a02bc7c940c3848a34a4022800b0d5e3e1c01280571e2e3b54160845d1f262884a8540af88b255da012c68f001639441928fbb2896262a005c00b1a52037c771868f00ae045c31089a713a6082c0ab89d9032e191c4ce878705360a7c1518e4b023238f484986bf06d6174c1eb400b81be34a4771806d02ba544c3478057022e18844d389d3015e00dc20e882d10d6082c005829b053e38440c085d50a0605d426f867d2a5e117c9a589068017037c1228d29003a3b8c036815d2a261a3c02b81170c42269c4e980af006e1074416886b10621e943dc8827209e082c0058195031a54240c085050aca066406183251c2217540ba867d004a0e441c941998c2a19f40ee817507a216241b990ea830334a403682451dc60574a89868f00ae045c31080df134e274c057801d00021bb406185cb08fe2eac15c81dd0c2902be01b841d105641c4416886b10621e94413904f0416021c7f08a110c8e09f45f480af01b217e46f3850481bf1a3c08b8621006e015c10582451a523b8c0ae9513003a06044ec819703323f8450885b112da16a499d837306921c743ce80c310ba4e7c4c980de8333045c310868f030227640cb8d29008a091435780570416021c01b950b08b6241c14f824b26763b2c9c58ecc8303119408b8057058228447f0950b0d2a060208bc2451a52007402180570416045ca869523034a066414e8463120d06662d181a500ae34a40218245003a0d2416c9523022e06644e98ee3134e1a3c01f841d104e1dec827950d041608440ab831f1c2239149d9847908c6391c30e90df080e0dcc1ba869d0a8238f20d2c5a3048a34a477181570086007428981170332274c4d3868f007e107441590712a1a228c02b820b1422406c15f861b257a0f340d289d8833311a42d18d2900860914357801d1dc6228c02b82bf257a119c22e91ff11d2542c2468638822f34a4771815d2a26055c0cc8469022d06662d18d29003a3b8c45180430d1e054400089a713a606640c68b370f0e016428f41998b4634a4771801d1146015c10592bd0576284430d819884173adc1258e2a8333168c694801d1dc6228c95e82bb14220a6c4e989a70d1e00fc2ab950a822f119ca85857f14221a549e489d88187395453a8fba80af168c02b8d29003a3b8c04b8157144e182450b81b904961754107865f0702395472585b308161a8c08b86210186570c9b182991422391c30985a10f9a15043c59084822f010c15a95af121a43dc13b4057848a34a400e8ee30d1e055c02b950d022e0f8435a81990416010c2d183491132144a105d44b058906662d18097051904ae02286ae822f015ca86868f07c206642c982451a523b8c3478057025613444d389d32a1a007408b836b064d045e08b82812a65045e9cf87ef022e1a320ccc47f00ae54341f0868e8257015c0cc82451a523b8c347950d003a0d24021815102ae007400087f111ce04ac39f859308020f842958b1683331a3c4ec950d03320b1c31080370416269c4e9935b104e20c43ee87b90f4a04c40ca831f07c2002408b82a91c221ad417c832b0455082e69482451dc6055c00e8001008a173c1a4812b91ce082c3a6873f0d6a1004607405782560ad402b85a302560ad415b8ee3048a34a404b815d2a26054416a84d1098e269c4e98bab130a182c1b884e706a2209c42e85691326262a16ac5a302560ad431082b705363b8c1228d29003a025c347800113b22eac4c2860b057216bc2e78647134d04ae2d18ee31a52025c095828d97560a52095cbab05be168c7718d29012e0a5c1c0815702a20a340eb82d5098e04ac473804300ad0b7e2d18d29048a3b8c0a88157003a025c14682df257a015a16fc5a303ae19140d7428d8b460b5416f856081bf0114357828c80af030c35b86210d1e00dc95a82451a523b8c0ae951300ae0774196898b1326284471e85b10232037c4ec81970f0e04c472187b1008a1abc42e828d899215a206fc68f023238446948ee302ba544c26884c7134e2cac725841b01be1aac4138e4510ba017cae0843880af030c35b86210d1e00dc16382451a523b8c0a88371181e0caca0492fb0e9a2bac14688e7008a269c4e98056851b34a412280c30d6e3b8c607874d06e250240a892fb15d61b7c19586210d1e00dc1638699051a16bc2e789a700af1074413898b13261f7402b46b79dc61ad41c082f705f60dac34cc1170d1e1b341e885af0b9e06343c389a6818709146948ee302ba544c0a8801d069206e4061865f09f203bc5138a17049639547228e4b0dda4f0a347c8531bc11a360c687868d0f07dc349467383ba0dc2323c197001518e615f94e107f117fe33692d917650c563768de485ff0c4c17f83151b5917b603d815e88330a0420c437b8cda0decaf3439387ae18221c8c46508be54bc2f986330722360472483930bfe0c8412b950b1ece348c8e282d327b60b4449c439188be18441c68c110a4e0e443104393872625545428b090bda2c0a30ac02512e9) (q (ReplayFast.packedGroup 6 0x226c42e90650a1e4e841608b08845300c40018d8301f63e620c9c4c102260014000853301861814301822908ba21446ed8de30326375a114c03117c2000a061c0310006133c11480c31ca908a622e854e8187133c0898557022614cc23986030c0a001400084c110a2133c2118031048a19f47cb8619121e0a6c1508f1b0d360e842b04031887e133c3d34003887e000c08980051a56133c696871d14cd000e26086050226180c2ad80c320ba00c42678113048a08a438e8de51fba36340018e548453044c29984cf09821814002800106624224114847315c627b452787c10c1500c62678533048a0014000845d10a21584018871d147a14341f24031800a19f46f28fa31f2e28c401883eb198a141c7c545618a6600148a885608187001400085330ab6133c26086050c061dc4061845d10a20e842b0c5610e3a3e8c5188cc48ac31bac4dc43a18a120dea061c423099e1304299811308e6030c03ec44d00f9030e3b8873f0e761cf40898005000214cc302860301861ecc1f2847d0741030e29987af0032006c52582c10186154a2adc4cf0226155a1f2c3e514da14dc53745579bc612967de83251ca5082e1058a5280fb1304089905d0ee6129433695210f2e10fc3028603000a0004267855722de0b047f08a4b00fa0db40ff8b9b0996112c15e85ad0e621b040da9489236501f6133807d03ee0f5c0ed8c008aaf155c96c850901dd155e08986050c0654843cb85250aa738dc889862f0c161b0221fc14704ca048a20bcaed160e2f9c57b43ab86321fe2157cb9f055d063e7218cf1031e3912143c80d0929068e089847706de00541f08113048a19f447c89c3060e068c15a829b17b22e5a0d1c1130c06171c266801508ee11b45d580952a42001400085ad07ae068c067919317da355c1d54147800a05742668553028e0a1c2ab808f087e4af2143c5530226051c1628043057e180c26184cd1fa2133c00280010b8e5484236862f107a4ad43368417050e10ba0a3c5c7000a130c2a98557011e156c366807b00860014000802b239a051a2adc043000206a40d181a508fe084c01545578aa61334267811308ed15566ab86cc8aa7171ca4286cc85db16fc20e409381264af214cc02105da0a621adc44b155d09461ad8a3280a321344f194fd00a24c1a11fc251047d10fe886910b11d210fa2a0d16b0b3914f68b587c8839345ac0e4453ba2d61e32295d16b0f8d148e8b5888a8a3f0c646e943e187c2279472143e1808200f46e94307897a0f841838daa8a3307dc0d78c8703ae10fc8874515990e07dc0b081af03ae10fa289c1b9067a048a282c143022d052e337814b2a0e09ba1a1c3b90ea501961a18065055d024601982490439023e047809105a913a6354802489cf0ab484144e590ea14f204ec099013912de8e48490894305f41e381b0815707c4055449383e254f2240c1f7117d10fe00e800100fe01ec08b41eb83d6129a21cc1450f6910be02f88c6801717cc00542c780ca0b1a20fc7692b32148a20dd07120f9102e7348e6d0a2239c2203cd65032e3aba200c33d0d790f9e0008a4727321cd421a43d9805a4d2caf343a387461b5a1e6c3cd048e095478043a38746091c12a8d6a879b3ac41278e268747358c1278d4e8727168c45143438b460d0a1c8c5a3114102762d1809c86ff168c32243758b461c6a1a8c5a3087d0cfe2d1833e80f3168c03c40e58b460392086c5a302190d3e2d18b868653168c5d343278b462cda16fc5a30c550b662d1896085ab168c33d42c78b4624aa15cc5a311c101962d18064812f168c04b42af8b4616aa154c5a30ac50a762d1855a851b168c2a9427d8b46146213bc5a30a2908ae2d185128423168c274420b8b4613920d2c5a30925040e24d94ce818f1dc419440b980be1a7a05bc4b715ba2b64063801d148630440f980b701722b240d2957916aa040a0d2c3c702fa07ec29981b0817302dc25b801d148607cc60880c715ba25dc05c80a3034a4be42b98ad50a6647f20d2c70515b62b6425b887d1122069458683ad0d921cb20d2c87d11221c1456c83cb0d9206941d490e6834b14cc29a88fd15a902de00e8c111486031c56d8ad915ba12dc4bb8555016e12848f6921b10f621f4448810315920f6c38283af26321c94374867e82072ad44a3894324320f142178ac2818f00745658ad915ba12dc5218c1123d602dc08180a3018e2b241d191e10a6614d40ccd1fd15a9031e0fb80c682072b6456e8acb096e290c8f580b7182207dc05c8ac9018f031c5e490ae818f2b74299853515aa4bd48d389a315a6273205cc5a315b22b7425b81a5016e02e456583a3003a290c8f08c15141a14d406b8ad315aa05fc47040b9896e2b740d280b715b2031c561917d156a0d3c05c8535180e15c2063c01d096e290c0f98ad915ba031c0818bb7075a0dfc9748ad1235e2b52063c60f24323e7c25b80c715ba082c56440c7a432031c0cc820b834a02dc0698d80834b14ec0f7921b217654620cccb3f0bf22cf2081c60f156a2c0c5868b090206367433c80f3205a123c2308b010a6a404a081cb07160a292c57e849901b625cc24088af16061eb408181eb23fe2a120c3c187160906566d58dd51bc2337c2db83d8830f02a4552418197062b2a0bac7730661045e2d181f70b4d037e10182ae8187061c47340579186) (ReplayFast.packedGroup 6 0xc449fb94fa873b0e74724830d002a3cfa15ec5e3057910c68438f80882f050c9dd43eb840202344cb81f887cf00942778c3687cb171415e43a1a5a22df21ccc48912462a621c2c1db109d0c6e18d955486fb048c2f281e886ab179415e434f8b920af2118c04104610d1e01f803d27d90d162cc859105790cfe0fb8a008663051428492248643321c882421184220af218dd54b0c1d015e1628056862f0eac7af430b867e0d3a176c66d2a5505ae19e816a833f2ebc916819e83370c6c0cd42c7803e125215ec60d0006181a15cc45d0b92459414842a18b92528c8dd860685231b6c245428f8f461edc0cb856c80d7000c035428989a60092143c01d000108f600e8a4a84530074000858f0b320d1a0ffd2850f0907a6ad18003230d07360fd84a0838f2e4c23d8a23106d049630e8257054204920d1c17d0571064e35e9489058d062611e8024829300ec01a804119a504fe09f83ab179d04fe67a8c9119b9047e933853c8227000c34a410da78241f2061ceeb1ff502c61278e28811b08040a18be280fb000c135406ba90a453c0914063943e08ea028c2012616077400e840300a2048c8a28bab16564424012806709aa018ca57847f28960dcc1e283c70702291c2e79117044e0d5a033c01d1821014610090ad0e761cf498581dd080640cc8ef814302c601440914063803a0432028c05d003a451426686b52896130c9ff83490d3e46cc29682fb14a22ba43988b0d071a404a025cd2b0492394a001c003009639346ee8377064a00547d8404b80060014000804b03ee27fc5ef404b80a21814025866d288e5282025c0630c06014403584310c0a00140008a290096000c37f86cd086a006caba80670846044c1a295210f2e0be431884f9098a11cc1f382b50615018e301805100d610c43028005000228a422784350036006437f95750096018c0018113239a117408f93a108b20d1417c90e107320b041e8805680d7012c211805100c6000c30293110c0601ac1bd843724ee117422c844900361bec0898bcb057a3ed476989ed1c9e365c693406b800a0004514844b23925642031c6030006044c00280012696016c03d807f18fa030c39a40518096000c002800100a2016c132866d20761fdc248405182264734025805108ce134403e81b880a3000c08980510f2e4a92028c003239205941308063039a01ac870901f022618148e6804b2622180c002800108460144058802b0aaa23c2028c005000211741aa837b0df63e146ef8f9d1f22071c02884c91f49018e00191c9203e044c8e6804b26220014000930f17be04fc0a084230056018c05880c10d36023438340b189b60f5c02b4063884611642688467102a06e407286088097000c98891cd0c0a180c001811300960514031826500f601fc5ef81f7000a0004a238a29018600ac22980b1029210d4952862d051e0f4ca6f850a829300140008734818700140008149095a4ee439e905c816303041444063809618143018003203e00140008a2917560622025d1cd0c0a180c0018113000a000412280c30526407c0b282610096076c1eb8c228097001400082930096030426d404b979a05941a991c921c2001400082931d0227440f4804b13f219b4a50872b00d606e46ab802a80972f3414d9059000a000405884370862012c00d837b226e313c0318bb90f7616b4230872b145e270c98e838519e102c6000806b0f760a44058802b152a068c0ff8b49165a2a8c5b38b1d16de064c49f41ff8a86524c28088d5092e12445ac41a385222de45988b4d16d62c845538b73213a064e09d80d902e214ec40c40c384c6180c3028345048a044c13291cd0326125414380c3053650745044193a39a0b22061c605000651f203ec0310c11014618b909309ad00c61e8853107ad000e001803100fa0c6418680510c0a11fc79a407d80620144302847f1b9e0c046e6403180a218140018e3f1b560c0c23f8e3c80070144018800303450146018807d0186044c0c980510cfa08a415581ff064a184c50d42ab9f7a0a8478d42298006044c018846d0186064c155829b0c5e08a487b42ab85560c847de42298186044c0c981ff031e3dca0ffc32509c206e20c9c0c30536044c028843f0cfa33c47298e55006a0df430c861b1c8e38ac71b90f7117a54c4720818f870206e2061c67d022610fc02880c3031e33c47298e55006a260c83982ec831f030c0188e4e81870144122931c80a3000c476801511f100ce0198ce48063044c00195210f2e133425f843f0c0a180c122803100a2030c33692d9092203b40458461031e154c7f0931d11d9030e002854d0a8e11844dc93a105823f841fc40518a9a0014af384cd137214cc27f85470aa207fc66280a300a21dcc3a980c3162e4452061cb7b122a2a8a028c2451372579c045800521120cc4061945100a20fe2061c29b090e063c98e88d68063180c08995210f2e133425f84ff0c0a17cc018866d20ba1dcc284837b266249dc575801925ee030c23085530581030e0028e3708c23f8452585fb082d00c630180308007132c00184cf00fb377c72783251f6d00c628484308007044c061803100061b0c2ab4031806211741d0400381861c7401880a3000613fc5c08b632b4e2dec3b395eb28cd00c626080c30226000c018857d0e3a14cc239807d032619f411487af0b0e))))) (q (q (q (ReplayFast.packedGroup 6 0x28b40e895a7003a304452d838d004a083423c852708be018c4b3829e80c7296c02e806312ea144a14fc14904da0814a7a8c27093a159c5d4420d88c60834acb801d07cd08360a3869f02ae0074354846308d60b6c2bf80250f1e06ea0e8c60f085e0282087cbe5053e043c0dd834b03a221642e18a431d6e095c1948f1683a306ec14f845b1e1e022415e8f1703a23c3423d8335041a2154124849f1d6e19f45d241d183a22e2a15ec25714850aee2e482bc82170aec207810b076f0edc223c003085f051c109440f85762604085c46907c2428423588ed083a20a444a88310f36209c3bd812308c606ec085815d09b9042e51383e1214206e43d3840f02162a0a207cb9d1726095c723427d83ee09f4718807f0d250cbe1eb8c00853b1d4c10cd207081e0eca10bc2190371084e0ee80bb0426085a119c4650465085e32981f7067e154411d8463065e111c0dc4213817607dc0ee801d00022eac817944b0d621acc10989ff0ca608ec14e80cf042e464c183423b8aa208ce0d789bd28a502ee0ee82332896194c05d423383ba2c5c32983d70465053611d806102990a4633b8290831307740c443b19bfe114c557418985b20624516845b003a04540cd82a1003a0dbc1b581270201062616c801d022a54bc1db836f06d6066c080c101143e062216cc42f07620804856873f02220b6422ac99709210b669a5816705b108e692887df24ee08e4833442f9656048a211c01d03350ec600e811507610e861d08a64876f02844c0433780060cda0e0ce3f09c23b1208bc99713a9041622e848a8203130c0dd40ff961254c45a78769161254fc22a8b4f0ed22c24a9f88210f5a1f0c0f889e9020203fc46581050846028c55491ff16f6110424b814516c61bfc2a8866d085e0b841db4101969e1da458489e901ae070406d8b6326222dec220814505c21bfc0808567085a253c0db8aa925be045a080c14501ae2d3c584953f10421eb48de8101231e2aa405185330b09115641087ad0f8601b4211c42326222dea211c441028a32bc55480a9171e49745ba8b630a8e1154336842289df000c92882a489d7118426e439387264af2272c11b0a22074c27244e19e9e27dc7a642598d022df212ac5bd1a01094e12c825504a6336a26dc55103990ca62e29122847f0ca411f44ada44221bc8db44358a8e567a149c4ff05250abe00082ae884f47fc5a443cd8f1e086c1fc43b383e2298200ac307002a18221d8c1dd0335040e5a78a6716f6040c5bf422f83ea070a015c02b045e239a185c30b05f10e960ee83d686ff0ecc1d88a8486bf164c27040538936014a152c0030bfd09f60a085ec84eb09d413e42418b3e0902020c6290a4d00ce020803280f3075c03c4027804e12b2114c36d0451089e14d8226837b06f421e40b3854a02ca163c3e9084d09f61b6835e849f0f3450e4247a9022dda120c58f1165030e00e837e80f3072c03c40b18186136c12a80b0842b373c10a8255049e369a10acdbf048e37120a3c14702ba048a0a3c50d074a051c10a801d004a304421a4147828e00140ae82410cda18043c7843484830014174824108c60004324815d0b9608545fd8653028e133c2848005004a10d40ee878f05e24b2c56282c68483133c120869f135109060028653028e085427f805f05b617c413e8773004a273210ac5cb00ba057481782150b360904270c5a10d6a2722236c00114b6112493e81830b1e1084236846f0caa108c3a391b50a524e6493a4423889240b4a9c81d70bad060e22481830fea19c438a8b9b08461c34236846f01a254ba26dc76d1d650ede0db92de85670edc05482b289a73f943768fe6838f35fc6c481c71af9106e2938024871f106c3eb431386320c4c6e84305817e0e3a0cdca5b037505b60b6819b060a3952265c07d0c4d130e60892550f1d12fe0ee883a829305245ea8cf9005e356223ec02d086d10be23e801b085d12e65bd8bdd169d107e367930d0be6107a259cb19287d07a659581e889631d8c9028958891b0c3466f43379bfe453a0d9c513142d05369289507092101ce0dd807300b60cdc34a95a70c2101ce0d98073029a12cc2468421008a1174233867105b6135c25c84b1182e2522246c14d091912ce03984b308ba122c28484be896701cc0a681b3008a119c22e82db09161cd426b84b3097f00b49a5414d80e601140d984cf0992173c22e8431005a4d2ca81874d036655f45d5814c894300741c644518b7a17f2039c07308b20cdc02b4073866e14942398dd109a2230c162849520461a5422880731625125602282db089e020a19bc337099e12360ae8b84890f116c150805a866f1194ad6846508d23dac0dd81b5066e3db42b38aa288632abc24686b30d6a0b2a1d2c1470c1d0c0e6e88df506320c0c72c431182ca06cc4c88043071d06ee0dd89ab1f460c441cec5cf08fd0c461ce8dd91c922a2c2758e491eee10c44d58fa30d6a121c012931d14560a6c81783a506222eac9fb448784be12d45f744319bb23ddc01f8d23073a3e7c87685b51c9230dc275883111ca4e541868a2b263a1e6c0c68ecf1e7e0a6c218833d07aa0e042ba44538bc60f92227c003054110fe2e3954c886b10fc4d58fa3099e0e7461b8434873b0e746ec44318862348a21fc15d09d510d67bb8e491bb228ac1868f3f0d6a40bc5d5931d0536) (ReplayFast.packedGroup 6 0x373c18f83091cad06fe00884cf060e479c16c805507ad06b65198a5714ce12b452f41a398221bec613418f8b8209520bfc4fd05820a145da4179884228a20b5c4cf0011009e28480268293004418d412f8022160a093d4cd0d09042e2878a7d0a7e14dc54041018532294a07acc4b09ea419c27b86e103aa09da05dc5c906a902b652a83d681331bfc14186712b8d02262548b788013004404c80090216026400483250012004418b400981ea1304093846508d200247578de51d46101c01b811b03a62b32004c08908b6051c08084c108ca02b46de8db71b7236fc288812f108a21044308835037e002405d8db308f62212097c4651b7a13046dc85111b6e116c221847b017636ca056c465002202b418e8e70815b00dc04484c108ca116c0088197063a39ac736840b09ca046c83281d310be1e7442180ad092e110a093c4690022049c6aa8d47063a3592093c4690022049c1d58d94824f0044192810b8756373a080c44f00b503d622d801101ea040419287ce82030eac7f640f59cd236d418e8e968177017c2ed850908f90266008813e80ff0044138407d84a62bba03bcee71731018e3b386f7223a15ca024c5e118ba313201cc3471b61006633087650d11004e01c87fc80230044093804900c601dc001895f0026042c05d8005000219b4080848b2b22033c0d68c17079e464c0b582f300fa00b40db4011824e02ec08581f7047602ec0fb801100ee001400080cf17da0064157404988c6042c22d807f00ee117c3248049101237a404c8148809301dc05d8463021601fc0028063025e117c001895f002205fc94a80f5029100ae5308a670a6a297a009c0770216192400880bb07e250e40a4401180ee018c008906d04be084a008c1d1025e01dc03180030cde4824324810b0176004c14b83cf00221a1a009c07703a2004c0d180630cde0014000828b005617440244013825e01dc08580bb000a0004009802102f232644e886870cce063a0e8c07700c602ec32786490346042c5e3846b019e240c4a8807c834711a403180bb021607dc1b782328217194c03b410180ee194c03fc0bb00fe4a5c17880f3034501fe03b812f021606a405d8a0300c601dc001866d2412257c002800103ee01fc0ae85d10d0e39748c983cf08be0bcc08041a98c4a38dca1c959080330064109412f8216006603b806300320014000801b0ba102ee05d807682531dc4232916c8217084c03bc12908b601dc0978063066e042c135412f803a01dc094806308b604bc0d384c9099e01142e5825f08ca11a409395a70a2a11fc3bb86cd05be23ec20c82b70fde01ca0d3c0450b96000416d802d0862310421b412f92ea01da094c61500ed042ead3801d0082066a03bc1bb02520074ad381270e5e0e3452d8063048a042c231845f00ee4ad471b88590fda286409782651472285c4a5935f2b7a17541928831105a162c6a88e2b21fe393c3d288770d920e2c043849b015904be031801d024e1cbc03b898104d501de085846302524284031824504be04bc4008ceb00ee0822097d5a7003a049c39786230c120f3c52d8381067a45bc103865682170074ad38a5b0c12049c397848f034e0104097858f021504bead3801d14b60004031810b076200b4135410b82520074ad381270e5e0e343048063048a0f94135815d11da285c0858a27025e24ea094d5a7003a296c30481270e5e000403185cd08b611940d481d103ae03b407883cf040a0ec4135802d0ba20574387812909ad08162478205155e17bc444870e840b3f1c47941d1ab4e007452d80010b9a049c397845b0fc619c434e86750c3e06a4232846908f20e343f681b9129629fc94283251c56392c727935d2086273a0d4c01d024e1cbcad38a5b08b6123c30481a78c4a50c40dc419d9ede347c7b082371ec5062e2cd82350481049e1b78063ab4e018a087cdab04ae3782081caf71612481c5804065952e2aa49038aa080c706ec031821302ba019422f845b0c9e51f2080c127036d03fe3c48b2c80cb018c0e8818b003a0d4c31995b702021e3c0128df300ca45343b992c70ea6084c0ae87eb02a21aa427d846f0a66040c3dd85510a8e07c407f81db240e3312081cf831f1e2f745d0406580c60774031818b00ca0674109406580ca0074080818b07f2040c23583d70545040e0e8801d02021e3c012818b07f2018c33e810f0d52084a032c101003a07443c7818b07f2018c08181a707fe069c012801d00ca11bc3f5821280cb06a4032410f804a37cc00e846f0fd609b45f2810f01f610a20d3c64907e205f41e7802505461aa43f289d68207062c00e83f900c61924235810307e2069c151410380c6040c0a4c3910425040e00e81cf291608ac109410183a2018c324818b0cda149cac886412412009407680f1156a04040e781d7003a0004503869f0425040600e83d705464af4109406383a2007452d8c11083600740c581d1041a163c0318a5b06d60402031c18b03a20074608845b00c60574081953313ad040e0c581d1003a304422d806302ba0814231826d08be309c52d838d041a172c31a958f10621e9422486fb031a2d1c0a484ff06a618cc1cd81031262206c3f9821b19e20ac404393e6843700740c5838d04363042106c6230cad07460c583b70c1d062e0c5801d145a194c22d8a5b1822149c148802480c7)) (q (ReplayFast.packedGroup 6 0xeec36484b081ef569c08180f70375040e00e8a6281ef03dc2a3846c81ff3b5c76c871d1da503f698e8e7281df394472a8e531c9a1bb412c409588e2134423940938126017412f84bd0c122cac63640939ede347c87688310fb6139c720408183e2049a004c01f001101fe0128ad8800300b42a88001003e001403f866d2a56010c022847680ff06ec002834905d2009c8e083f90f1e01fc37580710fd6133c05886c9258d01fe0fb801f01a644ec8fe847508ae168417d8bab02d9000600281f7000227fc0b1407b83e64984854402b803e14ba013c027139601f2013c29b01fa009c00180fe804f0a6c07e8043000a03bc9fa8103239a028c8e0801f00da009c03d82d5011e035c03f80d5052a0bf40d590b701024a2c3ad8b47134200aa03dc29b01fa010c0028001060a024c00f8106804f03bc08191cd01fa010c14d80050002007c3348027060a4af404983d3012a1c4a013c6690b4216442cc829b01fa010c00280ef27ea040c03d8001003e054c0ac82d5011e174406a807f055e112c986835b004e549a03fc29b003e01fc083894d04d1040e14d80fd01ff030c07740fd803e2032077c01f141102a62f98064813f007c34b409d813a0b2403e8565003a027a050d2b50335027e116819a813b2c541b18b2080ff000c93d913e80fb00b45e44065803e1a52016c113003f007c01695e708c6117c008807d014206ec016801f0cda1244aa984812bce194c21d9209000a18cc22486fb035a01946c3402d80fa4c4403e8011014206ec00280010c924b1c327863f08fe272403f8245000a06ec329807d01420044963863f0d86062404f87530dd61d7400f867d0c6603fc1ae83ed1036224439187290e061c142998cc50e72469422d8463005901fe0dd864f000a01f40508011258e18fc23f8649000205943c789c9004a2cac884407d8ca601f4235958b000a007c03e84632bce027422384ff00fe27340a38011087901fe04e81bb003e01f423195e709fe0014319807f011e4af48a892c70dd61d4c0e1822f076502768e680050376007c03e84632bce00442018447028e03ba03ec447025213fc04e814701fa040c0ee801f03b6562c03e847907ae067203ec1bb000a004412883f90dd61e3c3a992211042220c3528a61015201f2081c01f08be579c07e8011025202740a3826f088e193c002800112be040c0a4877106821514a0c8c45183208fc177814a829306ec002801101dd040e22381bb003e117caf3809d028e0014008857901dd03f600884ff01fa26d408140fd802202740a38320813b13fc07e809c820745440dd801f000a18cc299845f0a96579c66283f90dd61d4c04f821881fb00444da91510376007c00286330a3214cc22f854b04fa579c662839b07f20a74375402d9aee3d3401d802c813b111c3278005000203f43b88103241e072c04e90a31889027607e8103025211bc21d801f2042004420181db000a20240d6809d065d040e0dd801101fa100c0ed80050c6614cc2a2814900ca040a0a4ca3314ae299c4c48a5e8207100c0ed83d71af103f622381bb003e13fc002863301fa14cc22f95e704a20fe437583c3239a1d4c49189f3222a208440d8b5d14c21eb43f980db0152232c0e382b281fb473409481bb08de091422384ff000a18cc07e844904a21bac3a992c71246070a07ec01f0cfa1bec0a4406583b603f403280a9020505267bc8d871f6623fc7c241298376007c22d95e70292111c002801104e204a4077c43d0f1d027e0b386ea803f007c00180ee803f05ac229801f028e027c002801102ea55d467681290f1e1d220b5c09f003e00440b58147099e05d6aba826e82d707a4077c09f002255d4134409f803e03bc04f414980da05aa04fc09f003e051c001814881df142493b409f813e01fe001807e813f114c008809f24a209bc22d86cb2b21027e00f801104b603bc95a84f108561f7c1a691e7252e0bbc0db401f803e004404f8b850dfe40ba04fc011000a027c0b28997069231f4095937507b240b422f8bb882cf0d0c1fc409f813e49dc0ba409f8022027c5d680a10ca608b40d4801f000a00040c5906720de25f435f81670b5a188cac881d7244e0bea0b3c0110b962e1204fc01f0ca605d42f792772aea4d442ba80f30c4a564494b809f014256dc4af90e5000a0004008864f036e4a1425d83950ba2059a0a4c01104d1007e05091e7029200440b280a1000a56dc0dd931103ba060c012903303460ba405c8ab5158a570c00f41a3800a4ad43c741838bde24920a4c0a102ea49dc0a495b721c905d600880a104d1052627980a1002217bcaba866d02ea052421c83d68293004432881490c9607fa0a4c01104d20adc2ba402d9e9e3d6c46f8f4c8013569c0e795a70c9a296c22d80010022052403681a705b600b40bc89490012265a0a4c5cd08ca06fc52d8001030600440a481e70345073e0e7838c837f119400085cd03fa296c22d846903aa19c40df86b503a507f60089535099e048a0eac1df0fc5074e008812283a30a8452d41cf8b9a116c14d952f28aa004452d95390fc6073c0f141bf803a00440e8830302da133c0e981bf08ca116c196818909aa07542bf81fd03960f44871902e83ab133c0088a5b034e05920e9c01102da25d40dfc011037e07a40b641bf802205b423484d1002206fc0b641d185fe) (q (ReplayFast.packedGroup 6 0x6243bb8069020a4b640768747289a05ca076c01f03121ddc044806900221152034c64d2aea49dc03485ef02a603b4146811e81db19e4a414089803e004409a84230c9a19540998131028e058ca628275186a04bc0d082ef01da18fc0c181a30111058e00f8655002219340a38133084604d40b1847f0c7e10f456d416380221954326823925b22af422a4135803e0f94114860e820b007c21140d581aa378206fc2f505ee006c92040719ff6373c1928e7280b7011403885eb04c6172402d8003256a0d1415d8dff2946121c08281bf089a27b406f8135022e13040b1860b094206ea0dfc49500b506de1ef80d90a5506b61b285f9090a1cdc36840d5967606ea01cc1f101a900ce1188033007100766f083151bb9001600e800482f30a1c0bc41ab803a0942097c287025d06a600e81d0834f007437540a1803a02820d1c01d0741045e143811683430a1c1af419d803a0f320cdc01d0725062e00e92c6830f00741cc4185850e22da0c1c2870a0905de1438bf281bf0a1c06f4175803a1d4a0b5c01d271d059e00e87ba82c70a1c1654161850e0f8a0acc287182d054e1438c24829700745234149803a29020a3c28717f504f600e878e827300749cc4135850e2752099c287139104c614386e282530a1c7404127803a248a08fc2871925047600e8cc482270074526410b803a4af2083c01d25c1040e14389d081f3007452b40f7803a299a07ac01d14bd03c600e8a4481ab007451b40c782162b8429f8ade80ef405c03b403f807e04c4831882d26be433c7dc408f803a023c06a40ab805a0032004c01d001102a62b787a7064a42f2053c01f2a4102660f48064800b0014533408d803e4172002c1f107d200b45e483f31042220c0468b8103e202640638b6d0376007c0028b7b0dd6157489b84490a6603c41bd95e725161a4204cc1bb000a031c375913703ae151c198408d83e200b41f48bc907e6208440b8b810cfa26fc0028b7523822dec04684b911aa13fc22086eb028a10b40538aa9015619b425b801f23920264ac88421015102ae00f800512f61a7c23880a98876145c25190e509b21b0c20f40a7814e32ba046d1c10df6023419f80a7805a007c00281bb25be0bb4375408da3822dec0168b8115ba2db422086d3015202aa024c737009101fe35a801d06d652bc1a48bd2801b023455280a700fe03dc081808d205200347b6407f81ee2dc40468aa502e2040c5bb81ef00fe0e6c00e8a630402041c0c383c502262dfc59e80f907b604749798813039204cc07a411d80fe0074531808d020e061c1e28b3d05c60b942ac8b2e820f03dc0468103205200340838b05023a361a083cb7f01ee2dc40468aa50736040c5bb8aab0f86233c8148106823b03dc5b8808d154a0e6c0818b7701462aac3de880b003a298c814807f001a0f145bf8b3d1c9e1d840f5830f2131044e0468aa500fe040c5bb83c516fe1efc59e408d96fe040c5bb89bf003a298c0f9808d160a01fc0fd800d13fe073459e83ad01eb040c5bb80f716e214d4381807f01ea058c27f940d254503d61b58962811b01fc0fd800d02062ddc07b8b71079643e459e8b7f0a6a0ea47b6407f81ee02340c280a300fd02365a58b7f011a0074531810316ee0e6c07a8b0501ee2dc429a876f2a7e206c44881078e060efc5be40f582062ddc07b8b710a6a0e6c0fa92070c6600341e480d3167a104c239408d96960ed40818b7701ee2dc429a808d169607d400684b1222a01cc36184ff09b902360818b771696003407b8b7116fe14d4046807f076a445427f8966811b040c5bb80f716e22dfc29a8b4b137e028c0c280d3160a0ee4149911480ff040c5bb80f716e22dfc29a8b4b03ea00345528c1f095a481c21d94c2801b00740818b7714c607cc5bf87610a6603dc5b88551154a05c40068b4b030a307c4a784ad014a481c258918f0c3216e424b907b108e1112006c0f716e21544552817102062ddc53181f316fe1d8429989db13be06ec52d800d160a061c1e1955d1006129c46087bd0f8618f431b84ff10da46dca63843b09461a8c2478b1f0a8204cc08e84e3020e12ac5b4886510c2565427c813d0b1a10945be86cf044a199437685dc801b040c5bf8a630aa22a940dd8a5b01ee2dc40b88b7703e61d84299829b00fe2c7c00683df01b202348db94c701ea129c08f88c119e616e4351811d09c641ec43184aa81eb2a94053c3c116fd02360f988730f8a0f040d0407fa432123c8b78b3d087609cc1d78176801b2dfc5318551154a06ec07c80a7014a0a6c0818b77092e03dc5b8817103e62c7c1ef800d0d4a13fc046852b10e6531c25182470402051403f408d82062ddc2a88aa516fe298c0f981bb092e0a6c05280a701f22c7c00686a5048e08040818b770aa22a945bf8a6303e606ec24b829b014a029c07c8b1f001a1a9427f81070266276c4ef84df011a2cbc09a8779104e21a448f8503022601fe07a820102c2078c35693f300fd044e27f808d0402131c262816103c61ab499493f315b208846024107826e0234597400d87be03dc5b88551154a05c40818b7716fe1d8429989db13be21ec43e90bf10da14ec44891b7298e0474251800d027204dc5b48b2f100e142487295db21350036204800d2bd2212446284450cc60b32081cb7f25062d2c8ff8aa503da2df407b8b710a72) (ReplayFast.packedGroup 6 0xa6c7ae8f71175605740a886ad06da306ca0e8226801f0c947de40059ca6378c18c815d1eb9000e02789f10b2a3df2000c003000201940f4802d0a2619ca001c06b00c900060328005000200b41378003069e19ac2e481270f3e0b22001c26f049a10540228003005a15c40578d76800300148e0802d096a003c0159485000200540678ad3281e0be40b64001800200b40ee84b5000a000c00f8026805700b40ee8005006a00ac5624035801e01b4000829b000a000c00f867d008a105407e931d0129009e56281432066447c407873d0415005602d802d068a120c0028003003e3d5c284959b119a11e40e0400f805a00140078025290a033c4b2400f83ba2e22000c005002a4704001802d003e19f4007803500da120c0008027006e00e412786590e0e503c1ab8045007602249b4861307ae0f543b992f51f9e115a01cc02d156900de0168015000a003c01a802700022a140368ab50006007c33e83a3049e085401b81970b4a1334058816d063a0c94022808917b2497c7174035800a09bc0b284cf000a048a007c02d000a52148e0914f001e1b2c137834f057619ac24881bb027a041403b813e801f005400083a4800b0014032801503ba02041eb400583ba019401683450006007c00292b5001e11c4226811f0c16303a007c02d0ce600540a180650102000c00f834f00624bea002c1bb005a00548e08065010200e42f983530736000c00f8175031604143b483ef103a22ec37b86cf0062303a001d1c10132001401a800303ba057400781bb034e028c032805b017900d600781bb0316069c01681dd006a02643648f5e801f001401680430106016405c4005802a00b4032800f000a521427f81bb0be60d4c05381dd0102056cad3803900960f5c15a80d107a223444d8806102ea069c0c586c9297d0186046815909de0c2c265404b805a19cc007400580c219bc03e8065009607a401680051be61174275400580c2045c032804b03760a94032800f000a07a405180bb010202f2030d31103ba0054025802d00ca46fc007864300c20c9c09c82b520a20cf427781bb0146069c0ba81ab122a215c08e407d8ee2027a025c1dd262206ec03280a3005a007c002804b027a2b2c15c807d086a29e448a8ad48097001400a806503d2007c2b7808b08ce0de407f871d0095022e03281e90ade007c33e808b02d208c420e883110561e6c838807d07ae0a6c15a80bf0e3a4dc45f4837908c23c3a05ec17509ba151c05e81aa800b2d3c5bd876f000902f648a811c80fb000c0074035831604ac09e400f80fa043400780c10069003e03e810d017a00b408481dd001e011c1378165137646fc284843d125d00d603e810d017a007c7ae8d1d0cfa040c8e080351e9a119c22e815f1eb2072c053899e806b0a6c2dd803526e210745ec8f5110563c1c2309071056a3d643ba8f4a817b441405e80cd0205042603e810d0cde333c084807d0cde04340ee86cb23aa411415a8386821b0774086838480fb077403e412b86ce05d2086c3232209042606681768003000c00040af81f606ea04ace750076223c2c49368807700ec4754089803e19f40448e7526e239a2044c01f0cfa4c741279371026501160228f4c80e32c1457e84990479011668e813100e206ec0a6804500b6031c59480aa808b022423381352aee1174022808305b61842044c135011202bc095805b0c22265c96c8491157a1164224805500ce1bec2d2408982560224063809481133d5c02d810909a6165c044899508f60ab45ed810c829b3474098814d02a7091402d8288829b054c0a68ada82a7016c7ad40138b7a004a0a6c6810155043630c805b1ff61a041568581021a09140958fe680e306ec09a84cf00b601c40a3c681001904d602d806482673b84734824b1fd504c60638f5c825f16c41c7821c817f34ac72982c31dad02ce05f8966810f013c03ac61b010e00bc03a856b0f221e5482787d101660bac13f40cb916a4fac39b80ca811f010c0474127803e22b208fc01f0f2d045e00f88bc81e300dc14740e384920e7a067d14f00c902060f480cf06da15440408432819f000c30740418c220104012826b00cd02de44f8f1a8103172400191ff010211740d481ba81030d148ff806903ee06bc0ef91fd08e6561c6f4404980060d4c8ff80b700ce2b6402490af01022b74299853501a60662024cadb23fe109c13c80f11cde07c40244081801a038c5658571016e23d404040038aa2000c00ac01500c902e605c90ca8007000c8ff80690d2902fe1918cae8007000c05f81dd079e034c33981f7190e000c8ff8069290a174c35385c908ed02fe0ee91ff00d207dc0be81b1035e0f2405f80cf00ca061400181e9068a0dc40dd9521022e03cc0ac93d711a1045e0ce818b034e1b2472a410583161b240d34039824e122401c818681fb03f47f140eda50601a2063d5a700d102264888bbd0ddd01a603481d3003e25d2034c06903a6172c00880891756512c099801f16561b3426684cf03d2572414d84230fea031c07692d9185a09143ef40c7804a09a40638c2881db00445ff814c81130044326865501120b24099847f0245022600881d328962b1a034c089003e01a4307801f01da009403381ba81db007c3ef842325b20532034c655002201a41348453003e37fc2118011022d01a6044801f0022)))) (q (q (ReplayFast.packedGroup 6 0xd4c07a823d07e6208400c888325f2010c069855108ee11cc170844b02f1012602f876f0936012402a83531022235441088190a661eb440581f709660cfc03685e7067201ec43880a3036a07841cd80190a6a2c6c59c8b5b0e0a1a2a02ac4ff00aa017a024c4ff0936017c02a835311aa14cc059804906a6017c03684b50bce028c2a48153177101560b28055090614cc188839b23c101560b287b500aa050434f405fab4e2d2407c805f093601f202fcb4d01f207cc565836500ca02d400a805f001a2d140658fef09fe0dc493c95a7168d017e0f98acb06ca569c5ab804b0ae621fc44088bb1126017c00689b3136e4e4c0d687370cb6197428e806280bf569c02f4077861a34c2020c0770082012c55a404180820f1c047808703d2020c21e40878246020e1e3813902960104017807706e600440cd80330096000c04190a103721e9c00388ed070224b420e85df080a209c418882f041e413c3ed80911b5638ac30d809b261209ec36382230f99020e03b804b078e052c0f4806106d652bc4c5404180ee010402881648083136c020819b23910106076836b0106182400181b90702424c02084d6810701dc1b5820103d207e40258061131501de1b7812300ee0f1c1b78083029652bc10083eb011e283a041c07716560dbc1e381390296080494181e303d2032426a804302c24b640734041800e012c23084670a9a06ec07483e111da0104364904080ef136c1b78b8506de0ff439d836f00ee03ac085808904e101de1fd81cb072e2eac9eb407585020afa02fc0690005014e0258a8500c22be2026c1bb0096013403f4039809600e403f404d80723dea017c4cf0a1a00ba01ac0c70069011e023816b03ee04a2025c0c70006008c31d800c805f117400e8077000900a608082c080470064ad38b7a803315940348b810052006427f8441029e419c7ec84af16ea008c5548caf0f6a017c1b681d90d3e50d2014cb8116660d645998b8101ee003424d81f3005209142fc90a501962c8c27f8441028a00bc03688d903ca4ad45b1402f828a03dc0068caf1552008c5ba92bb025a1d3421287df2536234c5b1402997022b740148b23005e2d3c100836f009601347ab813b0a122db2025c4ff02221102017c02916462e0436a800d01ee126c0f985650096104440e8819088220140a2802f038a036c19d852116c500be07b800d0936104427f88d507ba1dac0f989eb13ce0ce4249806d005e32bc55480a503220b9c29d81370ad500a656e8b81001a1dac07b849b03e615944f589e70cc203640148b4f00960ce445c84931162491c40c85f50bee0a9c85f880b010e0b3a014cb81005213fc22081450d5900a600686610daa0f743b580f7093607cc4f589e7285e032c0148b9510fe21ec2fa85f71176148c37c86170d4241fa00cc0f7001a126c5c0942f110e208c43d90bf03e6006484e80cb169e17cc2fc8add06d2229459180d9011a0b3a00ccb8106ca0d4c07b800d09362e04a178881112621ec85f8add00a6036416780950031014e59188a50139013636a80f7001a126ca17887f100a159419d821f0105008e00680f70a6e008c1de80c4804703dc006849b0ed656c443d880b031a15944f589e71612008c59180050cf203cc8b791d504e62d041d38f328047126c3b595b11102224c81c887b101642fc44381710a6e07cc33080d9036e0b3c86d80530046485c9939393009a17542d88074812b17cc046c21f04d1022e0f4812280e301ac0dd4001800201c2044c001087d0036000800c81070004050408180022b6203fc001160901f60008b4a80ef0004150406f80025532035c0010941019e0008dfe80cb00040c0406180022c3202cc0010d05013e000806680970004163404380021842020c001022500fe0088e85004a4c7469085d91d9100760008123003a06ec22e815d2b4e010200ec421008e117423384d7042e000409181bb0022041c00e80ef00770c940034009801200e63408002803f00049f98122800f001c01c400f8d0206ea003c0071efe06e430481231caa0054122801100060ccc6c6801f2639001e01c805b1a5a06e430481231caa0044471800f0376001c6c6845d1f2e186401d803f1db2005400f890f01c60aec541401f80220a6c15589790702007a01fc0dd024500ee000805b0b92091488d80a8800f395430481b91a5a03ec00382450152144c06f8373070202da003cbaf01c21f64003879900dd00d601a8002806f06ec0088036807306ec00081230022000c0a38fba806f0004340819f160a0914012802b8a6200aa01ac001028e06ea016c513037218241b883f7032500ae19e80de802b000430740058002108a001cde300063ee40f484a48007378c25280050be6351472980271efa378c2f98015263a0a6c4e186b5000600b419e8b910056052c0c6803e805b378c002802713e23df48a388310f3602fa001c027002a00146958ae900064f3c76b402b82360464015400f801e378a015cf4721263ea200acde31eba0c6472940058002001412280150c1e0e0a00ac001000a378c9f98245096a394c012805d061a24b47a340059ca6009c7be8de3000a0c647ae8157063e270c2ab931d1ee2005414d80c300fe2ba41e7400f83d2003a013cde31ca6003c729830d073a3d1a00fc369079d00567298de31efa4c7418c831f1386) (ReplayFast.packedGroup 5 0x11fc103916f16c20012004c0090016004c2668017014656b400c801f06d64cf200fc3c50081006602c8b2b08fe0d4c0f484ff0d6a4ffc1cd815b02aa0aa428480d70032157c02f80250102013c8ec814880334ffc003826b141e100416b8374802f002c0098017099a07a400c86b527fe0fd40d7944b06d62bfc02940198d6a012c0f4944b000e091413593cf0a624c740264017899a1ad49ff944b12d600c2009c00b03d213fc35a839b000e09c421e850d082e013c0af82011419002e091804b000e23b43d3803b263a043c122800700761e9c85e855f2abd00260b28007800e0024039831f018e000400580d5002d0026025800b263a001c6e9831f1ec1001e0098007073a002c000898b0376002400bc0ab0101001e0098001003a004c00b80c70002002c0018007144e00ec39086ed1a920354228401782ba005c009806d082a01141ce83aa8027004c00c88f88027004c0ab815d018e012c005800307c216f410e87d30fb2413c417801f0d6a07a49ff81a500461a7c1b6931d267a306c4bc837308c23c2c86f8f748047031c001804b00164c746bd80371ef5007e1f0841d11d90066025800b2639004e025800b263a004a00bcac706020c646e6401380da147c022400b848a004c00c800b00be12d41b08dcf063e3d2c0918cbf158d004e0638019048a002c02f804b002e0b04009802906c23d6a00cc01f002e004401180270016054c00185bd02ae054412289c502ba00ac0dc88f906ee00b40f4898b083a20b4435800d003224a2015c011005500b600882c503720f44206838916560212011c05d048a009c04b800b23ee008c168839111ee01e4183402786a60914005805f0096054c00b806d0bd201fc021837f270620743f3801f043e09742f983d70022000c7b080931af1007e01281e9003d002e122802d0016009c028402d848a12d400a802500ba0144496898a80530914030402382ae008c021402782ae008e1b593db165600b200bc24509d2004e122801480030054122806300520154025801100ca016c01381150376000411e802315ee54d46068a851602005c25680fb002633c2031c063005307a42e4805b00de0d14033806900ca004403581b905ee416c26b84670aa20b14056802880d7004415d81b900ca05bc298846708ba255a034c4bf00a901960458065005e07a42e48011002a0b04162806700d208441c4817b037101a61fb801100b215dc2bd81b90ba600c2032c1e9009655cc0034063809601c202ac5c900b601ba024c18f0439010e02591ff179201ac28d8b03003300342b2804902ce012427f856500d2017c3b781f5009607dc259814503c6)) (q (ReplayFast.packedGroup 4 0x20bc00288f921da263200cc4cf002f00140dc400b800a001c6744009800a001c03b8ce6800b0014004839d02450026002839d0012002c30483f507ee012c0028001000e1e9c51390830fb20dac3cc81930586285a005c009000a00040038904801300241ce80048013001400c8005001218240638016801300140038009099e512c26889670061002609180110012012c0028001000e0dc466881bd00921f4c3ee832b000a000400387a7144e30c40d9400980120014000800704e209ac005802f003a2e4401080471722006c19e933d002201d45958242803b001400cc0010039002e00480050002001c13880110016005e268805680171824004c00500020e7400e80050002001c138826b067a0044122804b19a201243e9904f00120014000800704e209ac19e80110a6210040bf82c105a60d4416880e504060162004c3cf00120dcc001803b1b8e31bc6a44009870213b2002c007000a012c0048011001607a400b8245004a275c861831f0329005e00280090022002c0f48e85000e00cc025821d0fb220bc00b831f1bc2337c8768dd2802f012c5674013800e0df41334009800a012c00481e91709002600383131b9e0c7c3a74005800e002c00481e90096001423f855f007d0016005800903d21ad4003826b17220cf49e781210702) (q (ReplayFast.packedGroup 3 0xd40018e50800b390c001c0c70006005c0f48005000e002c16e82570919000e00480810006003c0054009800e0024009827080130024005c005037207a44c5400986de00240028306801300240258245003500260048011007206ea004c01908ba0ad42f9801100120c3406a800c8013012c1228005000e00740058ce11a5e002401e812e803b00140018f051e7a04940dd40198032005c00380110582007414084d112ce0f4200ec017003a0c340038019002e13242f9826b0be6004402580071896065200ec4d1009609140038cd1277a1f64002804b1aea37340788f428033091400c804b0037001c01993bd0fb2) (ReplayFast.packedGroup 1 0x200540014001800607a40018245024609941308001000a285c98487a68007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32388 : (runProg 6 (evenMask 217) (s32388,get4 s32388 0) p32388).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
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
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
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
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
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
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h74 h76 h82 h88 h90 h100 h102 h104 h106 h124 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32388 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,Z7693,(R u1 Z3 1)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4680,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R Z1656 u88 88),(R Z6196 u82 82),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2671 u36 36),(R Z7136 u74 74),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u76 Z184 76),Z3761,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1051,(R Z5072 u126 126),Z1051,Z1051⟩,⟨Z1990,Z6442,Z1990,Z1990⟩,⟨Z2871,(R Z7247 u82 82),Z2871,Z2871⟩⟩,⟨⟨(R Z376 u24 24),Z4026,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u26 Z1290 26),(R (R Z5377 u36 36) u100 100),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2248,(R Z6761 u82 82),Z2248,Z2248⟩,⟨Z3124,Z7395,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z656 79),Z4446,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1478,(R (R (R (R Z5788 u36 36) u100 100) u124 124) u126 126),Z1478,Z1478⟩,⟨Z2503,(R (R (R Z6952 u24 24) u88 88) u104 104),Z2503,Z2503⟩,⟨Z3321,(R (R (R Z7532 u24 24) u88 88) u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3618,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z922,(R Z4726 u126 126),Z922,Z922⟩,⟨(R u106 (R u102 Z1755 102) 106),Z6264,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2731 113),(R Z7183 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z244,Z3816,Z244,Z244⟩,⟨Z1083,(R (R Z5152 u36 36) u100 100),Z1083,Z1083⟩,⟨(R (R Z2056 u36 36) u38 38),Z6584,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u49 Z2917 49),(R Z7281 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4158,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1306 26),(R (R (R Z5471 u36 36) u100 100) u124 124),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2329,(R (R Z6796 u24 24) u88 88),Z2329,Z2329⟩,⟨Z3198,Z7423,Z3198,Z3198⟩⟩,⟨⟨Z695,Z4492,Z695,Z695⟩,⟨Z1503,(R (R Z5976 u24 24) u88 88),Z1503,Z1503⟩,⟨(R u113 Z2534 113),Z7028,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3375,(R (R (R Z7550 u24 24) u88 88) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3663,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z967,Z4773,Z967,Z967⟩,⟨(R Z1892 u38 38),(R (R Z6356 u24 24) u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2776 u38 38),(R (R (R Z7204 u24 24) u82 82) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u102 Z283 102),Z3864,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5207 u126 126),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u106 Z2164 106),(R Z6652 u104 104),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z2961,Z7305,Z2961,Z2961⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4210,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1371,(R (R (R Z5671 u36 36) u100 100) u126 126),Z1371,Z1371⟩,⟨(R (R Z2374 u38 38) u42 42),Z6854,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R u127 Z3251 127),(R (R Z7496 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4538,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u26 Z1519 26),Z6052,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2550 49),(R (R Z7052 u74 74) u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3455,(R Z7571 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3703,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1005,(R (R Z4864 u36 36) u100 100),Z1005,Z1005⟩,⟨(R u102 Z1959 102),(R (R Z6390 u24 24) u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2815 63),(R Z7222 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3911,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1181,(R Z5306 u126 126),Z1181,Z1181⟩,⟨Z2191,(R Z6735 u74 74),Z2191,Z2191⟩,⟨(R u127 Z3061 127),Z7335,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),Z4282,(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨(R u26 Z1405 26),(R (R (R Z5766 u36 36) u100 100) u124 124),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6912 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3267 63),(R (R Z7512 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4580 u36 36) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6126 u74 74),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2622 113),(R (R (R Z7092 u24 24) u74 74) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3505,Z7642,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3579,Z7729,(R u1 Z9 1)⟩,⟨(R u79 Z794 79),Z4694,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6212 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2695 u124 124),(R Z7163 u74 74),(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨(R u1 Z201 1),Z3765,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1059,Z5084,Z1059,Z1059⟩,⟨Z2016,Z6476,Z2016,Z2016⟩,⟨(R Z2884 u24 24),(R Z7257 u82 82),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z380,(R Z4042 u124 124),Z380,Z380⟩,⟨(R u26 Z1294 26),(R (R (R Z5381 u36 36) u100 100) u126 126),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u106 (R u76 Z2272 76) 106),Z6776,(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨(R u63 Z3137 63),(R (R Z7400 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4456,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1482,(R Z5869 u124 124),Z1482,Z1482⟩,⟨(R u49 Z2514 49),(R (R Z6956 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3325,(R (R Z7537 u24 24) u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z941,Z4751,Z941,Z941⟩,⟨(R Z1789 u36 36),Z6280,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2739 113),(R Z7187 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z261,Z3827,Z261,Z261⟩,⟨Z1093,(R (R (R Z5156 u36 36) u100 100) u126 126),Z1093,Z1093⟩,⟨(R Z2105 u42 42),(R Z6604 u104 104),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u49 Z2930 49),(R Z7285 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z452 65),Z4174,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1311 26),(R (R Z5609 u36 36) u100 100),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2342,(R (R Z6803 u24 24) u88 88),Z2342,Z2342⟩,⟨Z3202,Z7443,Z3202,Z3202⟩⟩,⟨⟨Z711,Z4502,Z711,Z711⟩,⟨(R u26 Z1507 26),Z5992,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2538 113),(R (R Z7038 u74 74) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3393,(R (R Z7555 u24 24) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3670,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨Z973,(R Z4783 u126 126),Z973,Z973⟩,⟨(R u102 Z1899 102),(R (R Z6362 u24 24) u88 88),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2782 102),(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u102 Z288 102),Z3874,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1141,(R (R Z5248 u36 36) u100 100),Z1141,Z1141⟩,⟨(R u106 Z2170 106),Z6672,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u26 Z2978 26),(R (R Z7310 u24 24) u88 88),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4216 u36 36) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1388,(R (R Z5713 u36 36) u100 100),Z1388,Z1388⟩,⟨(R u106 Z2381 106),(R (R (R Z6887 u24 24) u74 74) u88 88),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3255 127),(R (R Z7500 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4550 u126 126),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1534,(R Z6074 u104 104),Z1534,Z1534⟩,⟨(R u113 Z2570 113),(R Z7069 u74 74),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3462,(R Z7581 u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3725,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4894,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u102 Z1969 102),(R (R Z6398 u24 24) u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2834 127),(R Z7230 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3959,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1241 26),(R (R Z5317 u36 36) u100 100),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2204,(R Z6746 u74 74),Z2204,Z2204⟩,⟨Z3073,Z7341,Z3073,Z3073⟩⟩,⟨⟨(R u76 (R Z617 u74 74) 76),Z4302,(R u76 (R Z617 u74 74) 76),(R u76 (R Z617 u74 74) 76)⟩,⟨Z1425,(R (R Z5776 u36 36) u100 100),Z1425,Z1425⟩,⟨Z2466,Z6920,Z2466,Z2466⟩,⟨(R u63 Z3271 63),(R (R Z7516 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z758,(R (R (R Z4586 u36 36) u100 100) u126 126),Z758,Z758⟩,⟨Z1606,(R (R Z6142 u74 74) u104 104),Z1606,Z1606⟩,⟨(R u113 Z2633 113),(R Z7097 u74 74),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3512,Z7662,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3594,(R Z7824 u104 104),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4706 u126 126),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6232 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R (R Z7174 u24 24) u82 82) u88 88),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z225 65),Z3774,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1070,Z5127,Z1070,Z1070⟩,⟨(R Z2028 u104 104),Z6532,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2906 u104 104),(R Z7266 u82 82),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4126,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u26 Z1298 26),(R Z5414 u126 126),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2300,Z6783,Z2300,Z2300⟩,⟨(R u127 Z3164 127),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z680,(R Z4464 u124 124),Z680,Z680⟩,⟨Z1494,Z5890,Z1494,Z1494⟩,⟨(R u113 Z2526 113),Z6977,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3351,(R (R Z7542 u24 24) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z950,Z4757,Z950,Z950⟩,⟨(R Z1812 u100 100),Z6298,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2750,(R Z7191 u82 82),Z2750,Z2750⟩⟩,⟨⟨(R Z271 u38 38),Z3832,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1098 u24 24),Z5195,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u106 Z2112 106),Z6624,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2943 113),(R Z7290 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z4182 u124 124),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1356,(R (R (R Z5615 u36 36) u100 100) u124 124),Z1356,Z1356⟩,⟨Z2347,(R Z6811 u104 104),Z2347,Z2347⟩,⟨(R u63 Z3234 63),(R Z7472 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z720 u74 74),(R Z4512 u126 126),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u26 Z1511 26),(R Z6002 u104 104),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u49 Z2542 49),(R (R Z7043 u74 74) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3412,(R (R Z7560 u24 24) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3686,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z980,(R (R Z4803 u36 36) u100 100),Z980,Z980⟩,⟨(R u102 Z1906 102),(R (R Z6370 u24 24) u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2792,(R (R (R Z7212 u24 24) u82 82) u88 88),Z2792,Z2792⟩⟩,⟨⟨(R u102 Z292 102),Z3879,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1167,(R (R Z5269 u36 36) u100 100),Z1167,Z1167⟩,⟨(R u106 Z2179 106),(R Z6713 u74 74),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3019 63),(R (R Z7315 u24 24) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u76 Z599 76),Z4244,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1393,Z5739,Z1393,Z1393⟩,⟨(R u106 (R u102 Z2392 102) 106),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨(R u127 Z3259 127),(R (R Z7504 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4566 u36 36) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1549 u90 90) u126 126),(R (R Z6102 u74 74) u82 82),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨Z2594,(R (R (R Z7084 u24 24) u74 74) u88 88),Z2594,Z2594⟩,⟨Z3467,Z7604,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3739,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4902 u126 126),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6410,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z2846 127),(R Z7234 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3982,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1277,Z5352,Z1277,Z1277⟩,⟨Z2224,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2224,Z2224⟩,⟨Z3087,Z7352,Z3087,Z3087⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4330 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1442 u90 90) u124 124),(R (R Z5780 u36 36) u100 100),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨Z2477,(R Z6939 u104 104),Z2477,Z2477⟩,⟨(R u127 Z3298 127),(R (R Z7520 u24 24) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4630,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1630 u24 24),(R Z6168 u74 74),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2645,(R Z7104 u74 74),Z2645,Z2645⟩,⟨Z3525,(R Z7672 u104 104),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4716 u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6244,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2706 49),(R Z7179 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3800,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1075,Z5144,Z1075,Z1075⟩,⟨Z2040,Z6570,Z2040,Z2040⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z7272 u82 82) u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z414 1),Z4142,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1302 26),(R (R Z5467 u36 36) u100 100),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2318,Z6789,Z2318,Z2318⟩,⟨Z3182,(R (R Z7409 u24 24) u88 88),Z3182,Z3182⟩⟩,⟨⟨Z690,(R (R Z4474 u36 36) u100 100),Z690,Z690⟩,⟨Z1499,(R Z5964 u82 82),Z1499,Z1499⟩,⟨(R u113 Z2530 113),(R Z7017 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3357,(R (R (R Z7546 u24 24) u88 88) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3647,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z961,Z4765,Z961,Z961⟩,⟨Z1817,(R Z6324 u104 104),Z1817,Z1817⟩,⟨Z2764,(R Z7200 u82 82),Z2764,Z2764⟩⟩,⟨⟨Z276,Z3859,Z276,Z276⟩,⟨Z1112,Z5203,Z1112,Z1112⟩,⟨(R u106 Z2119 106),(R Z6638 u104 104),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u113 Z2953 113),Z7296,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z530 15),Z4190,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1364,(R (R Z5667 u36 36) u100 100),Z1364,Z1364⟩,⟨Z2358,Z6826,Z2358,Z2358⟩,⟨(R u63 Z3247 63),(R (R Z7491 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4516 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1515,Z6040,Z1515,Z1515⟩,⟨(R u49 Z2546 49),(R (R Z7047 u74 74) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3420,(R (R Z7564 u24 24) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3691,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z990,Z4855,Z990,Z990⟩,⟨(R u102 Z1955 102),(R (R Z6382 u24 24) u88 88),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2806,(R Z7216 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z308 15),Z3885,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1176 u88 88),(R (R Z5274 u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u106 (R Z2186 u74 74) 106),Z6721,(R u106 (R Z2186 u74 74) 106),(R u106 (R Z2186 u74 74) 106)⟩,⟨(R u63 Z3031 63),(R (R Z7319 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u76 Z609 76),Z4264,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u26 Z1398 26),(R (R Z5762 u36 36) u100 100),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6907 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3263 127),(R (R Z7508 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4576 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z6116 u24 24) u74 74) u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2609 49),(R (R (R (R Z7088 u24 24) u74 74) u88 88) u104 104),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3495,Z7631,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3756,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1038,(R (R Z5063 u36 36) u100 100),Z1038,Z1038⟩,⟨Z1977,Z6428,Z1977,Z1977⟩,⟨(R u127 Z2852 127),(R Z7239 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z357,Z4006,Z357,Z357⟩,⟨(R Z1285 u90 90),(R Z5371 u124 124),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2238,(R Z6754 u82 82),Z2238,Z2238⟩,⟨Z3094,(R Z7378 u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4430 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1465,(R (R (R Z5784 u36 36) u100 100) u124 124),Z1465,Z1465⟩,⟨Z2493,(R (R Z6948 u24 24) u88 88),Z2493,Z2493⟩,⟨Z3317,(R (R Z7527 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z786 79),Z4640,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1648,(R (R (R Z6180 u24 24) u82 82) u88 88),Z1648,Z1648⟩,⟨Z2665,(R Z7114 u74 74),Z2665,Z2665⟩,⟨Z3540,Z7685,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3574,(R Z7714 u104 104),(R u1 Z4 1)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4682,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1657 u88 88),(R Z6200 u82 82),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2680,(R Z7144 u74 74),Z2680,Z2680⟩⟩,⟨⟨(R Z190 u100 100),Z3762,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1052,Z5077,Z1052,Z1052⟩,⟨Z2001,Z6444,Z2001,Z2001⟩,⟨Z2880,(R Z7254 u82 82),Z2880,Z2880⟩⟩,⟨⟨(R Z377 u24 24),Z4030,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u26 Z1291 26),(R (R Z5378 u36 36) u100 100),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R (R (R Z2266 u12 12) u36 36) u42 42),(R Z6763 u82 82),(R (R (R Z2266 u12 12) u36 36) u42 42),(R (R (R Z2266 u12 12) u36 36) u42 42)⟩,⟨(R u63 Z3127 63),Z7396,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4450,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1479,Z5825,Z1479,Z1479⟩,⟨(R Z2504 u104 104),(R (R Z6953 u24 24) u88 88),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3322,(R (R Z7534 u24 24) u88 88),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3619,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z924,(R Z4728 u126 126),Z924,Z924⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z6268 u104 104),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2732 113),(R Z7184 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z247,Z3817,Z247,Z247⟩,⟨Z1084,(R (R Z5153 u36 36) u100 100),Z1084,Z1084⟩,⟨Z2083,Z6594,Z2083,Z2083⟩,⟨(R u49 Z2920 49),(R Z7282 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4160,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u26 Z1307 26),(R (R (R Z5472 u36 36) u100 100) u126 126),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2338,(R (R (R Z6799 u24 24) u88 88) u104 104),Z2338,Z2338⟩,⟨Z3199,Z7430,Z3199,Z3199⟩⟩,⟨⟨Z705,Z4494,Z705,Z705⟩,⟨Z1504,Z5978,Z1504,Z1504⟩,⟨(R u113 Z2535 113),Z7030,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3378,(R (R (R Z7551 u24 24) u88 88) u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3665,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,(R (R Z4774 u36 36) u100 100),Z969,Z969⟩,⟨(R Z1893 u38 38),(R (R Z6358 u24 24) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2777 u38 38),(R (R (R Z7205 u24 24) u82 82) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z284,Z3866,Z284,Z284⟩,⟨(R Z1127 u82 82),(R (R Z5212 u36 36) u100 100),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R u106 Z2165 106),Z6656,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2965,(R (R Z7307 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4213 u36 36) u100 100),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1375,(R (R Z5709 u36 36) u100 100),Z1375,Z1375⟩,⟨(R u106 Z2375 106),Z6861,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3252 127),(R (R Z7497 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4539,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1520,Z6054,Z1520,Z1520⟩,⟨(R u49 Z2551 49),(R (R (R Z7054 u24 24) u74 74) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3456,Z7573,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3704,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1006,(R (R Z4865 u36 36) u100 100),Z1006,Z1006⟩,⟨(R u102 Z1960 102),(R (R Z6392 u24 24) u88 88),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z2821 63),(R Z7224 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3927,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1235,Z5307,Z1235,Z1235⟩,⟨Z2193,(R Z6736 u74 74),Z2193,Z2193⟩,⟨(R u127 Z3062 127),Z7338,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 (R Z614 u74 74) 76),Z4290,(R u76 (R Z614 u74 74) 76),(R u76 (R Z614 u74 74) 76)⟩,⟨(R u26 Z1407 26),(R (R (R Z5767 u36 36) u100 100) u126 126),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6914 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3268 63),(R (R Z7513 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z754 79),(R (R (R Z4582 u36 36) u100 100) u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6130 u74 74),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2623 113),(R (R (R Z7093 u24 24) u74 74) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3506,Z7649,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,Z7766,(R u1 Z12 1)⟩,⟨Z811,Z4696,Z811,Z811⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6216 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2696 u100 100),(R Z7166 u74 74),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u1 Z211 1),Z3769,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1063,(R Z5087 u126 126),Z1063,Z1063⟩,⟨(R Z2024 u104 104),Z6492,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2885 u24 24),(R Z7259 u82 82),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z390,(R Z4046 u126 126),Z390,Z390⟩,⟨(R u26 Z1295 26),Z5408,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u76 Z2275 76),Z6777,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3140 63),(R (R Z7401 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z669,Z4458,Z669,Z669⟩,⟨Z1483,(R Z5870 u126 126),Z1483,Z1483⟩,⟨(R u49 Z2518 49),(R (R Z6957 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3326,(R (R Z7538 u24 24) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z943,Z4753,Z943,Z943⟩,⟨Z1808,Z6288,Z1808,Z1808⟩,⟨(R u113 Z2743 113),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z268,Z3829,Z268,Z268⟩,⟨Z1094,Z5167,Z1094,Z1094⟩,⟨(R Z2107 u42 42),Z6608,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2932 49),(R Z7286 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z455 u74 74),Z4176,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1341,(R (R Z5611 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2343,(R (R Z6804 u24 24) u88 88),Z2343,Z2343⟩,⟨Z3203,Z7459,Z3203,Z3203⟩⟩,⟨⟨Z717,Z4504,Z717,Z717⟩,⟨Z1508,Z5994,Z1508,Z1508⟩,⟨(R u113 Z2539 113),(R (R (R (R Z7039 u24 24) u74 74) u82 82) u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3395,(R (R Z7556 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z88,Z3680,Z88,Z88⟩,⟨Z974,(R (R Z4789 u36 36) u100 100),Z974,Z974⟩,⟨(R u102 Z1900 102),(R (R Z6364 u24 24) u88 88),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2783,(R (R (R Z7209 u24 24) u82 82) u88 88),Z2783,Z2783⟩⟩,⟨⟨(R u102 Z289 102),Z3875,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1142,(R (R Z5258 u36 36) u100 100),Z1142,Z1142⟩,⟨(R u106 Z2173 106),Z6676,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u26 Z2983 26),(R (R Z7311 u24 24) u88 88),(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u79 Z555 79),Z4234,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1389,(R (R Z5714 u36 36) u100 100),Z1389,Z1389⟩,⟨(R u102 Z2383 102),(R Z6891 u74 74),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3256 127),(R (R Z7501 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4558 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1540,Z6080,Z1540,Z1540⟩,⟨(R u113 Z2572 113),(R Z7081 u74 74),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3463,Z7584,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z139,Z3729,Z139,Z139⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4896 u124 124),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u102 Z1970 102),(R (R Z6400 u24 24) u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2837 127),(R (R Z7231 u82 82) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3963,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1254,Z5341,Z1254,Z1254⟩,⟨Z2211,(R Z6747 u74 74),Z2211,Z2211⟩,⟨Z3079,Z7342,Z3079,Z3079⟩⟩,⟨⟨Z618,(R Z4306 u124 124),Z618,Z618⟩,⟨(R u76 Z1426 76),(R (R (R Z5777 u36 36) u100 100) u124 124),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2467,Z6929,Z2467,Z2467⟩,⟨(R u63 Z3272 63),(R (R Z7517 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R (R Z4587 u36 36) u100 100) u126 126),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1627 u24 24),(R (R Z6144 u74 74) u104 104),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2634 113),(R Z7098 u74 74),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3517,Z7664,Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,(R Z7827 u104 104),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4710,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6236,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2700,(R Z7175 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z226 65),Z3791,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1071,(R (R Z5128 u36 36) u100 100),Z1071,Z1071⟩,⟨Z2029,Z6534,Z2029,Z2029⟩,⟨(R Z2907 u88 88),(R Z7267 u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4128,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1299 26),(R Z5415 u124 124),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2303,Z6784,Z2303,Z2303⟩,⟨(R u127 Z3165 127),(R (R Z7406 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z684,(R Z4466 u126 126),Z684,Z684⟩,⟨Z1495,Z5954,Z1495,Z1495⟩,⟨(R u113 Z2527 113),Z6979,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3352,(R (R Z7543 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z951,(R (R Z4758 u36 36) u100 100),Z951,Z951⟩,⟨(R Z1813 u100 100),Z6300,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2753,(R Z7193 u82 82),Z2753,Z2753⟩⟩,⟨⟨(R Z272 u38 38),Z3837,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1100 u24 24),Z5197,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u106 Z2113 106),(R Z6630 u104 104),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u113 Z2946 113),(R Z7291 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z512,(R Z4184 u124 124),Z512,Z512⟩,⟨Z1357,(R (R (R Z5616 u36 36) u100 100) u126 126),Z1357,Z1357⟩,⟨Z2348,Z6816,Z2348,Z2348⟩,⟨(R u63 Z3237 63),Z7481,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z721,(R (R Z4513 u36 36) u100 100),Z721,Z721⟩,⟨(R u26 Z1512 26),Z6008,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2543 49),(R (R Z7044 u74 74) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3415,(R (R Z7561 u24 24) u88 88),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3688,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z984,(R (R Z4828 u36 36) u100 100),Z984,Z984⟩,⟨(R u102 Z1907 102),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u102 Z2795 102),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u102 Z293 102),Z3880,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1168,(R (R Z5271 u36 36) u100 100),Z1168,Z1168⟩,⟨(R u106 Z2183 106),(R Z6714 u82 82),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u63 Z3024 63),(R (R Z7316 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4250 u126 126),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1394,Z5743,Z1394,Z1394⟩,⟨Z2401,(R Z6904 u82 82),Z2401,Z2401⟩,⟨(R u127 Z3260 127),(R (R (R Z7505 u24 24) u88 88) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4568 u36 36) u100 100),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1550 u126 126),(R (R Z6104 u74 74) u82 82),(R Z1550 u126 126),(R Z1550 u126 126)⟩,⟨(R u49 Z2597 49),(R (R (R Z7085 u24 24) u74 74) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3488,Z7623,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3741,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1023,(R (R Z4903 u124 124) u126 126),Z1023,Z1023⟩,⟨(R (R u102 Z1974 102) u104 104),Z6412,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z2847 127),(R Z7235 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3986,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1280,(R (R Z5353 u36 36) u100 100),Z1280,Z1280⟩,⟨Z2230,(R Z6751 u82 82),Z2230,Z2230⟩,⟨Z3088,Z7359,Z3088,Z3088⟩⟩,⟨⟨(R u15 Z630 15),Z4422,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1447,(R (R (R Z5781 u36 36) u100 100) u124 124),Z1447,Z1447⟩,⟨Z2478,Z6941,Z2478,Z2478⟩,⟨(R u127 Z3299 127),(R (R Z7521 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4634,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1631 u24 24),(R Z6172 u82 82),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2647,(R Z7106 u74 74),Z2647,Z2647⟩,⟨Z3528,Z7679,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 Z875 26),(R Z4718 u126 126),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6252,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2707 49),(R Z7180 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3810,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1076,(R Z5147 u126 126),Z1076,Z1076⟩,⟨Z2050,Z6572,Z2050,Z2050⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z7273 u82 82) u104 104),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z415 1),Z4146,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u26 Z1303 26),(R (R Z5468 u36 36) u100 100),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2319,(R (R Z6793 u24 24) u88 88),Z2319,Z2319⟩,⟨Z3185,(R (R Z7410 u24 24) u88 88),Z3185,Z3185⟩⟩,⟨⟨Z691,Z4482,Z691,Z691⟩,⟨Z1500,Z5968,Z1500,Z1500⟩,⟨(R u113 Z2531 113),(R Z7018 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3359,(R (R (R Z7547 u24 24) u88 88) u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3649,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z964,(R Z4766 u124 124),Z964,Z964⟩,⟨Z1871,Z6344,Z1871,Z1871⟩,⟨Z2768,(R Z7201 u82 82),Z2768,Z2768⟩⟩,⟨⟨(R u102 Z277 102),Z3860,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1122,Z5204,Z1122,Z1122⟩,⟨Z2125,(R Z6640 u104 104),Z2125,Z2125⟩,⟨(R u113 Z2955 113),Z7298,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z531 15),Z4202,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1366,(R (R Z5668 u36 36) u100 100),Z1366,Z1366⟩,⟨Z2364,Z6828,Z2364,Z2364⟩,⟨(R u127 Z3248 127),(R (R Z7492 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4522,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1516,Z6042,Z1516,Z1516⟩,⟨(R u49 Z2547 49),(R (R Z7048 u74 74) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3430,(R (R Z7565 u24 24) u88 88),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3696,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z992 u24 24),(R (R Z4860 u36 36) u100 100),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R u102 Z1956 102),(R (R Z6384 u24 24) u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2808 63),(R Z7217 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3886,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1177 u88 88),(R (R (R Z5275 u36 36) u100 100) u124 124),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u106 (R Z2187 u74 74) 106),Z6728,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨(R u63 Z3037 63),Z7321,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z610 76),Z4266,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1399,(R (R Z5763 u36 36) u100 100),Z1399,Z1399⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6908 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3264,(R (R Z7509 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4577 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6118 u74 74),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2610 49),(R (R (R Z7089 u24 24) u74 74) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3496,Z7633,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3758,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1045,Z5068,Z1045,Z1045⟩,⟨Z1978,Z6432,Z1978,Z1978⟩,⟨Z2855,(R (R Z7241 u82 82) u104 104),Z2855,Z2855⟩⟩,⟨⟨Z366,(R (R Z4010 u36 36) u100 100),Z366,Z366⟩,⟨(R Z1286 u90 90),(R Z5372 u126 126),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2240,(R Z6755 u82 82),Z2240,Z2240⟩,⟨Z3095,(R Z7381 u104 104),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4432 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1469,(R (R (R Z5785 u36 36) u100 100) u126 126),Z1469,Z1469⟩,⟨Z2499,(R (R Z6949 u24 24) u88 88),Z2499,Z2499⟩,⟨Z3318,(R (R Z7528 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z787 79),(R Z4644 u124 124),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1653 u88 88),(R Z6184 u82 82),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2668 u36 36),(R (R Z7121 u74 74) u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3542,Z7686,Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3575,(R Z7717 u104 104),(R u1 Z7 1)⟩,⟨(R u79 Z792 79),(R Z4688 u124 124),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6204 u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2686,(R (R Z7154 u74 74) u104 104),Z2686,Z2686⟩⟩,⟨⟨Z194,Z3763,Z194,Z194⟩,⟨Z1057,(R (R Z5078 u36 36) u100 100),Z1057,Z1057⟩,⟨Z2002,Z6448,Z2002,Z2002⟩,⟨(R Z2882 u24 24),(R Z7255 u82 82),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R Z378 u24 24),Z4034,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u26 Z1292 26),(R (R Z5379 u36 36) u100 100),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R Z6765 u24 24) u88 88),(R (R (R Z2268 u12 12) u36 36) u42 42),(R (R (R Z2268 u12 12) u36 36) u42 42)⟩,⟨(R u63 Z3128 63),(R (R Z7398 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4452,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1480,Z5853,Z1480,Z1480⟩,⟨(R Z2505 u104 104),(R (R Z6954 u24 24) u88 88),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3323,(R (R Z7535 u24 24) u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z935,(R (R Z4730 u124 124) u126 126),Z935,Z935⟩,⟨Z1765,Z6272,Z1765,Z1765⟩,⟨(R u113 Z2733 113),(R Z7185 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z249,Z3823,Z249,Z249⟩,⟨Z1085,(R (R Z5154 u36 36) u100 100),Z1085,Z1085⟩,⟨Z2095,Z6596,Z2095,Z2095⟩,⟨(R u49 Z2926 49),(R Z7283 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z449 65),Z4168,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1308 26),(R (R Z5598 u36 36) u100 100),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2339,(R (R Z6801 u24 24) u88 88),Z2339,Z2339⟩,⟨Z3200,Z7440,Z3200,Z3200⟩⟩,⟨⟨Z706,Z4496,Z706,Z706⟩,⟨(R u26 Z1505 26),Z5986,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2536 113),Z7035,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3380,(R (R Z7553 u24 24) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3666,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z970,Z4780,Z970,Z970⟩,⟨(R Z1894 u38 38),(R (R Z6359 u24 24) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2778 u38 38),(R (R (R Z7206 u24 24) u82 82) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z285,Z3868,Z285,Z285⟩,⟨(R (R Z1128 u82 82) u88 88),Z5236,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R u106 Z2167 106),Z6660,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u26 Z2969 26),(R (R Z7308 u24 24) u88 88),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4214 u36 36) u100 100),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1376,(R (R Z5711 u36 36) u100 100),Z1376,Z1376⟩,⟨(R u102 Z2376 102),(R Z6867 u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3253 127),(R (R Z7498 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4542,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1528,Z6068,Z1528,Z1528⟩,⟨(R u113 Z2568 113),(R Z7065 u74 74),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3458,Z7574,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3706,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1016,(R (R (R Z4866 u36 36) u100 100) u124 124),Z1016,Z1016⟩,⟨(R u102 Z1967 102),(R (R Z6394 u24 24) u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2824 63),(R Z7226 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3931,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1236 26),(R Z5308 u124 124),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2197,(R Z6738 u74 74),Z2197,Z2197⟩,⟨(R u127 Z3063 127),Z7339,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),Z4294,(R u76 (R Z615 u74 74) 76),(R u76 (R Z615 u74 74) 76)⟩,⟨(R u26 Z1409 26),(R (R Z5774 u36 36) u100 100),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2454,(R Z6916 u82 82),Z2454,Z2454⟩,⟨(R u63 Z3269 63),(R (R Z7514 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z4584 u36 36) u100 100) u124 124),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6132 u74 74),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2624 113),(R (R (R Z7094 u24 24) u74 74) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3508,Z7657,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,Z7767,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4698,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6220 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2697 u100 100) u124 124),(R Z7167 u74 74),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨(R u1 Z213 1),Z3771,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1064,(R (R Z5092 u36 36) u100 100),Z1064,Z1064⟩,⟨(R Z2025 u104 104),Z6496,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2886,(R Z7263 u82 82),Z2886,Z2886⟩⟩,⟨⟨(R Z400 u88 88),Z4122,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u26 Z1296 26),(R Z5411 u126 126),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u106 (R u76 Z2281 76) 106),(R (R Z6779 u24 24) u88 88),(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨(R u127 Z3162 127),(R (R Z7402 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z671,Z4460,Z671,Z671⟩,⟨Z1490,(R (R Z5872 u124 124) u126 126),Z1490,Z1490⟩,⟨(R u49 Z2524 49),(R (R Z6958 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3327,(R (R (R Z7539 u24 24) u88 88) u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z35,Z3637,Z35,Z35⟩,⟨Z948,Z4755,Z948,Z948⟩,⟨Z1809,Z6292,Z1809,Z1809⟩,⟨(R u113 Z2744 113),(R Z7189 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3830,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1095,(R Z5188 u124 124),Z1095,Z1095⟩,⟨(R Z2108 u42 42),Z6612,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2935,(R Z7287 u82 82),Z2935,Z2935⟩⟩,⟨⟨(R u26 Z465 26),Z4178,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1343,(R (R Z5613 u36 36) u100 100),Z1343,Z1343⟩,⟨Z2344,(R (R Z6805 u24 24) u88 88),Z2344,Z2344⟩,⟨(R u63 Z3232 63),Z7466,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z718 u74 74),(R Z4508 u124 124),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1509,Z5996,Z1509,Z1509⟩,⟨(R u113 Z2540 113),(R (R Z7040 u74 74) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3397,(R (R Z7558 u24 24) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3682,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z978,(R Z4797 u124 124),Z978,Z978⟩,⟨(R u102 Z1901 102),(R (R Z6366 u24 24) u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2789 102),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨Z290,Z3876,Z290,Z290⟩,⟨(R Z1153 u24 24),Z5264,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2174 106),Z6684,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R (R (R Z3013 u90 90) u124 124) u126 126),(R (R Z7312 u24 24) u88 88),(R (R (R Z3013 u90 90) u124 124) u126 126),(R (R (R Z3013 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z556 79),Z4238,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1390,(R (R (R Z5715 u36 36) u100 100) u124 124),Z1390,Z1390⟩,⟨(R u106 (R u102 Z2385 102) 106),(R (R Z6894 u74 74) u104 104),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨(R u127 Z3257 127),(R (R Z7502 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4560 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1547 u90 90),Z6084,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2573 113),(R (R (R Z7082 u24 24) u74 74) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3464,Z7587,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z141,Z3733,Z141,Z141⟩,⟨(R Z1020 u82 82),(R Z4897 u126 126),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6402,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 Z2840 127),(R Z7232 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z3971 u126 126),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1273,(R (R Z5342 u36 36) u100 100),Z1273,Z1273⟩,⟨Z2217,(R Z6748 u82 82),Z2217,Z2217⟩,⟨Z3085,Z7349,Z3085,Z3085⟩⟩,⟨⟨(R u15 Z619 15),(R Z4308 u124 124),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u76 Z1428 76),(R (R (R Z5778 u36 36) u100 100) u126 126),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2471,(R (R Z6932 u24 24) u88 88),Z2471,Z2471⟩,⟨(R u63 Z3273 63),(R (R Z7518 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4588 u36 36) u100 100) u126 126),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1628 u24 24),(R Z6148 u74 74),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2635 113),(R (R Z7100 u74 74) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3521,Z7666,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R Z7828 u104 104),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4712,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1712,(R (R Z6238 u24 24) u88 88),Z1712,Z1712⟩,⟨(R u49 Z2701 49),(R Z7176 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3794,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1072,(R Z5137 u126 126),Z1072,Z1072⟩,⟨Z2038,Z6536,Z2038,Z2038⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z7270 u82 82),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4138,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u26 Z1300 26),(R (R Z5454 u36 36) u100 100),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2304,Z6785,Z2304,Z2304⟩,⟨(R u127 Z3166 127),(R (R Z7407 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z688,(R Z4468 u126 126),Z688,Z688⟩,⟨Z1496,(R Z5958 u74 74),Z1496,Z1496⟩,⟨(R u113 Z2528 113),Z6981,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3353,(R (R Z7544 u24 24) u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z952,Z4763,Z952,Z952⟩,⟨(R Z1814 u100 100),Z6314,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2755,(R Z7194 u82 82),Z2755,Z2755⟩⟩,⟨⟨(R Z273 u38 38),Z3854,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1110,(R (R Z5198 u36 36) u100 100),Z1110,Z1110⟩,⟨(R u106 Z2115 106),(R Z6632 u104 104),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2947 113),(R Z7292 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4186 u126 126),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1361,(R (R Z5653 u36 36) u100 100),Z1361,Z1361⟩,⟨Z2351,Z6817,Z2351,Z2351⟩,⟨(R u63 Z3238 63),(R (R Z7489 u24 24) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z722 u74 74),(R (R Z4514 u36 36) u100 100),(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u26 Z1513 26),Z6022,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2544 49),(R (R Z7045 u74 74) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3417,(R (R Z7562 u24 24) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3689,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z985,(R (R Z4839 u36 36) u100 100),Z985,Z985⟩,⟨Z1911,(R (R (R Z6376 u24 24) u88 88) u104 104),Z1911,Z1911⟩,⟨(R u102 Z2798 102),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z294,Z3881,Z294,Z294⟩,⟨Z1171,(R (R Z5272 u36 36) u100 100),Z1171,Z1171⟩,⟨(R u106 (R Z2184 u74 74) 106),(R (R Z6717 u24 24) u88 88),(R u106 (R Z2184 u74 74) 106),(R u106 (R Z2184 u74 74) 106)⟩,⟨(R u63 Z3025 63),(R (R Z7317 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z601 76),(R Z4252 u126 126),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u26 Z1395 26),Z5747,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6905 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3261 127),(R (R Z7506 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4570 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1551 u90 90) u126 126),(R Z6110 u74 74),(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨(R u49 Z2598 49),(R (R (R Z7086 u24 24) u74 74) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3489,Z7626,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3742,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1025,Z5060,Z1025,Z1025⟩,⟨(R u102 Z1975 102),Z6416,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2849 127),(R Z7236 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z349,Z3998,Z349,Z349⟩,⟨(R Z1282 u90 90),(R Z5362 u126 126),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2236,(R Z6752 u82 82),Z2236,Z2236⟩,⟨Z3091,Z7361,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z631 15),Z4424,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1452,(R (R (R Z5782 u36 36) u100 100) u126 126),Z1452,Z1452⟩,⟨Z2479,(R (R Z6946 u24 24) u88 88),Z2479,Z2479⟩,⟨(R u127 Z3300 127),(R (R Z7523 u24 24) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4636,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1644,(R Z6176 u82 82),Z1644,Z1644⟩,⟨Z2652,(R Z7107 u74 74),Z2652,Z2652⟩,⟨Z3536,Z7682,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3616,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z887,(R Z4720 u126 126),Z887,Z887⟩,⟨(R (R Z1736 u36 36) u42 42),Z6256,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2719 49),(R (R Z7181 u82 82) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3811,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1081,(R (R Z5149 u36 36) u100 100),Z1081,Z1081⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6574 u104 104),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2912,(R (R Z7276 u82 82) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4150 u36 36) u100 100),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u26 Z1304 26),(R (R Z5469 u36 36) u100 100),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2326,(R (R Z6794 u24 24) u88 88),Z2326,Z2326⟩,⟨Z3194,Z7412,Z3194,Z3194⟩⟩,⟨⟨Z692,Z4484,Z692,Z692⟩,⟨(R u26 Z1501 26),Z5970,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2532 113),(R Z7019 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3372,(R (R (R Z7548 u24 24) u88 88) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3651,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z965,(R Z4767 u126 126),Z965,Z965⟩,⟨Z1885,(R (R Z6350 u24 24) u88 88),Z1885,Z1885⟩,⟨Z2771,(R (R (R Z7202 u24 24) u82 82) u88 88),Z2771,Z2771⟩⟩,⟨⟨Z281,Z3861,Z281,Z281⟩,⟨(R (R Z1123 u82 82) u88 88),Z5205,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2135,(R Z6648 u104 104),Z2135,Z2135⟩,⟨(R u113 Z2956 113),Z7299,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z536 u12 12),Z4204,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1369,(R (R Z5669 u36 36) u100 100),Z1369,Z1369⟩,⟨(R (R Z2370 u38 38) u42 42),Z6835,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3249 127),(R (R Z7493 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4530,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u26 Z1517 26),Z6044,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2548 49),(R (R Z7049 u74 74) u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3451,(R (R Z7566 u24 24) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3697,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z995 u24 24),(R (R Z4862 u36 36) u100 100),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u102 Z1957 102),(R (R Z6386 u24 24) u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2811 63),(R Z7218 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3895,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1179 u88 88),(R (R (R Z5276 u36 36) u100 100) u126 126),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 (R Z2188 u74 74) 106),(R (R Z6731 u74 74) u82 82),(R u106 (R Z2188 u74 74) 106),(R u106 (R Z2188 u74 74) 106)⟩,⟨(R u127 Z3056 127),Z7331,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z611 76),Z4270,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1401,(R (R Z5764 u36 36) u100 100),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6910 u82 82) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3265 63),(R (R Z7510 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4578 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6120 u74 74),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2619,(R (R (R Z7090 u24 24) u74 74) u88 88),Z2619,Z2619⟩,⟨Z3498,(R Z7636 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3759,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1046,Z5069,Z1046,Z1046⟩,⟨Z1983,Z6436,Z1983,Z1983⟩,⟨Z2859,(R Z7244 u82 82),Z2859,Z2859⟩⟩,⟨⟨Z368,(R (R Z4012 u36 36) u100 100),Z368,Z368⟩,⟨Z1287,(R (R Z5374 u36 36) u100 100),Z1287,Z1287⟩,⟨Z2241,(R Z6756 u82 82),Z2241,Z2241⟩,⟨Z3096,Z7389,Z3096,Z3096⟩⟩,⟨⟨(R u79 Z647 79),Z4438,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1470,(R (R (R Z5786 u36 36) u100 100) u124 124),Z1470,Z1470⟩,⟨(R Z2501 u104 104),(R (R Z6950 u24 24) u88 88),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3319,(R (R Z7529 u24 24) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z788 79),(R Z4646 u126 126),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1654 u88 88),(R Z6188 u82 82),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2669,(R Z7124 u74 74),Z2669,Z2669⟩,⟨Z3543,Z7687,Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3578,Z7727,(R u1 Z8 1)⟩,⟨(R u79 Z793 79),(R Z4692 u126 126),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6208 u82 82) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2694 u100 100) u124 124),(R (R Z7157 u74 74) u104 104),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨(R u1 Z200 1),Z3764,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1058,Z5083,Z1058,Z1058⟩,⟨Z2015,Z6456,Z2015,Z2015⟩,⟨(R Z2883 u24 24),(R Z7256 u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z379 u24 24),Z4038,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u26 Z1293 26),(R (R (R Z5380 u36 36) u100 100) u124 124),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u106 Z2269 106),Z6767,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u63 Z3136 63),(R (R Z7399 u24 24) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4454,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1481,Z5863,Z1481,Z1481⟩,⟨(R u49 Z2510 49),(R (R Z6955 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3324,(R (R Z7536 u24 24) u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,(R (R Z4732 u124 124) u126 126),Z940,Z940⟩,⟨(R Z1788 u36 36),Z6276,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2738 113),(R Z7186 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z258,Z3826,Z258,Z258⟩,⟨Z1086,(R (R (R Z5155 u36 36) u100 100) u124 124),Z1086,Z1086⟩,⟨Z2099,(R Z6602 u104 104),Z2099,Z2099⟩,⟨(R u49 Z2927 49),(R Z7284 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z450 65),Z4170,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u26 Z1310 26),(R Z5606 u124 124),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2340,(R (R Z6802 u24 24) u88 88),Z2340,Z2340⟩,⟨Z3201,Z7442,Z3201,Z3201⟩⟩,⟨⟨Z707,Z4498,Z707,Z707⟩,⟨(R u26 Z1506 26),Z5990,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2537 113),(R (R Z7037 u74 74) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3392,(R (R Z7554 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3668,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z972,(R Z4782 u124 124),Z972,Z972⟩,⟨(R Z1896 u38 38),(R (R Z6360 u24 24) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2779 u38 38),(R (R (R Z7207 u24 24) u82 82) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u102 Z286 102),Z3873,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1129,(R Z5245 u124 124),Z1129,Z1129⟩,⟨(R u106 Z2168 106),Z6668,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u26 Z2972 26),(R (R Z7309 u24 24) u88 88),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4215 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1382,(R (R Z5712 u36 36) u100 100),Z1382,Z1382⟩,⟨(R u106 (R u102 Z2379 102) 106),(R (R Z6884 u74 74) u82 82),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨(R u127 Z3254 127),(R (R Z7499 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4546 u124 124),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1529,Z6072,Z1529,Z1529⟩,⟨(R u113 Z2569 113),(R (R (R Z7068 u24 24) u74 74) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3460,Z7577,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3719,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R (R Z4867 u36 36) u100 100) u126 126),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u102 Z1968 102),(R (R Z6396 u24 24) u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2826 63),(R Z7227 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3943,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1238 26),(R Z5309 u126 126),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2198,(R (R Z6741 u74 74) u104 104),Z2198,Z2198⟩,⟨(R Z3068 u124 124),Z7340,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u76 Z616 76),Z4298,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1412,(R (R Z5775 u36 36) u100 100),Z1412,Z1412⟩,⟨Z2465,(R (R Z6918 u24 24) u88 88),Z2465,Z2465⟩,⟨(R u63 Z3270 63),(R (R (R Z7515 u24 24) u88 88) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z757 79),(R (R (R Z4585 u36 36) u100 100) u126 126),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6136 u74 74),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2632 113),(R Z7096 u74 74),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3510,Z7659,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3593,Z7768,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4700,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6228 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2698 u100 100) u124 124),(R Z7171 u74 74),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3773,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1069,(R (R Z5117 u36 36) u100 100),Z1069,Z1069⟩,⟨(R Z2027 u104 104),Z6516,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2896,(R Z7264 u82 82),Z2896,Z2896⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4124,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u26 Z1297 26),(R Z5413 u124 124),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2295,Z6781,Z2295,Z2295⟩,⟨(R u127 Z3163 127),(R (R Z7403 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z678,(R Z4462 u124 124),Z678,Z678⟩,⟨Z1492,Z5874,Z1492,Z1492⟩,⟨(R u113 Z2525 113),Z6972,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3328,(R (R Z7541 u24 24) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3639,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z949,Z4756,Z949,Z949⟩,⟨Z1810,(R (R Z6294 u24 24) u88 88),Z1810,Z1810⟩,⟨(R u113 Z2745 113),(R Z7190 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3831,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1096,(R Z5190 u124 124),Z1096,Z1096⟩,⟨(R u106 Z2110 106),Z6616,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2940 113),(R Z7289 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u26 Z476 26),Z4180,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1355,(R (R Z5614 u36 36) u100 100),Z1355,Z1355⟩,⟨Z2345,Z6810,Z2345,Z2345⟩,⟨(R u63 Z3233 63),(R Z7469 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z719 u74 74),(R Z4510 u126 126),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1510,Z5998,Z1510,Z1510⟩,⟨Z2541,(R (R Z7041 u74 74) u82 82),Z2541,Z2541⟩,⟨Z3399,(R (R Z7559 u24 24) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3684,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z979,(R Z4798 u126 126),Z979,Z979⟩,⟨(R u102 Z1905 102),(R (R Z6368 u24 24) u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2791 102),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u102 Z291 102),Z3878,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1154 u24 24),(R Z5266 u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2176 106),Z6696,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3018,(R (R (R Z7313 u24 24) u88 88) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z557 79),Z4240,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1392,(R (R (R Z5716 u36 36) u100 100) u126 126),Z1392,Z1392⟩,⟨(R u102 Z2389 102),(R Z6901 u82 82),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u127 Z3258 127),(R (R Z7503 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4565 u36 36) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1548 u90 90) u126 126),Z6096,(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨(R u113 Z2575 113),(R (R (R Z7083 u24 24) u74 74) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3465,Z7596,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3735,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1021 u88 88),(R Z4900 u126 126),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6406,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z2841 127),(R Z7233 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3978,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1274,(R Z5350 u124 124),Z1274,Z1274⟩,⟨Z2223,(R Z6749 u82 82),Z2223,Z2223⟩,⟨Z3086,Z7350,Z3086,Z3086⟩⟩,⟨⟨(R u15 Z621 15),(R Z4310 u126 126),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u76 Z1437 76),(R (R Z5779 u36 36) u100 100),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2475,Z6935,Z2475,Z2475⟩,⟨(R u63 Z3274 63),(R (R Z7519 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4628,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1629,(R Z6162 u74 74),Z1629,Z1629⟩,⟨(R u113 Z2636 113),(R Z7102 u74 74),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3524,(R Z7670 u104 104),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,Z7852,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4714 u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z6240 u24 24) u88 88),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u49 Z2705 49),(R Z7177 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3799,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1074,(R (R Z5138 u36 36) u100 100),Z1074,Z1074⟩,⟨Z2039,Z6548,Z2039,Z2039⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7271 u82 82),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z406,Z4140,Z406,Z406⟩,⟨(R u26 Z1301 26),(R (R Z5465 u36 36) u100 100),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2317,(R Z6786 u104 104),Z2317,Z2317⟩,⟨(R Z3175 u126 126),(R (R Z7408 u24 24) u88 88),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z689,Z4470,Z689,Z689⟩,⟨Z1497,(R Z5960 u74 74),Z1497,Z1497⟩,⟨(R u113 Z2529 113),(R Z6985 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3355,(R (R Z7545 u24 24) u88 88),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3645,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z960,Z4764,Z960,Z960⟩,⟨(R Z1815 u100 100),(R Z6322 u104 104),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2762,(R (R Z7195 u82 82) u104 104),Z2762,Z2762⟩⟩,⟨⟨Z275,Z3858,Z275,Z275⟩,⟨Z1111,Z5200,Z1111,Z1111⟩,⟨(R u106 Z2116 106),(R Z6636 u104 104),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2952 113),(R (R Z7293 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4188 u126 126),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1363,(R (R Z5664 u36 36) u100 100),Z1363,Z1363⟩,⟨Z2352,Z6818,Z2352,Z2352⟩,⟨(R u63 Z3241 63),(R (R Z7490 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z4515 u36 36) u100 100),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1514,(R Z6036 u82 82),Z1514,Z1514⟩,⟨(R u49 Z2545 49),(R (R (R Z7046 u74 74) u82 82) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3418,(R (R Z7563 u24 24) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3690,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z986,(R (R Z4849 u36 36) u100 100),Z986,Z986⟩,⟨Z1923,(R (R Z6380 u24 24) u88 88),Z1923,Z1923⟩,⟨(R Z2801 u126 126),(R Z7215 u82 82),(R Z2801 u126 126),(R Z2801 u126 126)⟩⟩,⟨⟨Z300,Z3884,Z300,Z300⟩,⟨Z1174,(R (R Z5273 u36 36) u100 100),Z1174,Z1174⟩,⟨(R u106 (R Z2185 u74 74) 106),Z6719,(R u106 (R Z2185 u74 74) 106),(R u106 (R Z2185 u74 74) 106)⟩,⟨(R u63 Z3030 63),(R (R Z7318 u24 24) u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u76 Z608 76),Z4262,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u26 Z1396 26),(R Z5749 u126 126),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6906 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3262 127),(R (R Z7507 u24 24) u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4574 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1552 u90 90) u126 126),(R (R (R Z6114 u24 24) u74 74) u88 88),(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,⟨(R u49 Z2608 49),(R (R (R Z7087 u24 24) u74 74) u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3491,Z7627,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3746,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1037,Z5062,Z1037,Z1037⟩,⟨(R (R u102 Z1976 102) u104 104),Z6420,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u127 Z2850 127),(R Z7237 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z353,Z4002,Z353,Z353⟩,⟨(R Z1283 u90 90),(R (R Z5363 u36 36) u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2237,(R Z6753 u82 82),Z2237,Z2237⟩,⟨Z3093,Z7368,Z3093,Z3093⟩⟩,⟨⟨(R u15 Z634 15),Z4426,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1464,(R (R Z5783 u36 36) u100 100),Z1464,Z1464⟩,⟨Z2492,(R (R Z6947 u24 24) u88 88),Z2492,Z2492⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R (R Z7524 u24 24) u88 88) u104 104),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4638,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1645,(R (R (R Z6178 u24 24) u82 82) u88 88),Z1645,Z1645⟩,⟨Z2658,(R (R Z7111 u74 74) u104 104),Z2658,Z2658⟩,⟨Z3538,Z7683,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3617,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,(R Z4722 u124 124),Z917,Z917⟩,⟨(R (R Z1737 u38 38) u42 42),Z6260,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2727 113),(R Z7182 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3813,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1082,(R (R Z5151 u36 36) u100 100),Z1082,Z1082⟩,⟨(R (R Z2053 u36 36) u38 38),Z6580,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u49 Z2914 49),(R (R Z7277 u82 82) u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4152 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1305 26),(R (R Z5470 u36 36) u100 100),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2327,(R (R Z6795 u24 24) u88 88),Z2327,Z2327⟩,⟨Z3197,Z7422,Z3197,Z3197⟩⟩,⟨⟨Z694,Z4490,Z694,Z694⟩,⟨Z1502,(R (R Z5974 u24 24) u88 88),Z1502,Z1502⟩,⟨(R u113 Z2533 113),(R Z7020 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3373,(R (R (R Z7549 u24 24) u88 88) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3661,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z966,Z4771,Z966,Z966⟩,⟨Z1886,(R (R Z6352 u24 24) u88 88),Z1886,Z1886⟩,⟨(R Z2774 u38 38),(R (R (R Z7203 u24 24) u82 82) u88 88),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u102 Z282 102),Z3863,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z5206 u124 124),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u106 Z2163 106),(R Z6650 u104 104),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u113 Z2958 113),(R Z7300 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4206,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1370,(R (R (R Z5670 u36 36) u100 100) u124 124),Z1370,Z1370⟩,⟨(R (R Z2373 u38 38) u42 42),Z6836,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R u127 Z3250 127),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4534,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u26 Z1518 26),(R (R Z6046 u24 24) u88 88),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2549 49),(R (R Z7050 u74 74) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3452,Z7567,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3701,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1004,(R (R Z4863 u36 36) u100 100),Z1004,Z1004⟩,⟨(R u102 Z1958 102),(R (R Z6388 u24 24) u88 88),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z2814 63),(R (R Z7220 u82 82) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3907,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1180 u88 88),Z5303,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2189,(R (R (R Z6734 u24 24) u74 74) u88 88),Z2189,Z2189⟩,⟨(R u127 Z3057 127),Z7332,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),(R (R Z4276 u36 36) u100 100),(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1403,(R (R Z5765 u36 36) u100 100),Z1403,Z1403⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6911 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),(R (R Z7511 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4579 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6122 u74 74),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2621 113),(R (R (R Z7091 u24 24) u74 74) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3501,Z7640,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3760,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1048,(R Z5071 u124 124),Z1048,Z1048⟩,⟨Z1989,Z6438,Z1989,Z1989⟩,⟨Z2860,(R Z7245 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R Z374 u24 24),Z4018,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u26 Z1289 26),(R (R Z5376 u36 36) u100 100),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2242,(R Z6760 u82 82),Z2242,Z2242⟩,⟨Z3097,Z7392,Z3097,Z3097⟩⟩,⟨⟨(R u79 Z648 79),Z4440,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1471,(R (R (R Z5787 u36 36) u100 100) u126 126),Z1471,Z1471⟩,⟨(R Z2502 u104 104),(R (R Z6951 u24 24) u88 88),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3320,(R (R Z7530 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4648 u126 126),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1655,(R Z6194 u82 82),Z1655,Z1655⟩,⟨(R Z2670 u36 36),(R Z7127 u74 74),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3563,(R Z7690 u104 104),Z3563,Z3563⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32388 ok32388)
