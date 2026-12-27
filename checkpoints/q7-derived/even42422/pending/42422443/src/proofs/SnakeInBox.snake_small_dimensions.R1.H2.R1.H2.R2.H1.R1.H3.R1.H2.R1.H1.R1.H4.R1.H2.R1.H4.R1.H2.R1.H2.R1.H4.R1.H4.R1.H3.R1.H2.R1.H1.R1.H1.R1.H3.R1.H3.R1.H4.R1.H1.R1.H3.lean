import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s15046 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 109959484899400) (lf 90117) (lf 90117)) (node (lf 33538661834789) (lf 122609505861712) (lf 33538661834789) (lf 33538661834789)) (lf 68725718605901) (lf 8321925136)) (node (node (lf 5435957261) (lf 6376062984) (lf 5435957261) (lf 5435957261)) (node (lf 35738222026781) (lf 108857557303304) (lf 35738222026781) (lf 35738222026781)) (lf 16712130743) (lf 1008916278163341340)) (node (node (lf 85837127663780156267462668) (lf 115455096930340) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 48933703852041) (lf 97862440861732) (lf 48933703852041) (lf 48933703852041)) (lf 3277077) (lf 1008922876038512680)) (node (node (lf 57727112241189) (lf 105015709335608) (lf 57727112241189) (lf 57727112241189)) (node (lf 102157552558725185994768402) (lf 8117477220718175928376) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3514795) (lf 8322121780))) (node (node (node (lf 4630618117) (lf 123158725001288) (lf 4630618117) (lf 4630618117)) (node (lf 93089501971846011145191444) (lf 6980100184) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 1826911) (lf 109956263641104)) (node (node (lf 46732801187861) (lf 76972189843468) (lf 46732801187861) (lf 46732801187861)) (node (lf 516151) (lf 801717707270930444) (lf 516151) (lf 516151)) (lf 8255135803) (lf 1008901985317273640)) (node (node (lf 778267) (lf 1004400584578973734) (lf 778267) (lf 778267)) (node (lf 13826089098) (lf 114354578554916) (lf 13826089098) (lf 13826089098)) (lf 3326251) (lf 864786790262145070)) (node (node (lf 1507497) (lf 105015977869372) (lf 1507497) (lf 1507497)) (node (lf 64327672045651) (lf 7674755365147364638780) (lf 64327672045651) (lf 64327672045651)) (lf 3219847) (lf 123157516746806))) (node (node (node (lf 9740061023700435124228) (lf 1117012562409111628) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 35737953558581) (lf 76972793364488) (lf 35737953558581) (lf 35737953558581)) (lf 942187) (lf 1117009263874179088)) (node (node (lf 12282159251) (lf 1004400583371014164) (lf 12282159251) (lf 12282159251)) (node (lf 11953868503918762827842) (lf 909804096448970764) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 2105535) (lf 1008906383363850280)) (node (node (lf 4362346513) (lf 105014769516586) (lf 4362346513) (lf 4362346513)) (node (lf 100949364644900102929432590) (lf 846767996390572070) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3506497) (lf 900815590502498350)) (node (node (lf 3154468903) (lf 6980100164) (lf 3154468903) (lf 3154468903)) (node (lf 48934106587207) (lf 111056580591684) (lf 48934106587207) (lf 48934106587207)) (lf 85770228695056) (lf 123157785182266))) (node (node (node (lf 7453250302387237781643) (lf 9150566962934502342742) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1116998273120780456) (lf 101160975794184) (lf 1116998273120780456) (lf 1116998273120780456)) (lf 7584161873) (lf 7084333436405832597532)) (node (node (lf 10537361547) (lf 122606955348004) (lf 10537361547) (lf 10537361547)) (node (lf 117661570228358) (lf 828743703081713684) (lf 117661570228358) (lf 117661570228358)) (lf 17249018049) (lf 1008911880922071080)) (node (node (lf 56628540203047) (lf 1004418177570586674) (lf 56628540203047) (lf 56628540203047)) (node (lf 62127843385361) (lf 97864320352306) (lf 62127843385361) (lf 62127843385361)) (lf 3359055) (lf 102262903357492)) (node (node (lf 7583637521) (lf 108864469893190) (lf 7583637521) (lf 7583637521)) (node (lf 51133398278219) (lf 108858631192646) (lf 51133398278219) (lf 51133398278219)) (lf 864786790262095888) (lf 9150539929242110165056)))) (node (node (node (node (lf 1106053) (lf 8043735289215570313288) (lf 1106053) (lf 1106053)) (node (lf 64324987412517) (lf 114356994695248) (lf 64324987412517) (lf 64324987412517)) (lf 51132995575837) (lf 864793387331960848)) (node (node (lf 5570207763) (lf 6980100104) (lf 5570207763) (lf 5570207763)) (node (lf 68723570860061) (lf 114355115524104) (lf 68723570860061) (lf 68723570860061)) (lf 66528305946681) (lf 1008922875233206300)) (node (node (lf 121506572230805) (lf 14965997604) (lf 121506572230805) (lf 121506572230805)) (node (lf 1646790) (lf 936849882931986468) (lf 1646790) (lf 1646790)) (lf 3490077) (lf 1008923975550156840)) (node (node (lf 57727112241161) (lf 103360468910140) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410819158163) (lf 945857082723811384) (lf 120410819158163) (lf 120410819158163)) (lf 3211625) (lf 15033303092))) (node (node (node (lf 10000375941) (lf 109959485194312) (lf 10000375941) (lf 10000375941)) (node (lf 93696104730989123407855638) (lf 14966227032) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1843423) (lf 981894675969933328)) (node (node (lf 10537312403) (lf 945832893937762316) (lf 10537312403) (lf 10537312403)) (node (lf 1564847) (lf 8117396131735627300876) (lf 1564847) (lf 1564847)) (lf 14020102025499227422780) (lf 837761893560385576)) (node (node (lf 1564833) (lf 122606687125542) (lf 1564833) (lf 1564833)) (node (lf 51132727140427) (lf 108858631045156) (lf 51132727140427) (lf 51132727140427)) (lf 3506485) (lf 819750794793762862)) (node (node (lf 10994736874783047434250) (lf 111063492804676) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51133264076869) (lf 936852084371357756) (lf 51133264076869) (lf 51133264076869)) (lf 3441021) (lf 7379562422871689527354))) (node (node (node (lf 1138699) (lf 136347495825484) (lf 1138699) (lf 1138699)) (node (lf 66524816023605) (lf 4563697672) (lf 66524816023605) (lf 66524816023605)) (lf 6912794663) (lf 136347495825424)) (node (node (lf 14429905047) (lf 1004418175557320724) (lf 14429905047) (lf 14429905047)) (node (lf 1630279) (lf 990868890010189836) (lf 1630279) (lf 1630279)) (lf 2023663) (lf 7084387486198430908456)) (node (node (lf 1581217) (lf 105014769680426) (lf 1581217) (lf 1581217)) (node (lf 8781650092566125265038) (lf 828760194950823986) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3195205) (lf 95665833738286)) (node (node (lf 1071961176664260774) (lf 14966227012) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 999917328870719638) (lf 990906273405468740) (lf 999917328870719638) (lf 999917328870719638)) (lf 837761893560287248) (lf 7896107289032050409536))) (node (node (node (lf 10537246859) (lf 6375637000) (lf 10537246859) (lf 10537246859)) (node (lf 94905178124558541550665770) (lf 103359999082504) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 68727597867123) (lf 900805692213329948)) (node (node (lf 14698111123) (lf 105015977410596) (lf 14698111123) (lf 14698111123)) (node (lf 40136939708425) (lf 81369766592532) (lf 40136939708425) (lf 40136939708425)) (lf 3187075) (lf 900812289551695912)) (node (node (lf 88859811120682653817520134) (lf 105015306780722) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 123709085573321) (lf 846777892800528440) (lf 123709085573321) (lf 123709085573321)) (lf 3342673) (lf 105560632983604)) (node (node (lf 32439284424723) (lf 1004417079669555274) (lf 32439284424723) (lf 32439284424723)) (node (lf 138003542139091) (lf 990902975675990090) (lf 138003542139091) (lf 138003542139091)) (lf 963865983540641808) (lf 963875880890449984)))) (node (node (node (node (lf 1204359) (lf 954873080487510088) (lf 1204359) (lf 1204359)) (node (lf 64325524332597) (lf 1004423677276291154) (lf 64325524332597) (lf 64325524332597)) (lf 123709890977949) (lf 900825483422728208)) (node (node (lf 12013707411) (lf 14966226952) (lf 12013707411) (lf 12013707411)) (node (lf 68723570810909) (lf 7785349128) (lf 68723570810909) (lf 68723570810909)) (lf 140754200477880) (lf 1116978477817331740)) (node (node (lf 121506572181645) (lf 12818645028) (lf 121506572181645) (lf 121506572181645)) (node (lf 58829979639883) (lf 103358656905252) (lf 58829979639883) (lf 58829979639883)) (lf 3227941) (lf 9150566937645734903848)) (node (node (lf 31338833158153) (lf 1004413780195098684) (lf 31338833158153) (lf 31338833158153)) (node (lf 119860996235410) (lf 101162855104568) (lf 119860996235410) (lf 119860996235410)) (lf 3178869) (lf 7822284278442500816950))) (node (node (node (lf 4764803079) (lf 113257214492748) (lf 4764803079) (lf 4764803079)) (node (lf 135802102669479) (lf 120954064461916) (lf 135802102669479) (lf 135802102669479)) (lf 141302345474257) (lf 109959484866576)) (node (node (lf 14295408773) (lf 1004423672578670604) (lf 14295408773) (lf 14295408773)) (node (lf 869299194305118368) (lf 8117414146134136815628) (lf 869299194305118368) (lf 869299194305118368)) (lf 1056863) (lf 927833887449972776)) (node (node (lf 1826971) (lf 105014501244966) (lf 1826971) (lf 1826971)) (node (lf 51132458688525) (lf 114356994572324) (lf 51132458688525) (lf 51132458688525)) (lf 3391803) (lf 7822284274044454305838)) (node (node (lf 12550758539) (lf 122609505796164) (lf 12550758539) (lf 12550758539)) (node (lf 64327403610133) (lf 990895279094595644) (lf 64327403610133) (lf 64327403610133)) (lf 3359103) (lf 9150449853951027707962))) (node (node (node (lf 9597722763) (lf 1008923978100293710) (lf 9597722763) (lf 9597722763)) (node (lf 12953526455) (lf 7784923144) (lf 12953526455) (lf 12953526455)) (lf 13282160193960348811304) (lf 6715371533333206204444)) (node (node (lf 101165808402580) (lf 81370840555540) (lf 101165808402580) (lf 101165808402580)) (node (lf 98531217785703672605851654) (lf 828743699055018004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1958079) (lf 1008908582387138600)) (node (node (lf 319523) (lf 93466273767466) (lf 319523) (lf 319523)) (node (lf 62127843434573) (lf 7674692309255023198258) (lf 62127843434573) (lf 62127843434573)) (lf 3342661) (lf 1116988373153480750)) (node (node (lf 4362461225) (lf 108864469663814) (lf 4362461225) (lf 4362461225)) (node (lf 66526426882133) (lf 990907372917112900) (lf 66526426882133) (lf 66526426882133)) (lf 927833887449874448) (lf 9150485886046581620800))) (node (node (node (lf 5301739535) (lf 122607492284424) (lf 5301739535) (lf 5301739535)) (node (lf 138001394393267) (lf 108856349327368) (lf 138001394393267) (lf 138001394393267)) (lf 68727329169461) (lf 7084387479601361141788)) (node (node (lf 8043618171440365453450) (lf 14965833764) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57729259986953) (lf 945837293393559572) (lf 57729259986953) (lf 57729259986953)) (lf 3318163) (lf 9150485872852442087464)) (node (node (lf 819750800968704134) (lf 891813887665029176) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 15034097870) (lf 945857082321043512) (lf 15034097870) (lf 15034097870)) (lf 3408215) (lf 954873077803057204)) (node (node (lf 102266796662930) (lf 990902975072010314) (lf 102266796662930) (lf 102266796662930)) (node (lf 9224371956933029675210) (lf 114356994768976) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 95665833492496) (lf 1116998268758130752)))) (node (node (node (node (lf 2483101701) (lf 963880279742267464) (lf 2483101701) (lf 2483101701)) (node (lf 33538661720085) (lf 122609640308818) (lf 33538661720085) (lf 33538661720085)) (lf 1008927827197329564) (lf 123158187737104)) (node (node (lf 12013756563) (lf 122604942032908) (lf 12013756563) (lf 12013756563)) (node (lf 12953559197) (lf 909804095509135372) (lf 12953559197) (lf 12953559197)) (lf 17181909176) (lf 7084333443002902364200)) (node (node (lf 8117414157133615939732) (lf 7785406500) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 99740291233317385788735498) (lf 103361072824356) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3162407) (lf 1116985074618597416)) (node (node (lf 7046897705) (lf 103360469073980) (lf 7046897705) (lf 7046897705)) (node (lf 48933972369477) (lf 103359999148092) (lf 48933972369477) (lf 48933972369477)) (lf 3375481) (lf 1008916279908171830))) (node (node (node (lf 11208417415) (lf 1117009263874179148) (lf 11208417415) (lf 11208417415)) (node (lf 9076653869361651925142) (lf 14966227048) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 876647) (lf 136347495530512)) (node (node (lf 1237139) (lf 76973599350796) (lf 1237139) (lf 1237139)) (node (lf 565315) (lf 76971720081420) (lf 565315) (lf 565315)) (lf 2105595) (lf 1116985074618105896)) (node (node (lf 1826959) (lf 105014501474342) (lf 1826959) (lf 1826959)) (node (lf 51132458639373) (lf 120954064437284) (lf 51132458639373) (lf 51132458639373)) (lf 3350935) (lf 9150449847353957941294)) (node (node (lf 1400973) (lf 14965997636) (lf 1400973) (lf 1400973)) (node (lf 14765695186) (lf 108857557303364) (lf 14765695186) (lf 14765695186)) (lf 85765396856848) (lf 1008916280176607290))) (node (node (node (lf 13624270987) (lf 1008926177526235220) (lf 13624270987) (lf 13624270987)) (node (lf 12953526441) (lf 945853783786012680) (lf 12953526441) (lf 12953526441)) (lf 1957999) (lf 1008898685977034780)) (node (node (lf 3959660571) (lf 122605479559188) (lf 3959660571) (lf 3959660571)) (node (lf 118210990497927) (lf 6936777493816350752788) (lf 118210990497927) (lf 118210990497927)) (lf 8658067521) (lf 7379562412976084877352)) (node (node (lf 1315073083908046852) (lf 97862910771250) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 62127843434513) (lf 891810590539431986) (lf 62127843434513) (lf 62127843434513)) (lf 3162443) (lf 864793387331960884)) (node (node (lf 7583834159) (lf 1004423676470984774) (lf 7583834159) (lf 7583834159)) (node (lf 1549287205854937160) (lf 7785349188) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 92366493253648) (lf 9150512907644345892928))) (node (node (node (lf 13892706439) (lf 14965833736) (lf 13892706439) (lf 13892706439)) (node (lf 9224227824150619963546) (lf 120952453627912) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 8121147479) (lf 7379562406379015110684)) (node (node (lf 51131384569869) (lf 111057050353700) (lf 51131384569869) (lf 51131384569869)) (node (lf 57730333745221) (lf 91266444738596) (lf 57730333745221) (lf 57730333745221)) (lf 3326217) (lf 1116985074618302504)) (node (node (lf 100067236438150) (lf 945857083193573432) (lf 100067236438150) (lf 100067236438150)) (node (lf 50033618231379) (lf 101162854940728) (lf 50033618231379) (lf 50033618231379)) (lf 3359067) (lf 109959484866612)) (node (node (lf 102266796662930) (lf 111058459811914) (lf 102266796662930) (lf 102266796662930)) (node (lf 1810525) (lf 120953259130968) (lf 1810525) (lf 1810525)) (lf 116553870114832) (lf 954873077803089992))))) (node (node (node (node (node (lf 155653) (lf 1008919579651063880) (lf 155653) (lf 155653)) (node (lf 33538661834773) (lf 990906273606893648) (lf 33538661834773) (lf 33538661834773)) (lf 51133398229021) (lf 900819985864507408)) (node (node (lf 5435957257) (lf 14965997576) (lf 5435957257) (lf 5435957257)) (node (lf 68723839311931) (lf 108858631045128) (lf 68723839311931) (lf 68723839311931)) (lf 16577650871) (lf 900805694897848348)) (node (node (lf 85837127663781805736230924) (lf 122609640030244) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 57729796874249) (lf 990889780730806308) (lf 57729796874249) (lf 57729796874249)) (lf 3326229) (lf 954855487496159272)) (node (node (lf 3825541159) (lf 101162049855544) (lf 3825541159) (lf 3825541159)) (node (lf 102158438002440724053245970) (lf 936849883469054008) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 3162467) (lf 123159530078260))) (node (node (node (lf 2483200005) (lf 1117015866312949832) (lf 2483200005) (lf 2483200005)) (node (lf 93091568025198314593337364) (lf 14966128728) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 778331) (lf 927851479636181008)) (node (node (lf 10182981059645553156114) (lf 1004411577950584844) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1581247) (lf 828739301813977100) (lf 1581247) (lf 1581247)) (lf 16846119099) (lf 783718701655769128)) (node (node (lf 1319067) (lf 1004403883113906214) (lf 1319067) (lf 1319067)) (node (lf 14631395466) (lf 120952453627940) (lf 14631395466) (lf 14631395466)) (lf 3162419) (lf 95662612316206)) (node (node (lf 1400875) (lf 103361878417468) (lf 1400875) (lf 1400875)) (node (lf 64327135158341) (lf 909830484728037436) (lf 64327135158341) (lf 64327135158341)) (lf 3375485) (lf 100063074943030))) (node (node (node (lf 79791760605864921497911300) (lf 15033303116) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 66524279136309) (lf 91262015537160) (lf 66524279136309) (lf 66524279136309)) (lf 13060808272824844697634) (lf 116556554731536)) (node (node (lf 14429642899) (lf 909808494965243924) (lf 14429642899) (lf 14429642899)) (node (lf 11953832472922519257092) (lf 8117477196528920117260) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 2056439) (lf 819747498674798632)) (node (node (lf 1319069) (lf 93464864260138) (lf 1319069) (lf 1319069)) (node (lf 114912858300615) (lf 7674692304856976687146) (lf 114912858300615) (lf 114912858300615)) (lf 3522881) (lf 123156979875886)) (node (node (lf 96218744414351) (lf 14966128708) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215151126) (lf 990902974870536260) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 783718697226534928) (lf 102262098198586))) (node (node (node (lf 42333143965709) (lf 105012755791880) (lf 42333143965709) (lf 42333143965709)) (node (lf 1531963) (lf 101162049536008) (lf 1531963) (lf 1531963)) (lf 7852679251) (lf 783712105391308828)) (node (node (lf 12550643867) (lf 105015306240036) (lf 12550643867) (lf 12550643867)) (node (lf 1646665) (lf 7674692292762348781588) (lf 1646665) (lf 1646665)) (lf 17248821441) (lf 864783494948585512)) (node (node (lf 88858040197222780681601030) (lf 105015306551346) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12396716465226540220488) (lf 7674692312553558081592) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 3490127) (lf 900825483422728244)) (node (node (lf 7583834129) (lf 108859436556358) (lf 7583834129) (lf 7583834129)) (node (lf 104576584825608357357961242) (lf 108859436630086) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 900815587817930768) (lf 954868682440998976)))) (node (node (node (node (lf 1138821) (lf 1008922878185996360) (lf 1138821) (lf 1138821)) (node (lf 64324987412501) (lf 115461539430482) (lf 64324987412501) (lf 64324987412501)) (lf 68725718556701) (lf 900822184887795728)) (node (node (lf 5570453523) (lf 14966128648) (lf 5570453523) (lf 5570453523)) (node (lf 35738221977629) (lf 114356189265928) (lf 35738221977629) (lf 35738221977629)) (lf 66527500640313) (lf 1008923974744850460)) (node (node (lf 88521223348365) (lf 120959097602084) (lf 88521223348365) (lf 88521223348365)) (node (lf 1704137) (lf 101160975794212) (lf 1704137) (lf 1704137)) (lf 3522845) (lf 963862686750916648)) (node (node (lf 3825541157) (lf 122608163520572) (lf 3825541157) (lf 3825541157)) (node (lf 119861130461395) (lf 945857084602859576) (lf 119861130461395) (lf 119861130461395)) (lf 3309929) (lf 136354475212852))) (node (node (node (lf 9933258885) (lf 1117002667073142856) (lf 9933258885) (lf 9933258885)) (node (lf 101717107957927) (lf 120953259155548) (lf 101717107957927) (lf 101717107957927)) (lf 1827035) (lf 123158724673552)) (node (node (lf 14295408787) (lf 105012756414476) (lf 14295408787) (lf 14295408787)) (node (lf 1581121) (lf 846753700323491852) (lf 1581121) (lf 1581121)) (lf 14020088513050675216444) (lf 864783491727261736)) (node (node (lf 1826977) (lf 1004411579695415334) (lf 1826977) (lf 1826977)) (node (lf 44535388921869) (lf 936859778536783908) (lf 44535388921869) (lf 44535388921869)) (lf 3359031) (lf 837765193303277614)) (node (node (lf 10994736881380117200906) (lf 111057050353732) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 64327672078421) (lf 990895278289256508) (lf 64327672078421) (lf 64327672078421)) (lf 3473789) (lf 7822284280641524072506))) (node (node (node (lf 2885787659) (lf 8322416716) (lf 2885787659) (lf 2885787659)) (node (lf 66524279119913) (lf 108856349065224) (lf 66524279119913) (lf 66524279119913)) (lf 66528037642313) (lf 8322416656)) (node (node (lf 12416376981) (lf 105013293285396) (lf 12416376981) (lf 12416376981)) (node (lf 47834057990151) (lf 76972793987084) (lf 47834057990151) (lf 47834057990151)) (lf 2023647) (lf 7379535391378320605224)) (node (node (lf 1843361) (lf 93464864423978) (lf 1843361) (lf 1843361)) (node (lf 8781650092016033906830) (lf 828760195756130354) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3227973) (lf 954858786031042606)) (node (node (lf 1071961176664260750) (lf 1004413780866187334) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1108007568553951382) (lf 114356189265988) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 864783491727163408) (lf 8043681241621995257920))) (node (node (node (lf 10537246853) (lf 14965571592) (lf 10537246853) (lf 10537246853)) (node (lf 94905178124558541550665754) (lf 990895278289027080) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 68727597867093) (lf 123155771719708)) (node (node (lf 12550627467) (lf 122608163455012) (lf 12550627467) (lf 12550627467)) (node (lf 48933703852103) (lf 81371645640724) (lf 48933703852103) (lf 48933703852103)) (lf 3219847) (lf 7822320299542938452008)) (node (node (lf 100617059377319) (lf 97864320278578) (lf 100617059377319) (lf 100617059377319)) (node (lf 123159329751240) (lf 891813885987291192) (lf 123159329751240) (lf 123159329751240)) (lf 3162451) (lf 1116998268757737524)) (node (node (lf 63225878470707) (lf 111063492919370) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510733439131) (lf 114356189331536) (lf 121510733439131) (lf 121510733439131)) (lf 123156979630096) (lf 9150548936441364922432)))) (node (node (node (node (lf 1204363) (lf 8043744296414825070664) (lf 1204363) (lf 1204363)) (node (lf 31339638464533) (lf 115455701016658) (lf 31339638464533) (lf 31339638464533)) (lf 121510733455517) (lf 105558217064464)) (node (node (lf 14161191059) (lf 666609717040283660) (lf 14161191059) (lf 14161191059)) (node (lf 11658900736126696718364) (lf 7785480200) (lf 11658900736126696718364) (lf 11658900736126696718364)) (lf 140754200477880) (lf 783718697629237288)) (node (node (lf 121508719730837) (lf 6980100132) (lf 121508719730837) (lf 121508719730837)) (node (lf 99739700883462732043010058) (lf 909830483788398628) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3260709) (lf 123156577517608)) (node (node (lf 57728185999397) (lf 945859282216828988) (lf 57728185999397) (lf 57728185999397)) (node (lf 119861130453138) (lf 909830483788464188) (lf 119861130453138) (lf 119861130453138)) (lf 3277173) (lf 7896071254737473241142))) (node (node (node (lf 4765048839) (lf 963886874261880908) (lf 4765048839) (lf 4765048839)) (node (lf 135801968418983) (lf 122610311397468) (lf 135801968418983) (lf 135801968418983)) (lf 1013431976714698912) (lf 113254932774928)) (node (node (lf 954848892909928580) (lf 76972794044428) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9445602264933595545760) (lf 846753703544717324) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1007735) (lf 981877083783725096)) (node (node (lf 1237135) (lf 122606687289382) (lf 1237135) (lf 1237135)) (node (lf 51132727140421) (lf 120952453791780) (lf 51132727140421) (lf 51132727140421)) (lf 3440955) (lf 7896071250339426730030)) (node (node (lf 102816082649227) (lf 115455096930372) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327672045637) (lf 990895279899902012) (lf 64327672045637) (lf 64327672045637)) (lf 3383707) (lf 864793391358541882))) (node (node (node (lf 10403029131) (lf 123159127654478) (lf 10403029131) (lf 10403029131)) (node (lf 12416639145) (lf 828753594659684360) (lf 12416639145) (lf 12416639145)) (lf 13282196222757367775272) (lf 6862945485923151052828)) (node (node (lf 12349259924) (lf 122605479460884) (lf 12349259924) (lf 12349259924)) (node (lf 98531217821732469624815622) (lf 846758097832935444) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 9445859000902036996286) (lf 837761897184313384)) (node (node (lf 352291) (lf 860288695843356722) (lf 352291) (lf 352291)) (node (lf 44535523155985) (lf 8117414167024857743410) (lf 44535523155985) (lf 44535523155985)) (lf 3162439) (lf 95665834033198)) (node (node (lf 3154452497) (lf 108858027212870) (lf 3154452497) (lf 3154452497)) (node (lf 66526426882121) (lf 115456506216516) (lf 66526426882121) (lf 66526426882121)) (lf 954855485616750608) (lf 900825486912454720))) (node (node (node (lf 11745222795) (lf 122608163454984) (lf 11745222795) (lf 11745222795)) (node (lf 7010609527555859234970) (lf 111055641018376) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 13724936103172250681396) (lf 837755300114546716)) (node (node (lf 1286173) (lf 108864469516324) (lf 1286173) (lf 1286173)) (node (lf 48933703852101) (lf 81371645804564) (lf 48933703852101) (lf 48933703852101)) (lf 3350935) (lf 900812292772921384)) (node (node (lf 100067236446375) (lf 1004411580903374904) (lf 100067236446375) (lf 100067236446375)) (node (lf 123159329751240) (lf 101160975892536) (lf 123159329751240) (lf 123159329751240)) (lf 3211609) (lf 963880277192015924)) (node (node (lf 12483739827) (lf 1004423676739420234) (lf 12483739827) (lf 12483739827)) (node (lf 9224371956933029675162) (lf 990907372917162066) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 105557411659792) (lf 105561438683200)))) (node (node (node (node (lf 4630585349) (lf 1008926176720928840) (lf 4630585349) (lf 4630585349)) (node (lf 64325524299813) (lf 120959097602136) (lf 64325524299813) (lf 64325524299813)) (lf 123160135155868) (lf 105560632983568)) (node (node (lf 14161240211) (lf 1004393985764278284) (lf 14161240211) (lf 14161240211)) (node (lf 105565801365660) (lf 936825693676011532) (lf 105565801365660) (lf 105565801365660)) (lf 2056315) (lf 7379481348182792060968)) (node (node (lf 8117414157133615939724) (lf 14966226980) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 120410416439435) (lf 103361878130724) (lf 120410416439435) (lf 120410416439435)) (lf 3326247) (lf 92367299149864)) (node (node (lf 7046766601) (lf 122608163684412) (lf 7046766601) (lf 7046766601)) (node (lf 64327403610195) (lf 990895278289092668) (lf 64327403610195) (lf 64327403610195)) (lf 3449251) (lf 900819988549009462))) (node (node (node (lf 13355901063) (lf 116556554731596) (lf 13355901063) (lf 13355901063)) (node (lf 9076653869361651826838) (lf 76970377445384) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 942183) (lf 8322121744)) (node (node (lf 1237127) (lf 122604942688268) (lf 1237127) (lf 1237127)) (node (lf 581699) (lf 990868890010025996) (lf 581699) (lf 581699)) (lf 2105591) (lf 92367298658344)) (node (node (lf 8191210140627507527822) (lf 91267250511910) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12249052440094493458500) (lf 7785480228) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 3375425) (lf 864786794288775214)) (node (node (lf 1548429) (lf 120952655151172) (lf 1548429) (lf 1548429)) (node (lf 14295908500) (lf 108858631045188) (lf 14295908500) (lf 14295908500)) (lf 837755296490422288) (lf 900822187572265018))) (node (node (node (lf 11476885643) (lf 9150566961834990714964) (lf 11476885643) (lf 11476885643)) (node (lf 136902151184553) (lf 97864319909896) (lf 136902151184553) (lf 136902151184553)) (lf 7584211023) (lf 756690506821730332)) (node (node (lf 6107144219) (lf 105014500835364) (lf 6107144219) (lf 6107144219)) (node (lf 963883583378350214) (lf 801722105317441556) (lf 963883583378350214) (lf 963883583378350214)) (lf 8658034753) (lf 864783492532666408)) (node (node (lf 10773132748219717271556) (lf 122607492431922) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 62127843418185) (lf 936846586813218866) (lf 62127843418185) (lf 62127843418185)) (lf 3244363) (lf 900822184887795764)) (node (node (lf 7583686673) (lf 108864469794886) (lf 7583686673) (lf 7583686673)) (node (lf 1549304248486510676) (lf 120953259130948) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 1116985074618007568) (lf 7896161332227578953792))) (node (node (node (lf 13892968591) (lf 122608834625544) (lf 13892968591) (lf 13892968591)) (node (lf 9224227823600260169882) (lf 6979878920) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 8121147447) (lf 864776897878818844)) (node (node (lf 85835946946058649289785356) (lf 122609103093796) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 48933166948361) (lf 828760191729549348) (lf 48933166948361) (lf 48933166948361)) (lf 3244301) (lf 92367298854952)) (node (node (lf 1384489) (lf 105015709204536) (lf 1384489) (lf 1384489)) (node (lf 47834460741651) (lf 891813887195267128) (lf 47834460741651) (lf 47834460741651)) (lf 3391835) (lf 116553870311476)) (node (node (lf 33538930286643) (lf 122609103437898) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398294605) (lf 120954064437336) (lf 51133398294605) (lf 51133398294605)) (lf 15032811536) (lf 123158724706376))))) (node (node (node (node (node (lf 155655) (lf 927851481917931592) (lf 155655) (lf 155655)) (node (lf 64325524299827) (lf 1004423677142073424) (lf 64325524299827) (lf 64325524299827)) (lf 68725718605853) (lf 100060658843664)) (node (node (lf 1204243) (lf 122610311200776) (lf 1204243) (lf 1204243)) (node (lf 33539064504349) (lf 108859436351496) (lf 33539064504349) (lf 33539064504349)) (lf 66528306077785) (lf 900805695703154716)) (node (node (lf 86322065875085) (lf 12818513956) (lf 86322065875085) (lf 86322065875085)) (node (lf 57730333745161) (lf 97864319909924) (lf 57730333745161) (lf 57730333745161)) (lf 3375389) (lf 9150539916047970631720)) (node (node (lf 2751782921) (lf 105015709433912) (lf 2751782921) (lf 2751782921)) (node (lf 102158438020455122562727954) (lf 936849884542795832) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 3342691) (lf 116555749425204))) (node (node (node (lf 4630683653) (lf 123158725099592) (lf 4630683653) (lf 4630683653)) (node (lf 1499191) (lf 12818743384) (lf 1499191) (lf 1499191)) (lf 778327) (lf 954873077803057168)) (node (node (lf 10182981059645083369476) (lf 909804096918732812) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564859) (lf 7453313345080875483148) (lf 1564859) (lf 1564859)) (lf 14020102025499227619388) (lf 9150368779262130241576)) (node (node (lf 1319063) (lf 1004406082137194534) (lf 1319063) (lf 1319063)) (node (lf 119860593516682) (lf 6979878948) (lf 119860593516682) (lf 119860593516682)) (lf 3227955) (lf 954858784151732270)) (node (node (lf 58827831894059) (lf 122608163913788) (lf 58827831894059) (lf 58827831894059)) (node (lf 46734814781461) (lf 909830486607085628) (lf 46734814781461) (lf 46734814781461)) (lf 3391869) (lf 9150539923744552026166))) (node (node (node (lf 9740205152082650513412) (lf 136354475212876) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 66524816023607) (lf 101158828146696) (lf 66524816023607) (lf 66524816023607)) (lf 7047274567) (lf 117655261069328)) (node (node (lf 12282159239) (lf 1004413777510744084) (lf 12282159239) (lf 12282159239)) (node (lf 11953868501719538221060) (lf 909804097522712588) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 2056431) (lf 9150404808059149271080)) (node (node (lf 12953329821) (lf 1004411579963850794) (lf 12953329821) (lf 12953329821)) (node (lf 131405666967751) (lf 6936804531906789441586) (lf 131405666967751) (lf 131405666967751)) (lf 3547567) (lf 95665028431918)) (node (node (lf 131403384971431) (lf 12818743364) (lf 131403384971431) (lf 131403384971431)) (node (lf 118211661586583) (lf 111057654333508) (lf 118211661586583) (lf 118211661586583)) (lf 92362466721808) (lf 1116994970491748410))) (node (node (node (lf 9887797105876965343236) (lf 122604941836296) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 33539064487979) (lf 103358656905224) (lf 33539064487979) (lf 33539064487979)) (lf 7852679219) (lf 837755296490618908)) (node (node (lf 14698127515) (lf 122607492284452) (lf 14698127515) (lf 14698127515)) (node (lf 48933166964805) (lf 846758101591228436) (lf 48933166964805) (lf 48933166964805)) (lf 141303889002688) (lf 9150449844055423057960)) (node (node (lf 88859811120685952419553314) (lf 105015306682418) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12396576851988690042896) (lf 846777890921480248) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3244369) (lf 954868679756480564)) (node (node (lf 1466419) (lf 122608835002438) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357895706) (lf 8117504252211544850506) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 95662612267024) (lf 8043744292016778559552)))) (node (node (node (node (lf 1204357) (lf 954873079682203720) (lf 1204357) (lf 1204357)) (node (lf 33538930286629) (lf 115455096979538) (lf 33538930286629) (lf 33538930286629)) (lf 68725718491165) (lf 102259682131984)) (node (node (lf 10134659219) (lf 12818743304) (lf 10134659219) (lf 10134659219)) (node (lf 68723839311925) (lf 114356994572296) (lf 68723839311925) (lf 68723839311925)) (lf 113643749955258445950812216) (lf 1008926173768138780)) (node (node (lf 121506840682645) (lf 120952655151140) (lf 121506840682645) (lf 121506840682645)) (node (lf 50033081294923) (lf 101162049536036) (lf 50033081294923) (lf 50033081294923)) (lf 3178789) (lf 1008926174573445160)) (node (node (lf 2751766537) (lf 1004411581171810364) (lf 2751766537) (lf 2751766537)) (node (lf 981902380739747986) (lf 990893079266000952) (lf 981902380739747986) (lf 981902380739747986)) (lf 3285391) (lf 136347495825460))) (node (node (node (lf 1105927) (lf 954876376337989708) (lf 1105927) (lf 1105927)) (node (lf 135802102669491) (lf 122610311299164) (lf 135802102669491) (lf 135802102669491)) (lf 1827031) (lf 109958679560208)) (node (node (lf 10537312389) (lf 76972190007308) (lf 10537312389) (lf 10537312389)) (node (lf 4362575929) (lf 7674692288364302270476) (lf 4362575929) (lf 4362575929)) (lf 14020102025498824769596) (lf 900812289283096616)) (node (node (lf 1269911) (lf 1004413778718703654) (lf 1269911) (lf 1269911)) (node (lf 51132458688581) (lf 990902974870536228) (lf 51132458688581) (lf 51132458688581)) (lf 3424567) (lf 7379562416274619760686)) (node (node (lf 12550791339) (lf 122609103093828) (lf 12550791339) (lf 12550791339)) (node (lf 64327403610181) (lf 103361073053756) (lf 64327403610181) (lf 64327403610181)) (lf 3506557) (lf 7896071256936496496698))) (node (node (node (lf 5033271307) (lf 136347764326476) (lf 5033271307) (lf 5033271307)) (node (lf 66524816023593) (lf 114354578292744) (lf 66524816023593) (lf 66524816023593)) (lf 66528037642281) (lf 6420223628153316507676)) (node (node (lf 12416458901) (lf 122605479329812) (lf 12416458901) (lf 12416458901)) (node (lf 98531217821735768226848834) (lf 990868890815528972) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 2023615) (lf 837761894768394280)) (node (node (lf 15101075617) (lf 93465468461098) (lf 15101075617) (lf 15101075617)) (node (lf 1712209) (lf 846774591044419634) (lf 1712209) (lf 1712209)) (lf 3260741) (lf 963865985285799982)) (node (node (lf 1071961176664227982) (lf 936857580520210502) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108007568553853078) (lf 114356994572356) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 900812289282998288) (lf 1008916280579260480))) (node (node (node (lf 85771370446980) (lf 105014500835336) (lf 85771370446980) (lf 85771370446980)) (node (lf 94905178124558541550600218) (lf 103361072824328) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 68727597867061) (lf 85769423585308)) (node (node (lf 14698111115) (lf 12818350116) (lf 14698111115) (lf 14698111115)) (node (lf 57730333745223) (lf 936830094138802196) (lf 57730333745223) (lf 57730333745223)) (lf 3285391) (lf 1008916278968647720)) (node (node (lf 96218610196615) (lf 122607492825138) (lf 96218610196615) (lf 96218610196615)) (node (lf 123159329751240) (lf 909828284765208632) (lf 123159329751240) (lf 123159329751240)) (lf 3277139) (lf 105561438289972)) (node (node (lf 92487031301390908245950482) (lf 111057050468426) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510733373595) (lf 114356994637904) (lf 121510733373595) (lf 121510733373595)) (lf 95665028186128) (lf 963875881695756352)))) (node (node (node (node (lf 80273610948740) (lf 1008923977697640520) (lf 80273610948740) (lf 80273610948740)) (node (lf 64325255864357) (lf 122609640210514) (lf 64325255864357) (lf 64325255864357)) (lf 123709890928797) (lf 954868679756480528)) (node (node (lf 12013723795) (lf 105012755988492) (lf 12013723795) (lf 12013723795)) (node (lf 12953559227) (lf 846753699786424332) (lf 12953559227) (lf 12953559227)) (lf 16712122552) (lf 6715398561528040243240)) (node (node (lf 6936696433977169445004) (lf 14966128676) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 99740291179273090748661770) (lf 936852081955274788) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3309861) (lf 1117015864165466152)) (node (node (lf 57727112224777) (lf 1004418178241675324) (lf 57727112224777) (lf 57727112224777)) (node (lf 1744981) (lf 936852081955340348) (lf 1744981) (lf 1744981)) (lf 3309941) (lf 900819986133090358))) (node (node (node (lf 11208351879) (lf 981901273039798348) (lf 11208351879) (lf 11208351879)) (node (lf 7010591510958326464662) (lf 12818743400) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1153045214564941984) (lf 15033008144)) (node (node (lf 3691175943) (lf 122604942589964) (lf 3691175943) (lf 3691175943)) (node (lf 1153027620231151776) (lf 909804095509397516) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 1007711) (lf 123156577026088)) (node (node (lf 1564823) (lf 105014501376038) (lf 1564823) (lf 1564823)) (node (lf 44535388872717) (lf 6980042788) (lf 44535388872717) (lf 44535388872717)) (lf 3506491) (lf 1008911881324724270)) (node (node (lf 102266259726474) (lf 122609640030276) (lf 102266259726474) (lf 102266259726474)) (node (lf 64327135043605) (lf 103361878491196) (lf 64327135043605) (lf 64327135043605)) (lf 116553870237748) (lf 900822185156345914))) (node (node (node (lf 13624254603) (lf 1117015866715603022) (lf 13624254603) (lf 13624254603)) (node (lf 136901614297257) (lf 846767993437601800) (lf 136901614297257) (lf 136901614297257)) (lf 13282196226605859799080) (lf 7084306414808068325404)) (node (node (lf 12349341846) (lf 105013293514772) (lf 12349341846) (lf 12349341846)) (node (lf 118211393167559) (lf 936830091722522644) (lf 118211393167559) (lf 118211393167559)) (lf 8658067577) (lf 9150422822457658785832)) (node (node (lf 417827) (lf 1004406082942500914) (lf 417827) (lf 417827)) (node (lf 62127843434569) (lf 846774594265645106) (lf 62127843434569) (lf 62127843434569)) (lf 3293511) (lf 900819985864507444)) (node (node (lf 7583686697) (lf 122608834773062) (lf 7583686697) (lf 7583686697)) (node (lf 66526426865737) (lf 120952453791812) (lf 66526426865737) (lf 66526426865737)) (lf 981877083783626768) (lf 123158187835456))) (node (node (node (lf 13892706443) (lf 12818350088) (lf 13892706443) (lf 13892706443)) (node (lf 9224227824150620029098) (lf 114354578554888) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 13724918087124272185396) (lf 9150422815860589019164)) (node (node (lf 33537050976269) (lf 108858027065380) (lf 33537050976269) (lf 33537050976269)) (node (lf 57729796874309) (lf 828753594659684388) (lf 57729796874309) (lf 57729796874309)) (lf 3211529) (lf 123156577222696)) (node (node (lf 95668787273862) (lf 909828286174543928) (lf 95668787273862) (lf 95668787273862)) (node (lf 15034097864) (lf 990893079265837112) (lf 15034097864) (lf 15034097864)) (lf 3277145) (lf 123158724673588)) (node (node (lf 12215279762) (lf 111057654505546) (lf 12215279762) (lf 12215279762)) (node (lf 9224371956933029609626) (lf 115456506265682) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 109955995041808) (lf 1116998269026631744)))) (node (node (node (node (lf 1409392645) (lf 981894677446475848) (lf 1409392645) (lf 1409392645)) (node (lf 64325524299797) (lf 120952655151192) (lf 64325524299797) (lf 64325524299797)) (lf 121510666338460) (lf 1116998268757737488)) (node (node (lf 14161436819) (lf 828739303625916428) (lf 14161436819) (lf 14161436819)) (node (lf 532543) (lf 990868890009763852) (lf 532543) (lf 532543)) (lf 8389615707) (lf 783718699239850024)) (node (node (lf 270363) (lf 1004396186532397094) (lf 270363) (lf 270363)) (node (lf 14631420107) (lf 108856349327396) (lf 14631420107) (lf 14631420107)) (lf 3162411) (lf 1116985074887098408)) (node (node (lf 12349415590) (lf 103361073111100) (lf 12349415590) (lf 12349415590)) (node (lf 48933972369429) (lf 103361072889916) (lf 48933972369429) (lf 48933972369429)) (lf 3539321) (lf 9150485880549023481910))) (node (node (node (lf 13356032135) (lf 123159664312396) (lf 13356032135) (lf 13356032135)) (node (lf 9076653868811560468630) (lf 909804095508938760) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 843843) (lf 123159127375888)) (node (node (lf 1499287) (lf 105013292859412) (lf 1499287) (lf 1499287)) (node (lf 614467) (lf 76972793823244) (lf 614467) (lf 614467)) (lf 2105583) (lf 7379517376979811090472)) (node (node (lf 2214830097) (lf 122606687518758) (lf 2214830097) (lf 2214830097)) (node (lf 1695823) (lf 801732000922091558) (lf 1695823) (lf 1695823)) (lf 3408193) (lf 7896107279136445759534)) (node (node (lf 12617859212) (lf 122610311200836) (lf 12617859212) (lf 12617859212)) (node (lf 14765695124) (lf 108859436351556) (lf 14765695124) (lf 14765695124)) (lf 864776894657298448) (lf 900822188377571386))) (node (node (node (lf 13624369291) (lf 1117015867118256212) (lf 13624369291) (lf 13624369291)) (node (lf 16711688377) (lf 101159633616904) (lf 16711688377) (lf 16711688377)) (lf 16040714415) (lf 9150341751067296202780)) (node (node (lf 6107389979) (lf 122606686879780) (lf 6107389979) (lf 6107389979)) (node (lf 113263121064070) (lf 6936804515414115024916) (lf 113263121064070) (lf 113263121064070)) (lf 8657969217) (lf 7822284270745919422504)) (node (node (lf 1315079680977813508) (lf 891817741525762098) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 44535388905489) (lf 97864320221234) (lf 44535388905489) (lf 44535388905489)) (lf 3342667) (lf 954865381221548084)) (node (node (lf 4362412049) (lf 108858631249990) (lf 4362412049) (lf 4362412049)) (node (lf 12691900403601495457864) (lf 120954064437316) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 92367298560016) (lf 8043735284817523802176))) (node (node (node (lf 1140957193) (lf 122609640030216) (lf 1140957193) (lf 1140957193)) (node (lf 1548349) (lf 7785185288) (lf 1548349) (lf 1548349)) (lf 7986667575) (lf 9150449837458353291292)) (node (node (lf 85837127663781805736280084) (lf 114355585286180) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729259970569) (lf 846774590507466788) (lf 57729259970569) (lf 57729259970569)) (lf 3293453) (lf 927833889731887144)) (node (node (lf 2751782949) (lf 101161445818424) (lf 2751782949) (lf 2751782949)) (node (lf 50033618214931) (lf 891813888269008952) (lf 50033618214931) (lf 50033618214931)) (lf 3490139) (lf 15033008180)) (node (node (lf 31339638579237) (lf 945870277333106768) (lf 31339638579237) (lf 31339638579237)) (node (lf 68725718605909) (lf 7785480280) (lf 68725718605909) (lf 68725718605909)) (lf 7516618768) (lf 109958679593032))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7896161336625625464904) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140480991253) (lf 114356189388880) (lf 29140480991253) (lf 29140480991253)) (lf 68725718556749) (lf 954863182198259728)) (node (node (lf 3422724115) (lf 12818645000) (lf 3422724115) (lf 3422724115)) (node (lf 68723570860085) (lf 990902974870536200) (lf 68723570860085) (lf 68723570860085)) (lf 66528306077753) (lf 123155771916316)) (node (node (lf 103914386186389) (lf 6376063012) (lf 103914386186389) (lf 103914386186389)) (node (lf 13960290502) (lf 846777889042399268) (lf 13960290502) (lf 13960290502)) (lf 3440925) (lf 954855488301465640)) (node (node (lf 7046766631) (lf 105015977476156) (lf 7046766631) (lf 7046766631)) (node (lf 120410953392339) (lf 936849885348102200) (lf 120410953392339) (lf 120410953392339)) (lf 3178857) (lf 123159664312372))) (node (node (node (lf 4630814725) (lf 1117002666804641864) (lf 4630814725) (lf 4630814725)) (node (lf 93696104730989123407855654) (lf 7785406552) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 778319) (lf 963880277192015888)) (node (node (lf 10182981059645553156100) (lf 936825694683004940) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1564855) (lf 828739303156154380) (lf 1564855) (lf 1564855)) (lf 114852675792889672658288700) (lf 783718702461075496)) (node (node (lf 1319055) (lf 105014501081126) (lf 1319055) (lf 1319055)) (node (lf 44535388921925) (lf 7785185316) (lf 44535388921925) (lf 44535388921925)) (lf 3424565) (lf 95665028235310)) (node (node (lf 10994520702000933650442) (lf 122608834625604) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 64327135158293) (lf 936852083566051388) (lf 64327135158293) (lf 64327135158293)) (lf 3416479) (lf 9150548930943806783542))) (node (node (node (lf 9740205152083120300036) (lf 15033401420) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 35737953542185) (lf 103358119837704) (lf 35737953542185) (lf 35737953542185)) (lf 7047274535) (lf 15033303056)) (node (node (lf 14429642887) (lf 945837291984273428) (lf 14429642887) (lf 14429642887)) (node (lf 11953868503918561476612) (lf 8117504218126684389388) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 2056415) (lf 819747499480105000)) (node (node (lf 15100813469) (lf 936842187357421610) (lf 15100813469) (lf 15100813469)) (node (lf 114912858267791) (lf 828760193877082162) (lf 114912858267791) (lf 114912858267791)) (lf 3178821) (lf 1116988373153185838)) (node (node (lf 855780147877691534) (lf 7785406532) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1108007568553951430) (lf 114355115524164) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 819747494782369808) (lf 7822320312737077985344))) (node (node (node (lf 9887797112474035109892) (lf 12818087944) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 94902964506261946789871642) (lf 936852081955274760) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 7718199347) (lf 864776894657495068)) (node (node (lf 12550627475) (lf 101161445556260) (lf 12550627475) (lf 12550627475)) (node (lf 57729259987013) (lf 945837291111743508) (lf 57729259987013) (lf 57729259987013)) (lf 3162371) (lf 864783495753891880)) (node (node (lf 88859811084653856798556166) (lf 122607492726834) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12396716465226540187664) (lf 846777891995222072) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3293521) (lf 963875879145439284)) (node (node (lf 32439284441139) (lf 936859779543466058) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510733439179) (lf 990902974870650954) (lf 121510733439179) (lf 121510733439179)) (lf 954858784151683088) (lf 1008923977160769600)))) (node (node (node (node (lf 1138823) (lf 9150539933640156676168) (lf 1138823) (lf 1138823)) (node (lf 33538930286613) (lf 122609640079442) (lf 33538930286613) (lf 33538930286613)) (lf 123709890978005) (lf 954865381221548048)) (node (node (lf 10403094675) (lf 7785406472) (lf 10403094675) (lf 10403094675)) (node (lf 68723839311901) (lf 6980042760) (lf 68723839311901) (lf 68723839311901)) (lf 17181909238) (lf 85770229383196)) (node (node (lf 103914386137229) (lf 122610311200804) (lf 103914386137229) (lf 103914386137229)) (node (lf 58829174317131) (lf 101162854842404) (lf 58829174317131) (lf 58829174317131)) (lf 3195173) (lf 981877085260431400)) (node (node (lf 7046766629) (lf 909830485197799484) (lf 7046766629) (lf 7046766629)) (node (lf 117661972979858) (lf 101162049798200) (lf 117661972979858) (lf 117661972979858)) (lf 3482023) (lf 7379562420672666271798))) (node (node (node (lf 2617319431) (lf 123159127375948) (lf 2617319431) (lf 2617319431)) (node (lf 101717107859607) (lf 120959097798748) (lf 101717107859607) (lf 101717107859607)) (lf 1827023) (lf 1117002666804314128)) (node (node (lf 14295474325) (lf 122604942458892) (lf 14295474325) (lf 14295474325)) (node (lf 96718788228421268288241696) (lf 846753701665669132) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1056891) (lf 92364077432872)) (node (node (lf 1269903) (lf 1004418176765280294) (lf 1269903) (lf 1269903)) (node (lf 42336231399437) (lf 114356189265956) (lf 42336231399437) (lf 42336231399437)) (lf 3359035) (lf 864786791067549742)) (node (node (lf 11745452171) (lf 114355585286212) (lf 11745452171) (lf 11745452171)) (node (lf 48933972254741) (lf 103361878360124) (lf 48933972254741) (lf 48933972254741)) (lf 3539325) (lf 864793390553235514))) (node (node (node (lf 5033517067) (lf 9150539936938691559502) (lf 5033517067) (lf 5033517067)) (node (lf 106115288719529) (lf 6979616776) (lf 106115288719529) (lf 106115288719529)) (lf 62129453998121) (lf 756690502795198492)) (node (node (lf 10738647188) (lf 1004423673115541524) (lf 10738647188) (lf 10738647188)) (node (lf 98530627489893313900199942) (lf 801722100888141844) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1958111) (lf 8043618178033072422952)) (node (node (lf 303139) (lf 122606955855914) (lf 303139) (lf 303139)) (node (lf 44535523156041) (lf 7453331380370105925682) (lf 44535523156041) (lf 44535523156041)) (lf 3293509) (lf 123156980170798)) (node (node (lf 8781505959233624260750) (lf 945864779774967878) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106603593) (lf 115454627168324) (lf 48934106603593) (lf 48934106603593)) (lf 92364077334544) (lf 900825486107148352))) (node (node (node (lf 1171471) (lf 122606686879752) (lf 1171471) (lf 1171471)) (node (lf 103916399648939) (lf 103361878130696) (lf 103916399648939) (lf 103916399648939)) (lf 66528305913909) (lf 85770228891676)) (node (node (lf 14698373275) (lf 6375899172) (lf 14698373275) (lf 14698373275)) (node (lf 48933166964745) (lf 945837291514511380) (lf 48933166964745) (lf 48933166964745)) (lf 3293443) (lf 900812291967615016)) (node (node (lf 100617059360903) (lf 101161445654584) (lf 100617059360903) (lf 100617059360903)) (node (lf 14027440328) (lf 936849882932084792) (lf 14027440328) (lf 14027440328)) (lf 3359063) (lf 109956263641140)) (node (node (lf 92487031319405306755432466) (lf 122609103208522) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003542139035) (lf 990906275016179792) (lf 138003542139035) (lf 138003542139035)) (lf 1116988373152940048) (lf 123158188130368)))) (node (node (node (node (lf 872488965) (lf 963880278936961096) (lf 872488965) (lf 872488965)) (node (lf 64325255864341) (lf 115456506323026) (lf 64325255864341) (lf 64325255864341)) (lf 123160135155924) (lf 963875879145439248)) (node (node (lf 14161207443) (lf 76972189581324) (lf 14161207443) (lf 14161207443)) (node (lf 12685107357) (lf 76970377641996) (lf 12685107357) (lf 12685107357)) (lf 140754200477880) (lf 6862972514117985091624)) (node (node (lf 8117288054694580748428) (lf 12818743332) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 99740291233316286277107722) (lf 990895278289027108) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 3326245) (lf 123156577615912)) (node (node (lf 3825541129) (lf 105015977639996) (lf 3825541129) (lf 3825541129)) (node (lf 51133264076883) (lf 945859281344299068) (lf 51133264076883) (lf 51133264076883)) (lf 3252619) (lf 7822320307239519846454))) (node (node (node (lf 13355835527) (lf 123159530078284) (lf 13355835527) (lf 13355835527)) (node (lf 9076653869361651925158) (lf 7785480287) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1153045214564843680) (lf 7516815376)) (node (node (lf 5838921751) (lf 105012756643852) (lf 5838921751) (lf 5838921751)) (node (lf 1153027620231119008) (lf 936825693676273676) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 115457138689183988937637950) (lf 92366493351976)) (node (node (lf 1826967) (lf 122606687420454) (lf 1826967) (lf 1826967)) (node (lf 51132727140365) (lf 7785349156) (lf 51132727140365) (lf 51132727140365)) (lf 3277117) (lf 864786793483468846)) (node (node (lf 1548459) (lf 6376063044) (lf 1548459) (lf 1548459)) (node (lf 121510330785941) (lf 936857579513495620) (lf 121510330785941) (lf 121510330785941)) (lf 756690501989793808) (lf 7822320309438543102010))) (node (node (node (lf 11476787339) (lf 1008923978502946900) (lf 11476787339) (lf 11476787339)) (node (lf 16711622839) (lf 91266444738568) (lf 16711622839) (lf 16711622839)) (lf 7181262891) (lf 7379454319987958022172)) (node (node (lf 12349341844) (lf 81371645861908) (lf 12349341844) (lf 12349341844)) (node (lf 113812943986823) (lf 81371645378580) (lf 113812943986823) (lf 113812943986823)) (lf 8658067569) (lf 837761897989619752)) (node (node (lf 1315079681179164706) (lf 105015306387506) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 44535523123217) (lf 97864320057394) (lf 44535523123217) (lf 44535523123217)) (lf 3342663) (lf 954863182198259764)) (node (node (lf 4362461201) (lf 990900776048754758) (lf 4362461201) (lf 4362461201)) (node (lf 12691900403601495457864) (lf 6980042820) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 123156576927760) (lf 105560633081920))) (node (node (node (lf 11745222791) (lf 6375899144) (lf 11745222791) (lf 11745222791)) (node (lf 9224227824150620029082) (lf 5906137096) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 13724936103172250435636) (lf 837755300919853084)) (node (node (lf 51129237020685) (lf 122608834625572) (lf 51129237020685) (lf 51129237020685)) (node (lf 44535120437257) (lf 846767993437601828) (lf 44535120437257) (lf 44535120437257)) (lf 3293449) (lf 92366493548584)) (node (node (lf 100066833784966) (lf 936849883938816056) (lf 100066833784966) (lf 100066833784966)) (node (lf 1728595) (lf 101162049634360) (lf 1728595) (lf 1728595)) (lf 3342681) (lf 109958679560244)) (node (node (lf 12483715218) (lf 122609103339594) (lf 12483715218) (lf 12483715218)) (node (lf 9224371956382669815962) (lf 990907374527807570) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 5100699664) (lf 927851479636213832)))) (node (node (node (node (lf 2483134469) (lf 9150566955237920948296) (lf 2483134469) (lf 2483134469)) (node (lf 64324987297813) (lf 12818645080) (lf 64324987297813) (lf 64324987297813)) (lf 123160135106716) (lf 105561438289936)) (node (node (lf 1220629) (lf 105012756250636) (lf 1220629) (lf 1220629)) (node (lf 516155) (lf 6936777489418304241676) (lf 516155) (lf 516155)) (lf 8389615675) (lf 7822203205952626606120)) (node (node (lf 221207) (lf 860285396503117862) (lf 221207) (lf 221207)) (node (lf 119860593516682) (lf 111055641018404) (lf 119860593516682) (lf 119860593516682)) (lf 3244331) (lf 837765192095268910)) (node (node (lf 1384614) (lf 122608163815484) (lf 1384614) (lf 1384614)) (node (lf 51132995625029) (lf 103361878196284) (lf 51132995625029) (lf 51132995625029)) (lf 3187075) (lf 954863182198439990))) (node (node (node (lf 40134926016521) (lf 123159932780620) (lf 40134926016521) (lf 40134926016521)) (node (lf 1515577) (lf 76971719622664) (lf 1515577) (lf 1515577)) (lf 843811) (lf 116555749425168)) (node (node (lf 1761431) (lf 122605478903828) (lf 1761431) (lf 1761431)) (node (lf 680003) (lf 7674755338759085572108) (lf 680003) (lf 680003)) (lf 2105567) (lf 819747496258879528)) (node (node (lf 4362346525) (lf 1004406082405629994) (lf 4362346525) (lf 4362346525)) (node (lf 44535523139655) (lf 828753596807315494) (lf 44535523139655) (lf 44535523139655)) (lf 3440961) (lf 1008916279371300910)) (node (node (lf 1433647) (lf 12818645060) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 936859778536783940) (lf 1761367) (lf 1761367)) (lf 900805692213133328) (lf 954865381221695546))) (node (node (node (lf 13624500363) (lf 1008926177660452950) (lf 13624500363) (lf 13624500363)) (node (lf 16711622825) (lf 936849882931986440) (lf 16711622825) (lf 16711622825)) (lf 16040706222) (lf 756690507627036700)) (node (node (lf 10537361555) (lf 105014769303588) (lf 10537361555) (lf 10537361555)) (node (lf 117661167575174) (lf 828743701202665492) (lf 117661167575174) (lf 117661167575174)) (lf 17249018081) (lf 7896071247040891846696)) (node (node (lf 1368103) (lf 1004411580500721714) (lf 1368103) (lf 1368103)) (node (lf 62127843418129) (lf 990889782341763122) (lf 62127843418129) (lf 62127843418129)) (lf 3457357) (lf 102262098051124)) (node (node (lf 7583834153) (lf 122608834904134) (lf 7583834153) (lf 7583834153)) (node (lf 1794139) (lf 7785480260) (lf 1794139) (lf 1794139)) (lf 95661001654288) (lf 954868681635692608))) (node (node (node (lf 44531361882121) (lf 12818513928) (lf 44531361882121) (lf 44531361882121)) (node (lf 35738222026805) (lf 936857579513495560) (lf 35738222026805) (lf 35738222026805)) (lf 16712130775) (lf 864776898684125212)) (node (node (lf 85837127663781805736280076) (lf 122609505796132) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57730333810761) (lf 936846584397053988) (lf 57730333810761) (lf 57730333810761)) (lf 3326221) (lf 927833890537193512)) (node (node (lf 22542605918217) (lf 990893079467360312) (lf 22542605918217) (lf 22542605918217)) (node (lf 102158438020456222141603906) (lf 909828285704781880) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 3318163) (lf 7516815412)) (node (node (lf 64325255864371) (lf 114355585351760) (lf 64325255864371) (lf 64325255864371)) (node (lf 51133398294557) (lf 120954064535644) (lf 51133398294557) (lf 51133398294557)) (lf 136347495333904) (lf 1117002666804346952))))))
set_option maxRecDepth 524288 in
private def p15046 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x109c1a04313857a0c4a18bc2bd062d0ade0a682b6984710a461143cb885a0f2a224c29f089100ce15d803283930aa40e441cf8552073a1a5c42f06950fc621583f0869310bc1a44237854e08da11dc2a7047508f6153823c84f70a9413d4273854a09ca1e6c42d079908d6153823484730a9c11c4b6d80e62db21e3c42d078d0f2621683c885630a8c1584435885210d21fbc42b07ed0fce21583f287eb10ac1fa4433885210ca1d8c25707610f7e21683de98330a9c60c4c358bfe07843c64c33812602341e58586986302fc067452d8b3614b2617c143019d30b607181148b2b11d4162854f0b2930ae0a482b49853052c06a4aef807a0c22574c03d05c12b9e03b807300290b1615c82c487630a9c24080bd04710e9e1d3839b07620eb457343a795de0e9c1d18ae895df2bbc1da8bce8a17036407e43e38a8a142a06ec0dd09420de41f14b47854e02f411a4aeb95d62f641ce8bd2814b0ae401280a5168e0b12612c14b01a109de15282769847052c21a45218a72148260ec0930721306e215842d071509d60d6827483db05540f6473983b61ce260ac4450062162e22980450b1613de2bf84f684f30a9413c4c0981c6046a5f0c4d508da129a0e6c2a903992f0e15181450561069e0a9804b034d0f761e083dc9773054c02581aa971b0c2c184834505c12e265c48bd705e22ee25c4c2fd05d22f8215bc4e3056d2e0e19b833506562f0a1e5c0bf07952dfe091812d019d153e2bf854e89db0224011821f074e13b42804b478aa2140e29c8502967f028407e42b38546138c0a682b295bf138c0a682b4954f1364157410b80d2042c01a801494c310bc21682e081af138c06b47f9809e06a22f0c1af0645148e2cf8522886f07540ef85e081af10a40a6843681a7034c09280d68dd302741c94229854208a219ec33d0a91162600d82c28b0f00dc03d82e08aa708ac5c0451980aa0c7a061c42d0186005406f813a89eb02fc06a44f180aa0c82275c2a3056d13a606d83e4893301541914469817a052412880d48893128406e826a85a702740fa4033889200cc16943c582fe05641dfc0430707143c19ec5a109e902160428b8e82d300a40364085972229841c1833d16fe0af4585814f032a021459f8447005e2dcc17e846909d214640b48225077e056c10f820915be2dd45a343bf85fa143c27584f50b120efa187c00f00d902165308b0b032a0e0c0ac808514c22dcc17e8383067a2dfc15e8b910a2a13c42a782c3058a0cbc1968395076a0e8c1878aa7171a2b7c5c48111078a03540a5841e810b29845b982fd07060cf45bf82bd17220c3c01e84990a2a13c42a782c5072a0ed41d18adf171202141c7449994c22c2c0ca838302b10c3e5308b7305fa2c2c0ca8383067a2dfc15e8b9116f6111423484e9061d11a60a7850d0a8e161c0ad82c508de114a187ca6116f600c4222830916e60bf45858195029e0e141c1833d16fe0af45c885530b0630240d086e90de61bc41878469088512561bb83b8877f05442238189005e059c021838783b611421c2c499097612521c1c01b16e50cf619e82b916e50cf65b983bf06460e145c68b9107060efc53082fd182a151c2748553064230745c1830b06661fe41dc8387067a00b40188c22867b2e441df8a6105fa30542a384e90aa63074185833d0a9213ac27a8c0914c22dec16f803d167e0624022438597220e0c1df8a6105fa30542a384e90ad6154c60d838515be0c8460e8b830616309419a8aa7005204440364c258ff2103c3fd4c1b877e0c8a1c1c3b507660e8c56f8b8d1712024c1c14c15858a0ecc1d18c1b06450efe5308b9100260154553801716e60ae417e8c25182a0b141df8383171930965308055154e005c2a784f10a2a2c2c60fc19502b1305e6068546877f0ce41968c1e87070e541d18c16810b021428a84f10a9e1434274856b05722e440488093168e2e2423283a307060b141df8c24984f053c10d815c984b0b8c1738c2385be2dea610c18f02b1307e5bf8055154d307619e834316f6111401882d098372e341f38b889833120c0648238982f2e241f383908ab315642cf854681ef03dc0334c1585720b0c00d8a608a03087c0ae43df890603241e5438587be0f9c5c482bf08c602241c244ed8a2613b428080a49827049c09281cd099208ea608c429086d3016065813a811f017c190408d811e023409d41cb8552072a28dc42f08ba0d2a085c105021601a409d808d00da0054082810b180913ce279851a8aab15fc2aa4c0f8b3e1562606c4e90aa5163e2a9859f0b0d157e2c7855e8a3b167c28e4c0b817e04ea2b6c4ed0ad9302622282d08a4b114c28fc4eb0b11071e15481c6818f167c28c40c58a4a165c28f40c38186031c00a40c1818a030400a4c07817602e400a42b585460ad25c0c03d02ed2dd604881f496db130425e81af03952d2e5a58b75065e2e025a5c33106722db257dc143153f02f406a4a8181c20394191435b85ce0bf417c8a8082b3053c0ac41ff83f607fc1ad4803953e2a541048ab283ff07fc58d81fd16a907ee401821103f6083458241ff83fe085457e435b86b6200e401820504362bea401cb0f04022d2a1adcb07168a08245b4434f869e0d6c3fd8355105d0d3e421882106ba0d3c31e435b86b60d444014c05807204ea601c1d903c617ba600c0290165) (q (ReplayFast.packedGroup 6 0x6c00b889e892321d4010886288a31114228413582b61dac161404380360b1419e8042821f043c09a419183c6076c398410f821e06444888917190214e424289048323043c49884c1099a06444ed89e1091e24c429c848513a1064615382a90546219c2488a35190213dc0bd817104c200b4443898105d2064227bc02702b614542a78c93058a0eb450f449189821334248848f05ce009c15382a30a7209840bd815b0a2a13dc64a888d090a21fa248c4c1099a124448f853890db121c29c4867937e21d40ca801905e200c4637410f98f6043c64c89c4821f31ec49888b7122223cc47182e710ce006c48b820b040a22f447482a505460a6c0798113021e06dc485889511be0ecc19c82c5187621b245bc93512a6080410388b691ab0e5416248b792ba009c49882a50546278451a89a111aa0b9c446803119160b0c14d8113021e28bc19c88b692bb0a9c154817b02e5254e63d8968926b009c63d8931041208544a9895d12ca0b9c49a817b02b21454287854f0a3e0b142378c86926b0a9c1518934993323b41048956992f30540ad4c9580620112649c2e5143d324663982c2991f0a941548c8d80be06d2645c55109f2011263ec0190412056a4c2c38302b11cbe0f181db0e5d25ee30985e503b218da1c1c383008924e61c181588afb12142be4007800e1452498c2a70552249e01e8178923f247c4938a25090e287a493c48b091228d248fc97b130212144c2408f8686023a150c445054111ce1f3849883f3144c2c18472818b0a94153809d03f100060008003035603140f748db8ed2075c393476185021d8209ac13511b521b602580668cdf044402a806c826b31ec48f8c7d124e04d4436801902f6056c28a854f12620bec16283ad1271199e0888c008ccb199c33282830cdd32262428538990f0b9c2228452990b057423a8c838b06144a49acc8104c104d64368135126931fe089829a826b236c00c8931054631fc1548305032a056c35586930a2a13dc0eb8046825304d409480ce99031304266848e98ff236c63d891f18fb082449c4c7b854a0a9c0f94c79851a14023adcc790ec60a0c3ad4c79850e0a343d44c77850602dc23e81e7048208a42808c758a5614ea639c76b02b1311600a8ae7188903fe031813d01fd31c60a580bf086a12ec1e647b385221eca158c1490561064600c8191042a31be0228c6d8706056a635c0d9093e09aa634c4df06de304215ac2990569319612d8c6498cf14b42994c6589c213aa631cc63033606345864c6394c6063c522409b88f2123204bc09b012e04ea136c6d30e3609b432d4c61854a038c09d434988ba01ec1a44c4b816e312a298c5310a792cfe06d83ff167d178622e85a100f607342f0816d05be0d2a62fc07702de073262ec0ab016200522d3c1bb0b4d313622e8c4c98b7138c21a4c5985322b7a62bc49d095114d629a80fc98ab0a5456f444983ce1122629c09103e1314606483cc989f2b9c0e64c4d80f60732625c47d0451312606a80d30162301a621c24f09d612ec25e8c42988f0f8c07f45358a1214d2622c1af0395163605f858c988305ac0e481c709923102621c16b039a3106099823a82470a540914c3f835a168603d85a0987b019461dc4ff0aa130e628f8548986f0394208811a986b301c06a4c338a12150260ac76b0589302e0a181148247302c0d682b50246049c5534c13898a17fa06fc0df01c20052575c0e315d5302e0d684b9097a09e409785fe95d706b4553c5ff098a09e2136c0d9093e09b23fcc42d18151e362c2853c8f1702b405480148b5f138c2d7476b8a2e154235cc0c1047516be0a485ae8a7314e43c54593817a08e229cc78d0b26138c29c45ff835a072a2c9c78d0b2614e63b581e30bfd0f9626b840d01b6127418684a90a720f922c9c593029a16be12c84ea87c70f8c2d745b3824e04cc06745b181ca0fd229cc5390b59140e28185768b4f050c05781168b4b027c06740d1817a03422d0c45d0395167e2b6854c8b370cbc5904597815e033a2c9cc350d710ade15182b68b1b0b541e64315893a0c522c4c09d03ed16060048011016515fe1548c32821700a4085457d85e230521e2c019078915161d38aea81bb108c06e4275855209d221bc1e1086d140614e8aa689db053c27644e98572162218cc4570ff10c5621184e8859b04a46094023804614020d5c153035506a60a981a885770af418c42a185760b320b2c15102c9059e0a8816682c705440b1429f857a0c52113c2a1044d09a614f826882b7053c0ad4157829e055a0aec14f02b907be0aa81ee855f0a7415742c385720b0a160c2b905810b1e15c82c6859f0aec16742d185760b421bfc2bf06fd0e0615f838087cb108c1f245438a8a150a284c5810a11158e2c085628a7316042be45178a72145a27fc53909fd13e629c84f8800f15fc00345678afe159a27ec57f09f9149e2cd85268b0b169c2d2457b8b4e15ea298c5a70a6112de2d984b68af316cc2bc456f8b6615ba2b0c5b30ac114be2d9852e8a5716cc29545838b1a164a2bac58d0ae914de2c685368acb165c2b2455b8b2e156a27dc59709f515ce2d085728887167c22144e78b3e139a2b5c59f0ad512de2d884b68887160c22144ef8b0a110a003c4ef000d139e273800684cf0a7c133426b853e09aa136c29f04d90f0e21283c28683) (ReplayFast.packedGroup 6 0x126415c843b0872251402781bb131a09940d580010a3a14346134165885a10bc45b4065802e0074216842f00ca111c22288b7003a01942238445053e059442b81b90376131c098827918a608ac495892514c2086c016818f10de055c00c838280cb00740b2885700ca04e449e8181112200640e7c02f130904e61158b7480cb059425f84cb00ca123c42b822b18a610bc2168ae9098e04c40e782790376005c00e88650272228a0e7c8570456314c217842d15d2005c00e826f0372228c0e78139832a00642be88ae80cb059400b801d097e132c247813900c9073e44182d110e504e60dc813880cb226c45788650302121403241398272133c0e7801d085612640dd818f033e0c5c1be821b06f50df649f899b03821214352437b885610bc35785390d661ac4242830d13dd0c5e492893305a3086c64442bf804e325a0b2c8571216005c00e88991236240c2318164844b10b4217831682cb10ac24c88fb1216240c15f84c7026206ec0dc827911c2314c0a98457044a08ac46e8447030e070427784f302c9019600c8064802f225400b42c7888e11141654043805e0f1200bc04310ae005c446801d072a007c19f82c705a2154428b836b803e3082168c2c505f20b42163c01f085210bc07b89c91372063c24281590a1e147c22982e305fe0dac4d84017858e008400b8878858f010c42b837b11e210a421782c7066a0cbc1b6c37113d10b1e19f890311f60e8c02680a5058e0db447f437b808627ec4e4804d065e10a4215841708360e5407982c71876019a1b6c0811879059e223802f0312059a19fc3b711bd0c5e22384450623237457488f685a326e44f78a29141e0e8c07c40438086233c462833111b2007425f842909962334247848510890ae6216842f088e11144968ae91395054617e819508a503de216842f088e1114043c92915d2269a021c043003a27244dc8485099612fc2478429085a10bc43c8017060a021c4948ae90612208a043c9b9060a27242428447010d0196017858a8087132c25f848f00ca0074214842f00420ae44798547181a03dc0a8848505a2220c0c4802f06221a2c021807f06da2802188c0a506150b4600e842d085e24cc5748309059627bc44182d1067e28040aac429085e0db20a8c15102a90b2e216842f12662ba44ea40f7857227ec07b842908560ee450c83e110b10ae61d983a914510546214843b088e111414f82b90766054215cc021085a10ac21786e911be0e54479854d0b0611d415c8ae912be082447b42b99242082446e429f885a10bc49e8ae913c9055619c8021057210b4215829f13f628a41d488f30a8e303c16583170dd225b40aa8443108210a4217831110a90c5e21583b914320f8442d42cb885a10ac220831711c6286214fc429076603dc0a8c3b910b903de216842b11c50196216842b00ca238c5084065892a0192052c429085e0dc2043c02f0312162a032c065002e2212032ca3311be28444f9804d010e26f41d1832f085a10ac2178833106a20b4163837d062201942a34087829e243a032cc0f057a0a7c273802d059629844ec4023812207da00ec01d116a10a42158065145a1f9c51c89c300460e54216842b11a603dc0a886e912ce288c0438911014905461dd802281ef087c48a406593860fe4011889513ee10a419689150efa28e4104896712160ee2011c02318362852011c89513ee10a4215888d145a0f84511839710b1007644a89f7009a28e400e8a2d10ae008c46f8a1501ee270c1d1802101f2151c0328a2281f30cbc16340f791be2854384837b06fa10a421588588047215c44a89f7009a1c241ca83b713862854511832f00420b1c2a3806506fa008a032c42f085a1c241e089df15d224dc0a8889513ee0af4273802f1115007600e894f01ee22544fb8331147201344e183b311e6154427f806701f206dc4cf4023885210ac41f401d9472054c44a89f7003a144401188d300ca03de00f891480cb0cc44988a15122a0f8403240238046245200ec4570662013427d855b062e285449888d3003a03da498c42d08561ba44b388df072a270c48a80210412247e163876b02b9245e214842b0835244617d888a921710b421586e891e70ce4163485f826e04ac06a485187b215ce2b985488e1310a4216842b085e214442f87091079215e09b812b019d1f9e088841a8e130c3444a89f6808f24e4023468b826e10a4216812b085623a41e983d50e12215c42f80cf01aa027c057823f04b21a2c3c387e701b604fc14584db055e150428480fd080620f2474ca2311060bf44dc48e381260e4a46fc42d085622f6049838c916f228c574889a912b10ac217831c911b10a421584168abb128c07782788a43052412e84ea898300f416f423b84a608ea18bc04d06621302032c45700960c5c2ae852109fe145c0d4806503a6056243fc41701ca107a433c0e507ed0b4622282f100620b42190c0bf079107be1a182dd001e0c820aec02702b907b6045820103de07b40ae475d804e05622cec3e71839148e26d82af0a8612320f6c5230a1907ae0f5850d02b507ae063852303d905860878151054a0a9c15487570eba1c940f581608a87150c2ce486384ca070438f41ed82ca10ec0f644f7818e059a0d2c17d02b10036006801300d905860b081a508851336243847489830f8418b44918922))) (q (ReplayFast.packedGroup 6 0x17640eb86e2832306442f346199116214a2e5c75b0f79045e5bf8116861f0c3c30c45c38e421ce20ecc5cb03c607642e145cb8d32076c2e54859815a02a41548ae702760386070878a90a714e438284710e391b9637285db03c61c62420c25315f51ef63e9827f0f791b264518c18814f12e4261848e814702f411e404180fa31b40204003814e000c051414f8f0a1d940f185f8800f053c0bf802f000e056a2dac6550dce0a243644445803611120b0c5b502c11cce3998822905b2f54564832f17cd1cce399880a875f15141d383af07322bc240ac32d157d100e2018858826b009c09a47f395360c9c54c47c58f8a2a523a5c1d103be1d2a367c0db01b21b3a22fc32f0a010d161a2845e8fdf0bf41748be28fd309940f647c596220cbc5894187905a21040c3469f8d3e1b740ec87028f5f05740138c148ed705743b582c2877f05fc1df4189831229b4523818114a906263d78b1903122bda3d7c17f032a2d02399c3d110291a465b78a5f05fa2e121dfc02f00320efc0ad438d812e0e3233ac47b044d09e60d680e3052e09e21c4c49f01b22194254428381d20e22140c28105060a3c33a42818d220a043e242d18a4e0b42300c12d0266018460340538b82014c1488600887b052c1298a9e823f10f408f826a8b831ccc0f185c08c13187c14885f28b7716ec2de82890c1119fe14282870cfd16c620885b08e9f0a4445a474d919e1eba2ddc283051e16ea2a1c35310a5026e23684d50282092463c854301351cee10c8aec832306443ef81d70e95179e30a863f03b2179a399c5c103ae1d4a33dc7330c3d198605e8c28813b02741c846018cf6076c33045c18fe6076c39d45b98b820a3414785b88b83170414586008e731ce42ef472191b6078c0ed87208e7317f40ec85f28e6b1d140eb87d68e6717c40ec864a8c8b0da42a7430f861e23ea30cc6110e6a18b22f4c6450c3217a2322c64503b6075c3f446458e66078c3a646198c2e076432245eb8bd618643f781d70e9d18660f186188bd717ac323473583b2178a396c72d0e6a1fc40eb87508e6b300c39c472d8e5a192230cc1db0e6917ae2f581d90c311cb6601861c861f078c0ed872c8013002418748fb8e82075c3e7445185ce114229ac1e70a6923ce5bd8b8f05ce2dca471c32d06722b12470c1b100c1137626e82ae91bf136c15748d396b60804598475f962a2d441048ba887ef2abc5d1832f17310e261fb83f50712107a331c6630ebd233e46782f9060a2992467cb9d05f629b23d7cbad17320bf4534479d95122f1c17e8bea8ebf1fcc33d82890f5d19de13f828b051a19da347c2490f3919ce26d84dd104d19b646788d307a60f443e340fb827e0a2c45b8c3301f5198e331866d05021d7a331c28b04fe19ca029c05303b20a2c146866280a70a2c146868e80a3014c028813a91ab079c62548d38fa20f3c3f048cf8fd61f241ea87da918b0bf451f48b5893a101406d88b48a0f036423780a105a2141c07d48b7827e0a2c15748b581fa0f8e1f18be090f7102c43d48a38b120f7a29ac4e10512036429a448d89aa11ac246489b829a3192166c24f188605ac166449596520ba459243118622125244cc25302f1222e237846d0e0d2136415881108de1de23c0c84d08de1e0243dc4a710cb0f8c07e485d861a2e8242dc4710a7121060c7817d14ad20b60cd8185031a2be2077c4d508d603ba064c0c904790f0e1a6830a816f02dc1e147e78fce066c0c78a4c8fcf2cbc0c68a8a8b172e242c5470985fa0bc458e4407949a2c8417e8b2e81df101c25640478032011a073c0ef01ce0e420a9c15302b113de27b850c8a03009c648415382a6143208ec13f051e1402081c0db188e315a080c101023a040a252c5a309491ace5748587038d1ac616e8077038d065e36182410d6d060e0cb818314851a2e20782c68b4b03bc13d4597807a05d20c3ca43030e293a2adc0390ab5162e547835b14ed15f65428a9305ce29f2283c5270a0d125e25e84c9092d156e11781768aab0dbc2a7c14b1821148617c8a9082a714740a944ff88ba0dc227dc0970725119e25e84c9091d08ee0b5823a83db119c0f64445875a1112279c01f02b103e601080f889df0a5c57544e78032307a11dc0bd047513861448c6a899f051c61b4319829613d20a9c15306310b0e01382c2892b318c0c58199149d111617d82c488870f9c191443f8906314215ac145056910f623d822887e70a5c1e2c1ad0ab90e0e07283f286fb051c219437b8286165a18bc03702750c460cb8c6285a3079c111407180e20d6422d8340858f053462d42b9804e247a137c4e10a41089610f820b11c9059628c89ee8117155428a402d805a0196216842f062100b607b802d060a0b2a016c29f01ee00641378225005a087c10a816500ca022a137c29f01ee0654000850f0a3e114c24282ca810f10b421780868003111c22280f7026e04ac06a813702561694163830500010596216842f02c908960ca815a8357009c17c8c9682cb257c574892081ef10b4217887b15d221ba045c42d085e25cc5748922805b065463e400180ca215c00b801d085610fc21e8447088a089414f816509320ae4000892b12422984016818f10de006463e850d0a2a153c0dc891d009e139c045892f11be235407b4001803a10b42178ae9037211144af82090856) (q (ReplayFast.packedGroup 6 0x122295c0490cee1d8228cc6ed0e2a0f543804517970e2cc41068ba884d3127c13444a5894a1bda101c2030436069a101c20315ae0814567420384060874582451583aa178a288cadf06e913f614b8c2c896712cc38944f78dde076c34d44ed81d62382273c6530cbe047c32844e18d96047c37944b38bae076c35044a58572078c2e74457894a1da422b85fc894b12942f981e10d5512960ef81e30b890df60ef8614822304441be449183be077431b42b98c260ae436d4483897a072a14cc299178511ce0138c730589117e59a8487166d115e0ee86b688ab1b9422a81e103be187222ac64903ba1fc221cc63f0e0607743ef443783c2078c36e43d78d4a076c2ed433596e20e6c5bc42bd8e6a18da152c74b0e6207543ef42838506106a0e8c43703a20a9215cc1e10fad07460e981d10c350a962f681dd0e6d099e5868485161d032624180c881a305240684265850e079c2248c671895001e0038ae883db094c49341eb8412086c10f8ad8834f069c103821916a9069e572820115b5058609981270162033a094c2590561040e148846d0959031620281028167233c2c5406780ce17740f186e680cf077c0f0861e8093199433b867f0ce1002e0028a25120a03144b18209021e0a941548129001622ac0dc89490376218c4cb400b854a0a8c0b083b31436002c63f8996801705841d18a0b01260e540628963004e0a941548c270a1a145428e84fd034e252464681b513d6002c024832f016603cc03341a7834e043a0b0c0c512c6082401381eb132e309c15c850d065e0ce44f58a1b191e2524132816103da0edc50541eb854a0a8c15c833918fe286a062c0c51416289415282a718a613b446541e981b2099a0e0c3bd08860eea0b1c4b304d5047e143811e809b1a643908780808301042cd8b2a80830cac19a8b1e800f0f7c5c0400587ae23b400281c10372227c003821b1389001e476801f021e05f443a802f0081001647683d7054a0aa421c8941191a06e44d481b5113e0af4026889f003e004c087817d03d2255c100800702b607ac2868005018e058a0f4c2a5054e07c2003c89f054a0aa4100871f021e007c10081e9000e21d221cc8ed054a0aa463d895704ca080438f43d7821e261c0db8941038221d401781850376227c248804b11d9070608781c112810f1e48789bd078e10a4217843907ae0dc45024439910a06a40c6850087af10ac21783270a3227ca1e3c885078e22544f943c7916206344de845f03530bf400e404b809605641e3850d087214740d443c789ee056208fc24303ce127c26a846d023e129208cc2990231047e295852f023d0ed60f384e101420b46168853281bb0ff406e436b824a13aa1b3c47f078d0d962bd8570810703b40414363817e30ba161cc47094d0b06253878d11bd0aee25d83ca81d31fec315835f1041020e074801480ab01544db408180ba0c8a02ac3ab1375013e2138423009e115c15d4025804a020c1608055138223bc16188a1084e11841b580810ac90b0e16181bb13110b0e47789c100aa086c1b1842708c2063c161836686c723bc10d89c100aa0d7c0c781570a1e147c22a8485136d0b06041802500aa23bc1608989043623bc4e0842708c2063c1b182c38a22055a160c8ef1382015416081bb11410b06213836b0a2a159c04083648107009404182c300aa0b04199890d004e287421283ad090a0c4e18982c485830154160854b120d0b0e041802500aa0b0c1eb833507690f5e161802500aa0f5c1c0801b10d10f5e012805501060b0c44b890108e623e419383b5920e0b0621283ad090a0b04189c57307ad0b0e041802500aa009c1c082c30a960c9c1da821b043e0c4c0dd898f08e6264a1dac54b064e009c1c087af075a0ed4456851709cd152e230854a8587015419a8081058513a621384231099020e0418024862722a4189889289cf230c23988c68627139c4524089875a0ecc50e408380aa22241898a2b06660ecc04180888627015400d838114261094189853111a20ed4162854d0aea0f645104313884e108c1f389f5064e13a42a38c0f0626013402788b303722532298c3b71839145e1ca83ad07662874506859d13d9139e1db859c87030e8c162859f06ff108c212846306fd022621383650a620b0202ac055136e0c0443b405585ee0bcc44040258fd2139c02a88d7084610944e38025066a0ccc19388b9146227e42398a1701120e941c0856d0a9a0b12273c4e70cde28da273ca37111e15a428b84e712310a86213842505412136026831280ab01544e347e9909a223a337c427144e0bfc2308362893311fc1e54055884e1094447884d00aa278c01882cf181a151c274833506660c9c45c8a3113f200a433740559232223c426805501060b0a02ac919111e214c49d803d004e0cd41998327117228c44fc802900aa126400a83e7037606e40488a17134625443f4896a8587109c161853106c915961b385118aca14422a5c4270a95214e4268083008521361808a26834f09940e081a68aaf155c28b84e69073137c611405f80be0c8a3dec03d05b91c260a58432892b1ef438484948f7b293c52482e714951ce642687210ee211b4407472188d6216a34cc83b0ef611b441c454b85860d8c298c5650a9509a629882688bcf1f0c0f0860c86370c6c1a543cd88fe0f320ecc1d90d46) (ReplayFast.packedGroup 6 0xc22060c17701be030401941cf8b420dba0d9c407036629241818b2483670bd417b8a4e835316841b841a796d2087c56e415182a22ea20c0c217163505fe030801482cb1cb42f483d3061d055613781d082a3087c571413b854e02f4019413984aa310209bc1a704162b4a09ac1b301d62a9a01cc18d031e2a4a01ac039006a00ca098c3b7117904ae02d80328003000418b410b8002152a07bc00107190296000885880a3000402840978002025a046c0010afd021e000810a80ff0004602406580020232022c00109a500ce000813a805b036424f82c2803b2a1c53983391479006e00084fa802f000418b82dc8003005c00e80a51372280447488831212000418382c9059605fc1df813500fe006c457401d82aa10a4217834f1401006e215842f064e059200bc017112204dc09580cf003604c41e3833f10fa0e6c00e401b826e0dec2104017802e006c01680010a7200cc48d87af139100ce0008429085a00be1e88786805b006c00080650a71007600084290f05006e25f84cb091d005e182801c800300041038151072a005c1fe802d005e240c478886b00360b142a3854d181a15d401983c0805f0ff41ca804510f226d400c808707ba00bc2bb408793920196242801c808b0e5401381370256033c1fe82c50a8e303442f804502720db2022c395004e0b142a8802f89f215ca016c151002e0ff416483950002081c15a896d11ca10144ad823910a2111200bc151072a00040178045005a27244488017053d0116022801c805b00b443c8087003205fc0e7402d872a009c16285490a3e019400b802d0039019607b801d090a0602017c001085a10bc48d88f111ee21ac032801b15d2111417d802f0aa213e41124151826222341e34001800204c41e38429085624240a888cd02261064441839513720cf416581a9002f006400b82c4867b26e41ca888300320ff4162855109f232540ca801c82a328a410f8908808b0be41f04017867a0112000c0011236269410c8a29056a25b446c809102620f1c00e80171176199c1ca89c911220bec0ca847280030ddc0004045803200bc0bf8044800323ac00e80011336262c4398485088a30e40a8437784360ddc47882070c2a21ac222854d0aea154427c82fb00360e8c26383c187820f621bbc2071206286410d8994840f04c41e38377067e081a15ac2b5040a080448d42b583ca0ad42508856898f057c0178225844a0112250c131078e044c210c131122e0f1a15ac2b511d50f0648183c100c90ff61fe888305d226e215ac2b5134a08044b644059122082443843fd85de0b9443c43e193720c1443c436d910621bc43e8033878200ca15ac20904362552112c22510d605f44374225830a063446e4207885610b410386e9044a232211cc9610782257a098c239080a0ff41fc81310b4d08e6214836d056a1f543be84210f8209fc11c842b107e10bc4ca83e1063a2642210c42906da10843a182b50faa075c31a4421898e09e4202423988520db411c87d5056b12fc15a8404847310a41b6890b0c3e1f043be842d107a0a7411c827f0c7e211423c84db084214ec30d82ae884310a4215883f094210bc4178421096e116c421463f921608e41b684290c3e1f043be8847085210ac41f842d107a09941d887a08c3f131c0988277052e101211cc36d026e10a4265823f04721e84120877c8c37050431a46159336242410d8a2887fb0db4214842b107e211c1fe8836880b0db4214842b108e20fc2028686844b286410f8902840f081c46c88bf04122302103c22512da081c48d436d885210bc44a836d065a0ca4214842f06e226c21b6c9ad06660db2249c597087d01e603a807918b9124623f84928893301c067431780760c5a168c2d10891082e58d820b15f90f3603c80148327127c1e64157842a064c2668c8302ad0476147811d0f1a114a0b1c53f0a7614b4297816288cb11942484235851e08d221bc3ab086d0c36200830c8a570aac295420384fa080a0d2c0270349034612880d08c2700944d745f3804a281a2f6c0251405178e01289768ba700944a3459f804a23f22cec025114d166e01289e68af700944fe4545804a2822283c025139912be01289fe895b090c283438985120e22201c409080512ae13f867e894b1684359448184aa12021e6c0d901410dae05f83cc81bb11f406e423797662c5c1048b52846b10142534229846e08d425d836a82c7058c1144453895a12bc25543af904a1a04202881a8303111c0c08452874f20243db8811100e09943cb41eb874e15141d781ea88731d8c3e4878f0f961f4c13287a885d70bac21c82f305ca29fa248c20919090bae21c8a7105d629d221cc2ef06020bec5db4437875a0e6c5e8439787560ea41cb8bd283b30a243b641d183a207621bec439086e0df42e942b98572124425240b788fa02da1bccb4b15510d965ed8abd06622f1206ec0b706ca037205bc379016d142e144850a866b0cd41d6839917150c561978ba4861b0c3418a4573831a3252253c49d09b2129a240c481046d14ce1c285388a5714cc2954571905a15c45e083311571012e00f804a8ae30cb419c8ac0874b02f412b8c2883d72bcc1d28bf4834f07ac0d3456d846205da050c0a108e221ea2b4cbf317aa0e8c5fd451b80f6146a2b3c21b160115965c08c4c8a97050c6304533851e)))) (q (q (ReplayFast.packedGroup 6 0x2c4057801b037a0a6c066830f06160c241b8807905ae0d0c2768c5c819b119c030cae70395006e00d825300ba0d140cf405d815602c405780cd055216840398ae702da01fc0de8c5d00ba13b414d401b815602bc06580cd04c20a9c0de829b02de08ac0c3823d016202bc195830b06120dc41a180ed00f20b5416b8061003508ae130822b067e0efc20d839282df02ac058807315ce05bc09d80eb18b901ce0e38127026601cc1834345924e0c0e184830e85e70d1418442e1898e0bcc17082f9060a29d2170c2f317960bec54540df86d2037a0ecca7d06062f7a024c1d9009214ac1ec41898dda06140c441d98a56076402442098f8a200c1cb832f060208245a7417f85c218f41a8864681db0b5c05580af18ba02c40bf80ed08350e7e03a83cc868b0d14022437b86f6106c1ee83a7019a00ca199cbf1179a0bf45464195866606521cdc473072e11cc25f40a38c02033a005c0a304c10016002800b05f60be44434315821a033a180c31515650bfe1d0875e85e70c0417982ff14f50436086810900650276064809d07bd0cae27b85cc80830104239832a82ff0b5c1a3834302fd08161cc820504010e6624c84a2872f2c445a68209173d0cde0268b1b0a022e7a199c333066e0ce45ca4195832a2c5c2398b9a86530ca41cc428187361264140839707520eac5ef439b89460a045fc8bff075a2f6a1cbcbfd07662f5a194c39707360ecc194439b872e0e7c5ec4205840a0ea41d5839b164d0e3e201838e893312641d483ab173d12665d783b3173110de24c83df04c10e662b4843717ba0e645fb44a397562ecc1d68b9a881319ac204877c87f72f6c566832f17d108de1c783fb08121a32070c0e1023502e65ba81f50172033a04ec09d0aba1622100c201046d101e1dd82d3026d0e8625188d28403101c59c820116bd08161d082050acd0e865ae8201166d0ca61d08bce85e31c943c281db0bf10a26144877c82a30bc40a8428985121e22178c3291662087456a42438afa1fbc5de82f117bd085e1218217049209043d24243842e1e4412187e086672aac55683331561085e29c8765048a1d5a00bc7a704821faa00ac0010066005c03a80148257085c261405780ae04aa261c5390eaa09143b1420b8416130c52082f91475130e17d830515790f1e2dc86090b79061626183c680b30164019406d80a201b2017c1850db21ab412486f0802314e40178782801f004400743b98b9a1b640f186ee849b02640fa401b80360ee2125c30514e1091e01d8308830b091c3e8824b0ec5060e0c2824d0305131e3ce84c7151e0bd453b44c786060bdc5eb400f801e03c401a44ad98322e0210dc21b16c501c603886fe889b041c01a41a7834e2c1a144c35f0bf50a061e086630502113425687b105121fd2261c4c30fa60a4433c44c3851a0a2c34243318eb6172c3bc42818782198c22682808653086c39d415182a22c52170c35f0a8504b61708329025a0cc2201c4030d1112fe10d839b84022d5a101c3ad07362e5a09bc203026d0cae5c98b9506562aaa256c2810cf904b619c8814822b04b408a4099812a02621fac20916910de635e84e10de10cb65a5837907ea0cb455244ab831e11ca198cab706622efa251c20504362bfa249c49309431adc2e281db0d25124e24981d303c21c9a249c5fd03aa177a1facb4b15450b0e479808381062ddc1728b7c81070bb417c8b6a80c3020c1fa806105850d262b28348854b0a9434f44858c6a20bc1ac8842873f0e7c5fa44458b1e321a215cbd50ed62cca1ebc42b07ad10be0ed8694885b10b40ea81e10be110b632581d30ea510ae21581d503c217ba215c75103a619221ebc3d70e310e4e1c983b88853074c0f08744884312942cb4125824a10845918331152d1086196832f1539049654c8b1f06722cb208ac1250229064e1438192876b11c41da40a582860292170c34d05c104d6039813481430a4405043b585120ed2142c2850959040e26a8102822f050c08b42198432086c570441987760ef42098392880f086c1028b02880b0cfc14d43ff8f16302a19bc33706662aaa1fecb15031e2e9a194c2e117ca2b1c1978bc885c30ca417042c189aa0b0210bc21704821a3a1f7c1b104f5026604c803287d31dbc3ff87b51002047c3ca43e18d821c5c35a8715023e1b4200ec33100390ad615a882487bb0fbc20d41d983b21d621ecc4ab0f650f4e02d81b4878f19a43b1828f0ef10f0629585b4874f107c1f483ba864f0e9c3b842e185c22e0c1934185849a29140c28af4849b05f40c6818b14a5091e123824d0a710efe24980c885c32f245c18aba832b2c5c53581951761010602082e1152d0ca619b832906662ad21c7c83f106e0ffc343438d881a1962170c0410fe500ee01d80bf05c10dde348837706060bdc5bb437794ba0bd4531409780ca025c1dd405d80ba020c19242bf842a0afa1b6c07318910c9e1938ac2867f128c2d242b58f721e6415a8774867b09bc378431780020b7a138c0bf1862014462e8c00847b130c138823c860f01dc62e80ce85bb31341b842cb97020c22161c28300290ad608f8822853f190c2fc86410c0e047c3074239812e0e3a112c2d30641087e16a8370842f1e3c12187d0840f081c10b8bb509122eb210bc48709162eba105cacb118a2ae2103cb6916ce12145b240df95d2) (q (ReplayFast.packedGroup 6 0x3e00382e306ea0b82004c1b702fd001e00382510076001c0048c5915be06dc14a85af00b600e40328187029a0a8c00780d680cb1bcc36586bd023e0cf201ccadf052a3164032825d0e7200e2032c5cd0dde1bcc32b86cb0dd6135c09e81928077001c00485af04a22b7c14a8c5915be09f40a684e3047e0974184864518460b245c083f9030e00ec067809f00ca01bc036868b0d9e01cc09e80fd0a0a14242b085ad00e2040c36285350da901c6038871a80e717442ee85d90b9e0f942ea406d80ca01bc30c806d027a01cc22985ad0a12142c08080630d9901ce09e86fb0d8e1c7436b870700c60a12037c4e70cb901b62ee829f0b8e16dc1da85c880cb14e42e2864f0d761aa426a813d0711003e163840f06de168400781788013001c12c8251001206dc03283c3069e1bb42d08173030d0196003825900ca1bb41ba87e680cb001c12c825100ca0b2c0c34065800e0964128825d00120a541f0405195ce071a004c00700120944094805b01d20dd40288b7505fd016e2fa877703c21ab2028c0e906ea05441ba82890fce1ab2004c00704a204a4004812302e6061c005c12909650026003825103e630ac25c84bb05460524094830906162e041b88c4d06860d1c16b858d00160144057800880a308e4433841706520bc402880690f1604da028c0e1022d002e0038c2b09720a8c0a4812904a2019402d800b0196014462e405b800e0a8c1288129029230ac25c80650016317403f805b037901960f98239083e0fc4194817104020bc202fc5f70efe076c391405d8c9a018c34e4029885e1b0a005c187080e1282004c0970831001e005830f00160114004800b000e06dc2d0836f033e05b40368253036e06ec0a580cb00ba2dd421980a5080a1072005c009000e0c24005815303a1006632e80630bb5002e0a5830906160da401d80cf036e09f425282d9014a0a6c005801900e605bc0bb40198076033c252843701260aa404f82c9069a08fc07383910ff20cfc03781e503ea154c12b81c9030e116415c845708aa0df430c82230a52149c2b185a9068203bc37f400b853606dc0dd814b04a6017405c833f083a307415d8c22800f001c0e8819f000e002c2cb83028017001c1298344800f00a4003800b0372061c1dc81c700ee07242338b8d00e60274130400b800e00a4004814b037a06b40ba83090032098405e80cf0046002a00cc4df08ce123c0e6847f0b0d002e130800b019213242c381cc800f00a41548009000e01145778018800f00a4004804502960c2c577830902ee017c1b4856d000e00ec12b8c31011a02940de81c3035a06bc09d8c5d01e20fac140837c8053067c154800902da01940dc85a100320dbc014806d8a9e16cc24140298296032c014811100d900660a5805f00320034138406582da097c129817b055200240a581bd038606b40d7824d01be0fa4032802b089101961988c5d0f16032c0328739008200cc07880cd07da0e6206fc14b06120c2c02f808f18621fe462e878b00ca0124078833707ee0824066814f04060fac1cc40cd86022e7a029c5c300a60f1a055c11b18120f4a02fc0df061501161dc80cd0c5a077c30840118b42017c28d400980220c3c0088009008a0dd405582570691011612f800880831f1c40681e30c4900260208009035e06b41548011036e05d42ad81c5038603b41308c5f04620112076c3310e722ebc5378bb503361462020c009033e05ac0b6817b035e06b400881b9036e0dd40768395035e06b41f4833118ba070402040ed86ea04941f4833107320652008c011099212f426284d101da0c2c27f801186160024008808f0611004600881d105ba0c240088b81045e08c400481c315de06240d782a904ae0116272804518ba0dec1de418985ba00240d783090022154c5778009037206dc09281888023067c18481ed0012067c577801102be043c0dc81b7035e070c62e802b077a2dfc6058c07188a0dec141401184be00240cf830915de07b40bd81b9036e06b40d7816b03e60dc416a812500221e2c08b412590fe0ffc20f4011824a081400884090ae210aa092c7830736049441b418986fa081422b418580d201ac0c4401b8eee1d8c0f185f48013006c004806b00d206140cf818707720c2c184837105ae06260a1878b0891061600d8019001105d60c383b88033057c087806b00d2050c22480a9010d002600d81bb0012067c0c481a90013006c0e581850376002400c817904a605d20e5c30b06122bbc10f8421094a22620b4c13502d106a60cf830b02ff06a40e84171846e0e3a0a9c1ed033d00660df85a106e2028c27883fd162a2d0c5338ba10032054a066c1e103ba1f3a033c6630782019c0f085ba814705fc242401b803606f405180cd04a6097c0cf83450b6616840b681cb02e20d8c5c683710e720d3c3998bec82e313142648b7f053609ec16983cb03d62e3440540a3803600ac0de80cd04a6067c0b8822b061e16cc5bf85a10396131413d829b0286045c209831d014508ae16983ba82e30c2c18481a9124d03b6179830a80370334129819f068a03340cf81bd0036097c12980cb02da029414d85a10352107c5ba830b067e1ce41a783af17dd033606681d080f3057c0b8810f00f103362d080ab03520c2a055c3b906e60d3c3f34079889a160201cc03914a2066c59d401b8156) (ReplayFast.packedGroup 6 0x2dc065800515ce040205bc0150556105457d8385012f1ce40958b90806f050c01b81090236162a01bc58b185e02ec16f4015882a104401b8c59002a0d8c069823f185e02f404b80bb05be162a04bc7c70f921f4c3e5878f016e037423e856f0f521664053848d0fa100560a1803718b2042400a812f02362bec1c28096802b02fc00a807c817f02a4056814301960014573803718b2162c187403798b200da03ec143019602a40568109021a0e7c00082da809304c42d980f6807f050c00a807c806f104401b803f064214c41b1403f828e08fc2088415028619b405383a504be02fc09980f7009210e409b80d7079e1fb430b87e50f261b7c3d68471007e0a1c0f382d1073a296206bc7e30fb61f743d582650f2102fe0a18c2f000a02a4056839f01ad00de0a1801505be02ec01b8004802b02fc0a18c2f015202b4084801480fb02fc03e83c8828f105409783850cd904de3b383cf0ec904be0a184f4824b0a3416040cf819e1dea061c487018500160028314809300140244059800a0162086c0050219005600280148237001418b4035800a00d2000c005000103de00280f6806700140194057800a015c0da4115852e011a02fc00700bd037e0b58c41035e1ae2068c14b189102061b083550c6500e601c8c4e80bf068409786f501be0ae40a484eb0976017c09180810bce049408d811f022a164c01180d0825f037c15b82b881bf0ae406f808100be094409181150236049408f85e6824b18ec0f0884a82371dfc0f085f6822b1e8c0f0860481bf020402f82b904a2048c37d86bf0d9a047c357408181021be431c81e11091020613782b880bf037c08a863708521bdc425805f1086226c15b8adf1092093c14a8080822b04543a481150bca078434e80df00be046c39582950251046e3a1889b056e1d1c127811f0e51045606f81db03aa173c08a82950c1a017c31d811b04b6093c31c811f0c09046e15b8634822b076c0ea85cf0252037a088c13b02ed038e0bd80e303c21452023c1ad04e604bc02340c18182117c585400585520a8c0048005061d043e3e386eb03ba1892085c24103ce0882081c2630b110406155830e80eb01d418d40eb81d60fba07ec35f06a62012078c40f184503be24e82c081db090430140e984be0e12073c3790d59038e316874103a61bba01ec1fd007903861a184f080270f9c2218013072100a601485c681bf25ec39782bc81af050c63440cf907620d43df879f04ca20ca05cc71708021bd2053c0a7185e02ec0a1818509f9029e06680e3052e02e405382768173095c0a180b8819b033c57d82970199033e0a180ad036230d2066c0e316ea09ca063c1eb0776203a03ec38b183a30c2023cc1304e9010e119819c807b2c1401e8b3d16ae2d8452d8447034a143c28f850d018e05f417e8167070e010a01ec047007a2a8403e8a5a807b2d8401e846116b606e400481bb06ea0dbc5aa8007056e16840fd85c2807b2d84582818f16ae1d74287851f08a22d6401e800905be001c0d084ac808f296c5b080cd160a2d840c78046819b0c145ae40c981922a4c2908a7c8193032417d82fd17f903265ef830517b1030e10a81f902b50306133848b09122cea059c38510d90296065811481470dbc21940178a720f3c00b409d8ffa18841ac87f681330d6c17d82e51505007600e8a78812f02142c5812a81270fec4718364811b1f1c3cb8245101d021e1618495042a090a040c7a3023e1f0a03bc6d30d2e076c2e44053887e0892004c0650011003e00380d280130c2c00380090296014a004c00f0012001c188800f000e0adc14a826f08d20f82039c38d0e2d01c60548072801f003c003838480b3020402c832280b7008c5ba80bd0215003e003800f00e20acc03b82b3028607fc02d802301222dd405680e3087a04ec03fcae703a101c60078071178601de0d0845680e7057c087808680e3050c0ff805b004602445ba80ad01c604ec1cf8371014601b202dc07100b601cc0c08ad280e708441078ad680e3069c10c8b0f043a2b42037c1af186901b603685170422085458a400f800e0ac4003800f01a501b628b821b1611003e03281d100ca001c22b81ff0122003c0b481f680cb001c0d0405b8426083410a8ae4801f003c0de8023035a0742007c00703fe06f429c800f040d014e1b4824701a9012604c81f0807305b4622400f809206b40294007800e0b84007803902aa097c007c007001e00e402d83d70926090c236805d885a1a9c38d81db0bb9016e00382e306ea003c01c82430b5e1cb42e1846d00b5003e01c80650b2e003c0c3800705c60dd401c81bb041607441eb8c59052a124c128806f00da017403181db0ded01b62e385c9023e1772032c1530073003c0db800705c6073a015c33303b20bd417b8a92801f00ac0078adf03a2097c01c405b8b8219ea01cc007001e00ac56f805b00721cb4171858b07aa05940c8841518e1016e01581528077168401d402b80560b84003402b800e0b8c0e78007001e0194036805b05c606e40d784cf06de051c1548c4d00f6004401e802b018101b600382e300cf06b40e7405b95be016a032c00f00ca051c00382e305520dbc2d08c4d00f606e40d7816d099e1784061802b815a00aa032c00705c6003c1b78adf0b4206b4024874c80b7019c3a6403b8f7a1ac201cc0530165))) (q (q (ReplayFast.packedGroup 6 0xc7c1b98010806706dc00b8143005706e40554017805602a405780ad0286199c08481130066001402b80a5002d00ce05781130152199c0de402b800e0332011c35d01f9006638e871508aa00042ed865d0e3204f426b853905220064382819318aa1b5200cc4d70e2a000432e85db027a115427180f10df21c4400c80c4803b17d40768610802b001c00a8037062200cc15b80090342007411486ed00460ddc0d9802b024608542494037803a00cc00a82290012008c14a8510802b00cc00481a1003a00542cb84c102461b2200ac311006600240d082b7002a1bb2019c033001206841708044806700cc05880090342011422b837d08aa11bc0644033803a00240d081d100ce008c1d8401d800e06840198007062209bc15b82b100120a540db86ed0d6a007401d8086803b00742494033801201140198b81002900ce02281d1006600ec00a403383a2001c0c18045015a06b40db83c10e9900c60038298805f0274040883106ae18da014c49f07c6142a013c62f104e078c3e8402581721c32010c2150079007e093836c803b00a41eb805d023e01da009c22d0085000e00184b6802304b402f400b856e2082001c0030be6000c012800b0b3a184c00880130b36008400385e308461094243801d0a0e017c018801f0af60f9c18e84af070a0be443082d5103d007e23181570b3d004e19784e90ab203e2001c007004a0044013801f004200bc02f832f000627d44ba898f0332121c108801305f227b2009c2c50b2a152421d8524800700fc00f8027002200940178021000e10940098003133a121c4cc82f90625004e4c1801d12e20d0c18e897d07ce0be41c08978800700fc0088025004e0ab410880330006284c1bf84630ad6164423a84891441000e1088013076e288400188d0806700fc0088025003e001c2118199090e00cc01b8049139e0f9c004838513a60be440f404986fe118c2b58591099900de1a1831d070a00da01fc01f004e0044017805f065e0ce4003800b145625fc4f88199090e00cc4eb808f037900de213884f10aa1a2c3ec402f803e001c012802f11ce260c25582f912f900be00f802700be0cbc19c8025002200dc51589f51226062c01784730a1a15ac1bf8a1307ce0c741a18a2105ca277201bc01f004e017c1978339036e09f400380250022109c0cc8487006600dc47c890d11ea0d0c18e8385109e103c42a40378332121c02f8339004212d409084b1042a00bc0ab84650356143428984410a3a160c23b84a90b4614bc1358bb91295007e0138007004a00444e0896f090e00dc0db88ef1286007c017815708ca1434220846312b214745dc8103136500de008800712de262410880b31381009e008800b004a2284003889d1166066444b8027057d00ce1738445054100c62ce85ed0672184a013c2f91159009600380110016009c309803300be22841ca842512de00944c482ad0062018c004837508620adc4db86170912124430e40318022002c01388ef0022002c013896f072a228401980251312084401785130a6e00c42358532804b017c1fc8025096a12c413e81b711de250c00f818b005e1434607804f13560cec009855f136616ac4e084630952030a019c00b0022009c02a4031855a0a4a017c18b09e5009e04483ad115a0e8c1d6839500be0cbc4f680131419007617382c5182e0a82001c489084a03d41ed85030005002e0dd81b9004a001c00e85d30b3e184c2f1806d02ba062c2868c0f009e166c27885a1004e002c2f54027800e06ec56f8016803b001c00481bb06ea0dbc56f85a1002f06840e84011802e22e40dc89511232151400b88b9138e223c0c680110eba278c28680e1181e013c4fc4017923200744fc888f001215140f78a370486005c4f1401d938e0cbc02f40178aae0a82008c027084e10940c6803105d2056404582ce80030024000400595ce06bc00b400182860014051870900220d0c41c802f0002045c057820b019201342b8809305f20c1400e402f800a20e40088001058e050c0518709068610d425c85b1022e02bc0228841025602b41a38007183a016c18c8c35065a025c19a80eb019d00060a1818500d201ac0008105089100460028011185e045c05d8184802b00542c54011800a31c40a180a3086a12f425c82c7015202b41cf834b005e0e0c194805918e200bc1c180af0196068400882a4805f02b4054839f069602bc0a188bd150201d400bcc070065001620a8411007e001200ac099002a0bbc1768a7a802b092c5dd4005805e00dc0a1800f015202b400a80cb00fa0014175839f06dd005620a802f006e0054155814301aa2bec05d82df01060e1410b83d5002d00be00a82ab005e012412f804480930e14017c049006e00541558411082a0fe40a187390136210405e802f185e001404680a9015a2b9c1e8873d03ae189a04dc2ab0e7204ac04683d11032189c3b9881302820a34077408d8a72207c317882b051a050426c82af0f1a129a024c0150556104420a83f91022201c312880902821274024880f0136023439c81250ee1026e1558841021d012600a84150c4a050440880a7074a1edc3cb8c770ee100de0a184150822012401b80b701a630bc11f80bd0136029c0f58326813702dc01b8143082a1044024801503d6031c40888070c4a026c3b840b7806e00540a180a9015a) (ReplayFast.packedGroup 5 0x18b43cd8037007e007c018811f105100de3168015020200dc0488c530d062b9c2774005802a0aac00d862d008a0404002809115ce00e4264804318a6007c277828b0049010e12a80de800b0aac0228101000a05ac2404005855618b4080801b007e007c018879b03ce001201fc27d04fe011c3dd40058556011412f82ab00361e6c1208b45007e0014341403f855618b400f80f3053500f60f380d905160904155804502f604040df80270ce611ec46f80fb0a7e14ec0b1852d0a5e02d4113804b03d100de155801b0516007c0f9403582d6094c009c23b00262d1a00fc2ab008a078c0a08101035a00ec00f8025006a04e43cd8037103a008c00d82d303ca20a412084d9055e14fc2968c4b06ce205a01bc2ab003e009401a804503c6050408080db003620a426c849d0142010412f8016803f078c0808c3f100a0a5c1f98135064a207402f836f003e217201ac1e30eee19cc1558027020206b401d804503c6092445b853f0a7a14b42c2800718821e6c414824908da08d440e802303ca014c625881680670944129804480631ea40f187ba805f1d8c3c7811f0fa100b6301862f0bea182c08f8630805716bc094826f0056208431581db0e7d00ae14a82cd056900a6225844f0031009634185bf03c619e2011c1ad067d007e011802e801b003432d80010e250036012870b003e006423c800d0e060f442ec813d0d6e11bc38980290dc60a2c1248522803f1c4c00f80290dc60e940cb401f90720fe401486e3001a1c0c35b801f0e35009600687030e26052c01486e30e36102c27a823f0d6e007e238811c802f125c00f85fe801b1c4c00b80010cb600a4371871b051e176437b8063004a1c3c207800d156206dc00486ef03a20d742d0836f158d00962ec86f70dc61c6c14780f301b6074407f85050a5e15e418686fd00f611742d085ff034609b2006c0f3001a1bdc35b85d900c600a4371828f09b204f441c8c23003212f423681d7005a1a8c36983c5035a01840b0802480532b7c27185d9027a09f414a871b0d6e1b4c1378019023e1b0c12880bd184630941fc809f0051005e00b86f6804b0a542ff81d0802f0fe400b82c70056005c1fc802501ca05140028118802f00c400b86e080630004015c07307f200ac16385b70caa078c32d402b80e60fe420685dd058e1b9c0f1871a802f175c0f187128023094415b40058062019405480ad00fe02b40038143002201bc0028071037a01940a18107006a0442008c00500e2005c03280af028600440de8107027601e2008c1b70055001603280ad000a02a402881d0800b005c05480ad0002050c0198005035e04140728009189a)) (q (ReplayFast.packedGroup 4 0x4418c866c802303445b68554801f1ea401787d28017000c0748044800b000c0228035061d000e015800500060044376400384de00ac00280030b9a076c34d812301cd0016001826f01c60784002812300590016019800303c20adc315400380021f3c01586ef04de038c09187bb1052002c4138777023e09443cd400185560114080801b00060014000800f035a00ec09c8603003a18c41468c790a7e15042968509014e097c00b836b004a01043138b3f189618a40f28022801f0014000862d00060aac00d80450202182c13f800f007604e4301801d09ba14fc29688d506d6189a007c0050c16068c0098603001e000609f862b000216fa007c2ab0036001400a8630800b000c0f18005001d00560f3824104fe09a463c40038026000c007401385560114080816b0066004a001c015013e0aac0228101003604ac00f803703c6126c26286030072024401e82ab004e11ec0f1867302020a7445b853f0a76149c001803108b6182c61f8622806f19cc1558027002a027c080801b0256007c0f18603006e07940488c5315ce06b413c81c7004a057c45b8c750ce900de30182ab0256006c0808037007b16fc08a802c806f19cc1558027020204fc45b853f0a4e00c430580230c521d3c3184031851604fc01e810a803f0aac00d80270202) (ReplayFast.packedGroup 2 0x12001c1c2800500060684188800b00320034060800108ae0324014802107e9001600281f5012202540038c250005002e00382b6800b001c330800380120dd417080018002000c3e6800b00060014095800700020c3c0078c3f010a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15046 : (runProg 6 (evenMask 217) (s15046,get4 s15046 0) p15046).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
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
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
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
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h48 h68 h72 h76 h86 h88 h90 h102 h108 h114 h118 h126
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u116 := (R u118 (R u114 (R u113 Z2568 113) 114) 118)
  have u122 := (R u118 (R u114 (R u113 Z2572 113) 114) 118)
  have u98 := (R u118 (R u114 (R u113 Z2573 113) 114) 118)
  have u82 := (R u118 (R u114 (R u113 Z2574 113) 114) 118)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u118 (R u114 (R u86 Z2792 86) 114) 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s15046 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5760 u102 102) u126 126),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1293,(R Z6636 u108 108),Z1293,Z1293⟩,Z2356,(R (R (R Z4825 u72 72) u90 90) u126 126)⟩,⟨⟨(R u24 Z369 24),(R (R Z6011 u68 68) u108 108),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1503,(R (R Z6851 u68 68) u108 108),Z1503,Z1503⟩,(R u127 Z3051 127),(R Z5153 u48 48)⟩,⟨⟨Z696,(R Z6211 u82 82),Z696,Z696⟩,⟨Z1836,(R (R Z7222 u82 82) u108 108),Z1836,Z1836⟩,Z3417,(R Z5294 u48 48)⟩,⟨⟨Z974,(R Z6482 u116 116),Z974,Z974⟩,⟨Z2105,Z7663,Z2105,Z2105⟩,Z3763,(R (R (R Z5558 u90 90) u102 102) u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5783 u48 48) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1309,(R (R Z6679 u108 108) u116 116),Z1309,Z1309⟩,Z2401,(R (R Z4859 u72 72) u102 102)⟩,⟨⟨Z478,(R Z6063 u98 98),Z478,Z478⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6970 u122 122),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u63 Z3140 63),(R Z5218 u48 48)⟩,⟨⟨(R u15 Z734 15),Z6244,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R (R Z1920 u97 97) u102 102) u117 117),(R (R Z7250 u82 82) u98 98),(R (R (R Z1920 u97 97) u102 102) u117 117),(R (R (R Z1920 u97 97) u102 102) u117 117)⟩,Z3525,(R Z5420 u90 90)⟩,⟨⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R Z6530 u122 122),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z2142,Z7705,Z2142,Z2142⟩,Z3868,(R (R Z5621 u48 48) u102 102)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5809 u102 102),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1395,(R (R Z6728 u68 68) u116 116),Z1395,Z1395⟩,(R u49 Z2518 49),(R Z4887 u72 72)⟩,⟨⟨(R u79 Z550 79),Z6120,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1733 u50 50),(R Z7011 u108 108),(R Z1733 u50 50),(R Z1733 u50 50)⟩,(R u127 Z3252 127),(R Z5243 u48 48)⟩,⟨⟨(R u15 Z766 15),(R Z6310 u98 98),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2002,(R Z7350 u116 116),Z2002,Z2002⟩,Z3618,(R Z5470 u120 120)⟩,⟨⟨(R u24 Z1130 24),(R (R Z6559 u98 98) u116 116),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2191,(R (R Z7743 u98 98) u108 108),Z2191,Z2191⟩,(R (R Z4767 u72 72) u126 126),(R (R Z5676 u48 48) u102 102)⟩⟩,⟨⟨⟨Z244,Z5855,Z244,Z244⟩,⟨(R Z1442 u90 90),(R (R Z6824 u68 68) u108 108),(R Z1442 u90 90),(R Z1442 u90 90)⟩,(R u24 Z2878 24),Z5091⟩,⟨⟨(R u79 Z646 79),(R Z6176 u82 82),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1817 u97 97) u115 115),(R Z7117 u122 122),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,(R u127 Z3297 127),(R Z5264 u48 48)⟩,⟨⟨Z935,Z6428,Z935,Z935⟩,⟨Z2049,(R (R Z7631 u116 116) u122 122),Z2049,Z2049⟩,Z3680,(R (R Z5531 u90 90) u126 126)⟩,⟨⟨(R u24 Z1201 24),(R Z6598 u122 122),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2300,(R (R Z7788 u108 108) u116 116),Z2300,Z2300⟩,(R Z4802 u72 72),Z5736⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5769,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1297,(R Z6651 u122 122),Z1297,Z1297⟩,Z2366,(R Z4838 u72 72)⟩,⟨⟨(R u1 Z415 1),(R (R Z6019 u68 68) u116 116),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1510,(R (R Z6864 u68 68) u108 108),Z1510,Z1510⟩,Z3087,(R Z5174 u48 48)⟩,⟨⟨Z704,(R (R Z6216 u82 82) u108 108),Z704,Z704⟩,⟨(R (R (R (R Z1868 u68 68) u98 98) u108 108) u116 116),(R Z7231 u82 82),(R (R (R (R Z1868 u68 68) u98 98) u108 108) u116 116),(R (R (R (R Z1868 u68 68) u98 98) u108 108) u116 116)⟩,Z3456,(R Z5299 u48 48)⟩,⟨⟨Z980,(R Z6495 u98 98),Z980,Z980⟩,⟨Z2116,(R Z7673 u108 108),Z2116,Z2116⟩,Z3794,(R (R (R Z5581 u48 48) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5787 u120 120) u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1364,(R (R Z6688 u108 108) u122 122),Z1364,Z1364⟩,(R u127 (R u79 Z2437 79) 127),(R Z4863 u72 72)⟩,⟨⟨(R u76 Z486 76),Z6079,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6978,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R Z3201 u54 54),(R Z5223 u90 90)⟩,⟨⟨(R u79 Z745 79),(R Z6256 u98 98),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1926,(R (R Z7262 u82 82) u116 116),Z1926,Z1926⟩,Z3569,(R Z5434 u102 102)⟩,⟨⟨(R Z1046 u22 22),(R Z6538 u98 98),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2147,(R Z7717 u122 122),Z2147,Z2147⟩,Z3876,Z5653⟩⟩,⟨⟨⟨Z194,(R (R Z5814 u102 102) u120 120),Z194,Z194⟩,⟨Z1407,(R (R (R Z6754 u68 68) u82 82) u98 98),Z1407,Z1407⟩,(R u49 Z2610 49),(R (R Z4901 u72 72) u120 120)⟩,⟨⟨(R u79 Z557 79),Z6148,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1765,(R Z7027 u108 108),Z1765,Z1765⟩,(R u127 Z3257 127),Z5247⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z6330 u108 108),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2028,(R Z7575 u116 116),Z2028,Z2028⟩,Z3633,(R (R Z5480 u102 102) u126 126)⟩,⟨⟨(R Z1177 u88 88),(R (R Z6568 u98 98) u122 122),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2237 u108 108),(R Z7750 u98 98),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R Z4772 u72 72),Z5711⟩⟩,⟨⟨⟨(R u86 Z281 86),(R (R Z5963 u68 68) u82 82),(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1469,(R (R Z6834 u68 68) u108 108),Z1469,Z1469⟩,Z2966,(R Z5105 u90 90)⟩,⟨⟨(R u79 Z657 79),(R Z6190 u82 82),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1822,(R (R Z7132 u98 98) u108 108),Z1822,Z1822⟩,Z3318,(R Z5268 u102 102)⟩,⟨⟨Z941,(R Z6446 u122 122),Z941,Z941⟩,⟨Z2061,(R Z7642 u122 122),Z2061,Z2061⟩,Z3696,(R (R Z5539 u90 90) u120 120)⟩,⟨⟨Z1247,Z6604,Z1247,Z1247⟩,⟨Z2327,(R Z7812 u116 116),Z2327,Z2327⟩,(R Z4807 u72 72),(R Z5740 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5773 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1301,Z6660,Z1301,Z1301⟩,Z2378,(R Z4849 u72 72)⟩,⟨⟨(R u65 Z440 65),(R (R Z6028 u68 68) u122 122),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1519,(R (R (R Z6877 u68 68) u108 108) u122 122),Z1519,Z1519⟩,(R (R Z3119 u116 116) u122 122),(R Z5192 u126 126)⟩,⟨⟨Z715,(R (R Z6222 u82 82) u116 116),Z715,Z715⟩,⟨Z1885,(R (R Z7238 u82 82) u98 98),Z1885,Z1885⟩,Z3491,Z5305⟩,⟨⟨Z984,Z6504,Z984,Z984⟩,⟨(R (R Z2134 u97 97) u121 121),(R (R Z7681 u108 108) u122 122),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,Z3842,Z5601⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5793 u102 102) u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1376,(R Z6699 u122 122),Z1376,Z1376⟩,Z2494,(R (R Z4867 u72 72) u126 126)⟩,⟨⟨(R u76 Z500 76),Z6088,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1653 u88 88),Z6988,(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u63 Z3235 63),(R Z5227 u90 90)⟩,⟨⟨(R u79 Z750 79),(R Z6274 u108 108),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1933,(R (R Z7277 u82 82) u122 122),Z1933,Z1933⟩,Z3591,Z5457⟩,⟨⟨(R u86 Z1057 86),(R Z6544 u98 98),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2152,(R Z7727 u116 116),Z2152,Z2152⟩,Z3880,Z5661⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5824 u48 48),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u76 Z1426 76),(R (R (R Z6763 u68 68) u82 82) u122 122),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R Z2670 u50 50),Z5060⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z6159 u116 116),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1788,(R Z7041 u82 82),Z1788,Z1788⟩,(R u127 Z3261 127),(R Z5254 u48 48)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6347 u122 122),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2033,Z7581,Z2033,Z2033⟩,Z3641,(R Z5506 u120 120)⟩,⟨⟨(R u24 Z1187 24),(R Z6582 u108 108),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2245,(R Z7755 u98 98),Z2245,Z2245⟩,(R Z4776 u72 72),Z5715⟩⟩,⟨⟨⟨(R u15 Z309 15),(R Z5980 u68 68),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1480,(R (R Z6839 u68 68) u98 98),Z1480,Z1480⟩,Z2984,Z5127⟩,⟨⟨Z669,(R (R Z6196 u82 82) u98 98),Z669,Z669⟩,⟨Z1828,(R Z7162 u122 122),Z1828,Z1828⟩,Z3326,Z5275⟩,⟨⟨(R Z964 u81 81),Z6459,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u120 120),(R Z7646 u98 98),(R (R (R Z2080 u72 72) u102 102) u120 120),(R (R (R Z2080 u72 72) u102 102) u120 120)⟩,Z3718,(R Z5544 u90 90)⟩,⟨⟨(R (R Z1282 u81 81) u90 90),Z6615,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2342,(R (R Z7831 u116 116) u122 122),Z2342,Z2342⟩,(R (R Z4812 u72 72) u126 126),(R Z5750 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5778 u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1305,(R Z6672 u122 122),Z1305,Z1305⟩,(R Z2396 u102 102),(R (R Z4855 u48 48) u72 72)⟩,⟨⟨(R u65 Z449 65),(R Z6036 u82 82),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u86 Z1540 86),(R Z6909 u82 82),(R u86 Z1540 86),(R u86 Z1540 86)⟩,(R (R (R Z3123 u108 108) u116 116) u122 122),Z5211⟩,⟨⟨Z720,(R (R Z6231 u82 82) u122 122),Z720,Z720⟩,⟨Z1897,(R (R Z7245 u82 82) u116 116),Z1897,Z1897⟩,Z3498,(R Z5310 u120 120)⟩,⟨⟨(R u24 Z988 24),(R Z6515 u108 108),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2138,(R (R Z7692 u98 98) u108 108),Z2138,Z2138⟩,Z3858,(R Z5613 u48 48)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5800 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1390,(R (R Z6708 u116 116) u122 122),Z1390,Z1390⟩,(R u49 Z2514 49),(R (R Z4874 u72 72) u102 102)⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z6099 u122 122),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6996 u98 98) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z3248 127),(R Z5233 u90 90)⟩,⟨⟨(R u79 Z755 79),(R Z6290 u122 122),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1942,(R (R Z7289 u82 82) u122 122),Z1942,Z1942⟩,Z3613,Z5462⟩,⟨⟨(R u118 (R u86 Z1112 86) 118),(R (R Z6552 u98 98) u108 108),(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨(R (R (R Z2183 u98 98) u108 108) u122 122),(R (R Z7736 u98 98) u108 108),(R (R (R Z2183 u98 98) u108 108) u122 122),(R (R (R Z2183 u98 98) u108 108) u122 122)⟩,(R (R Z4754 u72 72) u90 90),(R Z5668 u48 48)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5843 u48 48),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u76 Z1437 76),(R Z6812 u68 68),(R u76 Z1437 76),(R u76 Z1437 76)⟩,Z2806,(R Z5069 u48 48)⟩,⟨⟨(R u15 Z621 15),(R Z6168 u122 122),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1800,Z7096,Z1800,Z1800⟩,(R u63 Z3268 63),Z5258⟩,⟨⟨(R (R Z887 u22 22) u50 50),(R Z6411 u98 98),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,⟨Z2040,(R Z7604 u122 122),Z2040,Z2040⟩,Z3661,(R Z5521 u90 90)⟩,⟨⟨(R u24 Z1191 24),Z6588,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R (R Z2264 u12 12) u48 48),(R (R (R Z7762 u98 98) u108 108) u122 122),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,(R (R Z4781 u72 72) u120 120),Z5730⟩⟩,⟨⟨⟨(R u79 Z344 79),(R (R Z5992 u68 68) u98 98),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1497,(R (R Z6844 u68 68) u98 98),Z1497,Z1497⟩,(R u63 Z3024 63),Z5138⟩,⟨⟨Z691,(R Z6203 u82 82),Z691,Z691⟩,⟨Z1832,(R (R Z7185 u82 82) u116 116),Z1832,Z1832⟩,Z3359,(R Z5283 u102 102)⟩,⟨⟨(R (R Z969 u81 81) u115 115),Z6471,(R (R Z969 u81 81) u115 115),(R (R Z969 u81 81) u115 115)⟩,⟨Z2084,(R (R Z7651 u98 98) u122 122),Z2084,Z2084⟩,Z3733,(R (R Z5550 u90 90) u126 126)⟩,⟨⟨(R (R Z1287 u81 81) u121 121),(R Z6627 u122 122),(R (R Z1287 u81 81) u121 121),(R (R Z1287 u81 81) u121 121)⟩,⟨Z2348,(R (R Z7843 u108 108) u116 116),Z2348,Z2348⟩,(R (R Z4819 u72 72) u90 90),(R Z5754 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5764 u48 48),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1294,Z6639,Z1294,Z1294⟩,Z2357,(R Z4828 u72 72)⟩,⟨⟨(R u24 Z372 24),(R (R Z6012 u68 68) u108 108),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1504,(R (R Z6853 u68 68) u116 116),Z1504,Z1504⟩,(R u127 Z3063 127),(R Z5154 u120 120)⟩,⟨⟨Z697,(R Z6212 u82 82),Z697,Z697⟩,⟨Z1837,(R Z7223 u82 82),Z1837,Z1837⟩,Z3420,(R Z5295 u120 120)⟩,⟨⟨(R u24 Z975 24),(R Z6483 u116 116),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2107,(R Z7668 u108 108),Z2107,Z2107⟩,Z3765,(R (R Z5568 u48 48) u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5784 u48 48),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1311,(R (R Z6680 u108 108) u116 116),Z1311,Z1311⟩,(R u63 (R u15 Z2417 15) 63),(R Z4860 u72 72)⟩,⟨⟨(R Z482 u12 12),Z6068,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6972 u98 98),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u127 Z3166 127),(R Z5219 u120 120)⟩,⟨⟨(R u79 Z742 79),Z6248,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R (R Z1922 u97 97) u102 102) u117 117),(R (R Z7253 u82 82) u98 98),(R (R (R Z1922 u97 97) u102 102) u117 117),(R (R (R Z1922 u97 97) u102 102) u117 117)⟩,Z3553,(R (R Z5422 u90 90) u102 102)⟩,⟨⟨Z1023,(R Z6531 u122 122),Z1023,Z1023⟩,⟨Z2144,(R Z7707 u108 108),Z2144,Z2144⟩,Z3873,(R (R Z5622 u102 102) u120 120)⟩⟩,⟨⟨⟨Z164,(R (R (R Z5811 u48 48) u102 102) u120 120),Z164,Z164⟩,⟨Z1398,(R (R Z6748 u68 68) u82 82),Z1398,Z1398⟩,(R (R u49 Z2524 49) u50 50),(R (R Z4888 u72 72) u126 126)⟩,⟨⟨(R u79 Z551 79),Z6139,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1735 u50 50),Z7012,(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R u127 Z3253 127),(R Z5244 u120 120)⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z6311 u98 98),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2004,Z7437,Z2004,Z2004⟩,Z3619,(R (R Z5477 u48 48) u102 102)⟩,⟨⟨Z1167,(R (R Z6560 u98 98) u116 116),Z1167,Z1167⟩,⟨Z2212,(R Z7744 u98 98),Z2212,Z2212⟩,(R Z4769 u72 72),(R (R Z5677 u102 102) u120 120)⟩⟩,⟨⟨⟨Z262,(R Z5954 u68 68),Z262,Z262⟩,⟨Z1447,(R (R Z6826 u68 68) u116 116),Z1447,Z1447⟩,(R u49 Z2920 49),(R Z5101 u126 126)⟩,⟨⟨(R u79 Z647 79),(R Z6182 u82 82),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1818,Z7121,Z1818,Z1818⟩,(R u127 Z3300 127),(R Z5265 u120 120)⟩,⟨⟨Z938,(R Z6430 u108 108),Z938,Z938⟩,⟨(R Z2051 u48 48),Z7636,(R Z2051 u48 48),(R Z2051 u48 48)⟩,Z3686,(R Z5532 u90 90)⟩,⟨⟨(R u24 Z1202 24),(R Z6599 u122 122),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2318,(R (R Z7795 u116 116) u122 122),Z2318,Z2318⟩,(R Z4803 u72 72),(R Z5737 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5770 u48 48),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1298,(R Z6654 u108 108),Z1298,Z1298⟩,Z2367,(R Z4839 u72 72)⟩,⟨⟨(R u1 Z426 1),(R (R Z6020 u68 68) u116 116),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1512,(R (R Z6866 u68 68) u116 116),Z1512,Z1512⟩,Z3091,(R Z5179 u48 48)⟩,⟨⟨Z708,(R Z6218 u82 82),Z708,Z708⟩,⟨(R (R (R (R Z1870 u68 68) u98 98) u108 108) u116 116),(R (R Z7233 u82 82) u108 108),(R (R (R (R Z1870 u68 68) u98 98) u108 108) u116 116),(R (R (R (R Z1870 u68 68) u98 98) u108 108) u116 116)⟩,Z3458,(R Z5300 u120 120)⟩,⟨⟨(R u24 Z981 24),(R Z6496 u98 98),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z7677 u122 122),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,Z3799,(R (R Z5582 u48 48) u90 90)⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u82 82) u98 98),(R Z5788 u126 126),(R (R (R Z87 u68 68) u82 82) u98 98),(R (R (R Z87 u68 68) u82 82) u98 98)⟩,⟨Z1369,(R Z6691 u116 116),Z1369,Z1369⟩,(R u127 (R u79 Z2443 79) 127),(R (R Z4864 u48 48) u72 72)⟩,⟨⟨(R u76 Z489 76),(R Z6082 u108 108),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1606,(R Z6982 u98 98),Z1606,Z1606⟩,(R Z3202 u54 54),(R Z5224 u90 90)⟩,⟨⟨(R u79 Z746 79),Z6260,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1928,(R Z7265 u82 82),Z1928,Z1928⟩,Z3572,(R Z5445 u102 102)⟩,⟨⟨(R Z1048 u22 22),(R Z6539 u98 98),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2148,(R Z7723 u108 108),Z2148,Z2148⟩,Z3877,Z5656⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5815 u102 102) u120 120) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1409,(R (R Z6755 u68 68) u82 82),Z1409,Z1409⟩,Z2664,(R (R (R Z4902 u72 72) u120 120) u126 126)⟩,⟨⟨(R u76 Z594 76),(R Z6150 u108 108),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1783,(R (R Z7028 u108 108) u116 116),Z1783,Z1783⟩,(R u127 Z3258 127),Z5248⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z6331 u108 108),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z2029,(R Z7577 u122 122),Z2029,Z2029⟩,Z3635,(R Z5491 u120 120)⟩,⟨⟨(R Z1179 u88 88),Z6572,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2238 u108 108),(R (R Z7751 u98 98) u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R Z4773 u72 72),Z5712⟩⟩,⟨⟨⟨(R u86 Z290 86),(R (R Z5964 u68 68) u82 82),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1470,(R Z6835 u68 68),Z1470,Z1470⟩,Z2977,(R (R Z5111 u48 48) u90 90)⟩,⟨⟨(R u79 Z658 79),(R Z6192 u82 82),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1823,(R (R Z7136 u98 98) u122 122),Z1823,Z1823⟩,Z3320,Z5270⟩,⟨⟨Z948,(R Z6447 u122 122),Z948,Z948⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z7643 u98 98),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,Z3697,(R Z5540 u90 90)⟩,⟨⟨Z1248,(R Z6610 u108 108),Z1248,Z1248⟩,⟨Z2328,(R (R Z7824 u108 108) u116 116),Z2328,Z2328⟩,(R (R Z4809 u48 48) u72 72),Z5741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5774,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1302,(R Z6663 u116 116),Z1302,Z1302⟩,Z2381,(R (R Z4850 u72 72) u102 102)⟩,⟨⟨(R u65 Z441 65),Z6031,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1526 u22 22),(R (R (R Z6882 u68 68) u116 116) u122 122),(R Z1526 u22 22),(R Z1526 u22 22)⟩,(R (R Z3120 u108 108) u122 122),(R Z5208 u90 90)⟩,⟨⟨Z716,(R (R Z6223 u82 82) u116 116),Z716,Z716⟩,⟨Z1893,(R Z7240 u82 82),Z1893,Z1893⟩,Z3493,(R (R Z5307 u48 48) u120 120)⟩,⟨⟨Z985,Z6511,Z985,Z985⟩,⟨(R (R Z2135 u97 97) u121 121),(R Z7689 u98 98),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,Z3847,Z5602⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5796 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1382,(R Z6700 u122 122),Z1382,Z1382⟩,(R Z2502 u108 108),(R (R Z4868 u72 72) u102 102)⟩,⟨⟨(R Z510 u90 90),(R Z6091 u116 116),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1655,(R Z6991 u122 122),Z1655,Z1655⟩,(R u63 Z3237 63),(R Z5230 u90 90)⟩,⟨⟨(R u79 Z751 79),(R Z6276 u108 108),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1935,(R (R Z7283 u82 82) u108 108),Z1935,Z1935⟩,Z3593,Z5458⟩,⟨⟨Z1063,(R Z6547 u98 98),Z1063,Z1063⟩,⟨Z2153,(R Z7729 u122 122),Z2153,Z2153⟩,Z3881,(R Z5662 u126 126)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z5832 u48 48) u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u76 Z1428 76),(R Z6767 u68 68),(R u76 Z1428 76),(R u76 Z1428 76)⟩,(R Z2671 u50 50),Z5061⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R Z6160 u116 116),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1789,(R Z7042 u82 82),Z1789,Z1789⟩,(R u127 Z3263 127),(R Z5255 u120 120)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z6402,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2034,Z7584,Z2034,Z2034⟩,Z3642,(R (R Z5507 u120 120) u126 126)⟩,⟨⟨(R u24 Z1188 24),(R Z6583 u108 108),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2250,(R (R Z7758 u98 98) u122 122),Z2250,Z2250⟩,(R Z4777 u72 72),(R Z5716 u126 126)⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z5988 u68 68),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1494,(R (R Z6840 u68 68) u98 98),Z1494,Z1494⟩,(R Z2987 u50 50),(R Z5135 u120 120)⟩,⟨⟨Z671,(R Z6198 u82 82),Z671,Z671⟩,⟨Z1829,(R (R Z7166 u108 108) u122 122),Z1829,Z1829⟩,Z3328,(R Z5276 u126 126)⟩,⟨⟨(R (R Z965 u81 81) u115 115),Z6460,(R (R Z965 u81 81) u115 115),(R (R Z965 u81 81) u115 115)⟩,⟨(R (R Z2081 u72 72) u120 120),(R (R Z7647 u98 98) u108 108),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,Z3726,(R Z5545 u90 90)⟩,⟨⟨(R (R (R Z1283 u81 81) u90 90) u121 121),Z6616,(R (R (R Z1283 u81 81) u90 90) u121 121),(R (R (R Z1283 u81 81) u90 90) u121 121)⟩,⟨Z2344,(R Z7833 u108 108),Z2344,Z2344⟩,(R (R Z4815 u72 72) u90 90),(R (R Z5751 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z5779 u48 48),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1306,(R Z6674 u108 108),Z1306,Z1306⟩,(R (R Z2398 u102 102) u126 126),(R (R Z4856 u72 72) u120 120)⟩,⟨⟨(R u65 Z450 65),Z6040,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1549 u90 90) u126 126),(R Z6910 u82 82),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,Z3124,Z5212⟩,⟨⟨Z721,(R (R Z6232 u82 82) u122 122),Z721,Z721⟩,⟨Z1912,(R (R Z7247 u82 82) u122 122),Z1912,Z1912⟩,Z3506,(R (R Z5311 u120 120) u126 126)⟩,⟨⟨(R u24 Z989 24),(R Z6516 u108 108),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2139,(R Z7693 u98 98),Z2139,Z2139⟩,Z3861,(R Z5614 u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5801 u102 102) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1392,(R (R Z6721 u68 68) u98 98),Z1392,Z1392⟩,(R u49 Z2515 49),(R (R (R Z4875 u72 72) u102 102) u126 126)⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z6100 u122 122),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6997 u98 98),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z3249 127),(R (R Z5234 u90 90) u126 126)⟩,⟨⟨(R u79 Z757 79),(R Z6291 u122 122),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1945 u54 54),(R (R (R Z7291 u82 82) u116 116) u122 122),(R Z1945 u54 54),(R Z1945 u54 54)⟩,Z3614,(R Z5463 u126 126)⟩,⟨⟨(R u118 (R u86 Z1122 86) 118),(R Z6555 u98 98),(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨(R (R (R Z2186 u98 98) u108 108) u122 122),(R (R Z7738 u98 98) u116 116),(R (R (R Z2186 u98 98) u108 108) u122 122),(R (R (R Z2186 u98 98) u108 108) u122 122)⟩,(R Z4756 u72 72),(R Z5669 u120 120)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5845,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1438,(R (R Z6817 u68 68) u122 122),Z1438,Z1438⟩,(R u63 Z2814 63),(R Z5070 u120 120)⟩,⟨⟨(R u15 Z622 15),(R Z6170 u82 82),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1813 u97 97),(R Z7106 u122 122),(R Z1813 u97 97),(R Z1813 u97 97)⟩,(R u63 Z3271 63),(R Z5259 u102 102)⟩,⟨⟨(R Z888 u50 50),(R Z6412 u98 98),(R Z888 u50 50),(R Z888 u50 50)⟩,⟨Z2042,(R Z7617 u122 122),Z2042,Z2042⟩,Z3665,(R Z5522 u90 90)⟩,⟨⟨(R u24 Z1192 24),(R Z6590 u116 116),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R (R Z2265 u12 12) u48 48),(R (R Z7763 u98 98) u116 116),(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,(R Z4782 u72 72),Z5732⟩⟩,⟨⟨⟨(R u79 Z346 79),(R Z5996 u68 68),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1499,(R (R (R Z6845 u68 68) u98 98) u116 116),Z1499,Z1499⟩,(R u63 Z3025 63),(R Z5145 u120 120)⟩,⟨⟨Z692,(R Z6204 u82 82),Z692,Z692⟩,⟨Z1833,(R Z7215 u82 82),Z1833,Z1833⟩,Z3375,(R (R Z5284 u102 102) u126 126)⟩,⟨⟨Z970,(R Z6474 u108 108),Z970,Z970⟩,⟨Z2087,(R Z7655 u108 108),Z2087,Z2087⟩,Z3735,(R (R Z5552 u90 90) u102 102)⟩,⟨⟨Z1289,(R Z6628 u122 122),Z1289,Z1289⟩,⟨Z2353,(R (R Z7845 u108 108) u122 122),Z2353,Z2353⟩,(R (R (R Z4822 u48 48) u72 72) u90 90),(R (R Z5757 u48 48) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5765 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1295,Z6640,Z1295,Z1295⟩,Z2358,(R (R Z4829 u72 72) u102 102)⟩,⟨⟨Z406,(R Z6016 u68 68),Z406,Z406⟩,⟨Z1506,(R (R Z6855 u68 68) u122 122),Z1506,Z1506⟩,Z3085,(R Z5156 u126 126)⟩,⟨⟨Z702,(R (R Z6214 u82 82) u108 108),Z702,Z702⟩,⟨Z1838,(R (R Z7226 u82 82) u122 122),Z1838,Z1838⟩,Z3451,Z5296⟩,⟨⟨(R u24 Z976 24),(R Z6490 u122 122),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2108,(R Z7670 u116 116),Z2108,Z2108⟩,Z3774,(R (R Z5569 u90 90) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5785 u48 48) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1341,(R (R Z6686 u108 108) u122 122),Z1341,Z1341⟩,(R u63 (R u15 Z2420 15) 63),(R Z4861 u72 72)⟩,⟨⟨(R Z483 u12 12),Z6071,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6974,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R Z3199 u54 54),Z5220⟩,⟨⟨(R u79 Z743 79),Z6252,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R (R Z7254 u82 82) u98 98) u116 116),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,Z3557,(R Z5424 u90 90)⟩,⟨⟨Z1038,(R Z6532 u122 122),Z1038,Z1038⟩,⟨Z2145,(R Z7711 u122 122),Z2145,Z2145⟩,Z3874,Z5636⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z5812 u48 48) u102 102),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1401,(R (R Z6752 u68 68) u82 82),Z1401,Z1401⟩,(R u49 Z2597 49),(R (R Z4891 u72 72) u120 120)⟩,⟨⟨(R u79 Z555 79),Z6140,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1736 u50 50),(R Z7013 u116 116),(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R u127 Z3254 127),Z5245⟩,⟨⟨(R u79 Z787 79),Z6316,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2009,Z7567,Z2009,Z2009⟩,Z3620,(R (R Z5478 u102 102) u120 120)⟩,⟨⟨Z1168,(R (R Z6566 u98 98) u122 122),Z1168,Z1168⟩,⟨Z2230,(R (R Z7745 u98 98) u116 116),Z2230,Z2230⟩,(R (R Z4770 u72 72) u90 90),(R Z5707 u126 126)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z5956 u68 68),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1452,(R (R Z6829 u68 68) u98 98),Z1452,Z1452⟩,(R u49 Z2921 49),(R Z5103 u90 90)⟩,⟨⟨(R u79 Z648 79),(R Z6184 u82 82),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1820,(R Z7127 u122 122),Z1820,Z1820⟩,(R (R Z3316 u120 120) u126 126),Z5266⟩,⟨⟨Z939,(R Z6438 u116 116),Z939,Z939⟩,⟨(R Z2052 u48 48),(R Z7638 u108 108),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3691,(R Z5535 u90 90)⟩,⟨⟨Z1235,(R Z6600 u122 122),Z1235,Z1235⟩,⟨Z2319,Z7799,Z2319,Z2319⟩,(R (R Z4804 u72 72) u102 102),Z5738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5771 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1299,(R Z6655 u108 108),Z1299,Z1299⟩,Z2368,(R (R Z4840 u72 72) u102 102)⟩,⟨⟨(R u65 Z434 65),(R (R Z6026 u68 68) u122 122),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1513,(R (R Z6868 u68 68) u122 122),Z1513,Z1513⟩,Z3094,(R Z5183 u48 48)⟩,⟨⟨Z710,(R Z6219 u82 82),Z710,Z710⟩,⟨Z1873,(R (R Z7235 u82 82) u116 116),Z1873,Z1873⟩,Z3488,(R Z5303 u48 48)⟩,⟨⟨(R u24 Z982 24),Z6500,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R Z2131 u97 97),(R Z7678 u108 108),(R Z2131 u97 97),(R Z2131 u97 97)⟩,Z3823,(R (R Z5584 u90 90) u120 120)⟩⟩,⟨⟨⟨Z88,(R Z5789 u102 102),Z88,Z88⟩,⟨Z1371,(R Z6692 u116 116),Z1371,Z1371⟩,(R u127 (R u79 Z2446 79) 127),(R (R Z4865 u72 72) u120 120)⟩,⟨⟨(R u76 Z496 76),(R Z6083 u108 108),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u24 Z1617 24),Z6985,(R u24 Z1617 24),(R u24 Z1617 24)⟩,(R Z3203 u54 54),(R Z5225 u90 90)⟩,⟨⟨(R u79 Z747 79),Z6264,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1929,(R Z7268 u82 82),Z1929,Z1929⟩,Z3575,Z5454⟩,⟨⟨(R u86 Z1051 86),(R Z6540 u98 98),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2150,(R (R Z7724 u108 108) u116 116),Z2150,Z2150⟩,Z3878,Z5657⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5816 u102 102) u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1412,(R (R Z6757 u68 68) u82 82),Z1412,Z1412⟩,Z2665,Z5058⟩,⟨⟨(R u76 Z603 76),(R Z6152 u108 108),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1786,(R Z7031 u116 116),Z1786,Z1786⟩,(R u127 Z3259 127),(R Z5249 u102 102)⟩,⟨⟨(R u79 Z794 79),(R Z6339 u116 116),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2030,(R Z7578 u98 98),Z2030,Z2030⟩,Z3637,(R Z5496 u120 120)⟩,⟨⟨(R Z1180 u88 88),Z6575,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2240 u108 108),(R (R Z7753 u98 98) u122 122),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R Z4774 u72 72),(R Z5713 u48 48)⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u102 102),(R Z5966 u68 68),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1471,(R (R Z6836 u68 68) u116 116),Z1471,Z1471⟩,Z2978,(R (R Z5112 u90 90) u120 120)⟩,⟨⟨(R u79 Z659 79),(R (R Z6194 u82 82) u98 98),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1826,(R Z7157 u122 122),Z1826,Z1826⟩,Z3324,(R Z5273 u48 48)⟩,⟨⟨Z949,(R Z6448 u122 122),Z949,Z949⟩,⟨(R (R Z2078 u72 72) u102 102),(R Z7644 u98 98),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,Z3703,(R (R Z5541 u90 90) u126 126)⟩,⟨⟨Z1259,(R Z6611 u108 108),Z1259,Z1259⟩,⟨Z2330,(R (R Z7826 u108 108) u122 122),Z2330,Z2330⟩,(R (R Z4810 u72 72) u120 120),(R Z5742 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R Z5775 u48 48),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1303,(R Z6664 u116 116),Z1303,Z1303⟩,Z2387,(R Z4852 u72 72)⟩,⟨⟨(R u65 Z446 65),(R Z6034 u82 82),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u86 Z1528 86),(R Z6906 u82 82),(R u86 Z1528 86),(R u86 Z1528 86)⟩,(R (R (R Z3121 u108 108) u116 116) u122 122),Z5209⟩,⟨⟨Z718,(R (R Z6224 u82 82) u116 116),Z718,Z718⟩,⟨Z1894,(R Z7241 u82 82),Z1894,Z1894⟩,Z3495,(R Z5308 u48 48)⟩,⟨⟨Z986,Z6512,Z986,Z986⟩,⟨Z2136,(R Z7690 u98 98),Z2136,Z2136⟩,Z3848,(R Z5608 u102 102)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5797 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1388,(R (R Z6706 u116 116) u122 122),Z1388,Z1388⟩,(R Z2503 u108 108),(R (R (R Z4872 u48 48) u72 72) u102 102)⟩,⟨⟨(R u15 Z529 15),(R Z6092 u116 116),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R Z1656 u88 88),(R Z6993 u98 98),(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u63 Z3239 63),(R (R Z5231 u48 48) u90 90)⟩,⟨⟨(R u79 Z752 79),(R Z6282 u116 116),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1937,(R (R (R Z7284 u82 82) u108 108) u116 116),Z1937,Z1937⟩,Z3595,(R Z5460 u48 48)⟩,⟨⟨(R (R Z1075 u81 81) u117 117),(R Z6548 u98 98),(R (R Z1075 u81 81) u117 117),(R (R Z1075 u81 81) u117 117)⟩,⟨Z2156,(R (R Z7731 u116 116) u122 122),Z2156,Z2156⟩,(R Z4395 u90 90),(R Z5663 u102 102)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5833 u48 48),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1429,(R Z6768 u68 68),Z1429,Z1429⟩,(R Z2673 u50 50),Z5062⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R Z6166 u122 122),(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1796,(R Z7046 u82 82),Z1796,Z1796⟩,(R u63 Z3265 63),Z5256⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6408,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2036,(R Z7587 u122 122),Z2036,Z2036⟩,Z3649,(R Z5511 u90 90)⟩,⟨⟨(R u24 Z1189 24),(R Z6584 u108 108),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2256,(R (R Z7759 u98 98) u108 108),Z2256,Z2256⟩,(R Z4779 u72 72),(R (R Z5721 u48 48) u102 102)⟩⟩,⟨⟨⟨(R u79 Z341 79),(R (R Z5990 u68 68) u98 98),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1495,(R (R Z6841 u68 68) u98 98),Z1495,Z1495⟩,(R Z2989 u50 50),Z5136⟩,⟨⟨Z688,(R Z6199 u82 82),Z688,Z688⟩,⟨Z1830,(R Z7176 u82 82),Z1830,Z1830⟩,Z3352,(R (R Z5281 u48 48) u102 102)⟩,⟨⟨(R (R Z966 u81 81) u115 115),Z6463,(R (R Z966 u81 81) u115 115),(R (R Z966 u81 81) u115 115)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),(R Z7648 u98 98),(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,Z3729,(R (R Z5547 u48 48) u90 90)⟩,⟨⟨(R (R (R Z1285 u81 81) u90 90) u121 121),(R Z6619 u116 116),(R (R (R Z1285 u81 81) u90 90) u121 121),(R (R (R Z1285 u81 81) u90 90) u121 121)⟩,⟨Z2345,(R (R Z7836 u108 108) u122 122),Z2345,Z2345⟩,(R (R Z4816 u72 72) u90 90),(R Z5752 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z5780 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1307,(R Z6675 u108 108),Z1307,Z1307⟩,(R (R Z2399 u102 102) u126 126),(R Z4857 u72 72)⟩,⟨⟨(R u65 Z452 65),Z6055,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6913 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u63 Z3127 63),(R Z5213 u102 102)⟩,⟨⟨(R u15 Z726 15),Z6236,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R (R Z1918 u97 97) u102 102) u117 117),(R (R Z7248 u82 82) u98 98),(R (R (R Z1918 u97 97) u102 102) u117 117),(R (R (R Z1918 u97 97) u102 102) u117 117)⟩,Z3517,(R Z5312 u126 126)⟩,⟨⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z6523 u116 116),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2140,(R (R Z7694 u98 98) u116 116),Z2140,Z2140⟩,Z3864,Z5615⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5803 u48 48) u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1393,(R Z6723 u68 68),Z1393,Z1393⟩,(R u49 Z2516 49),(R (R Z4879 u48 48) u72 72)⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z6102 u82 82),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6998 u98 98) u116 116),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z3250 127),Z5237⟩,⟨⟨(R u15 Z760 15),(R Z6292 u122 122),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1977,(R Z7331 u122 122),Z1977,Z1977⟩,Z3615,Z5467⟩,⟨⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z6556 u98 98),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨(R (R (R Z2188 u98 98) u108 108) u122 122),(R (R Z7740 u98 98) u122 122),(R (R (R Z2188 u98 98) u108 108) u122 122),(R (R (R Z2188 u98 98) u108 108) u122 122)⟩,(R Z4757 u72 72),(R Z5671 u126 126)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5848 u48 48),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u76 Z1439 76),(R (R Z6819 u68 68) u98 98),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u127 Z2852 127),Z5071⟩,⟨⟨(R u15 Z634 15),(R Z6172 u82 82),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1814 u97 97) u115 115),Z7107,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,(R u63 Z3273 63),Z5261⟩,⟨⟨(R (R Z889 u22 22) u50 50),Z6414,(R (R Z889 u22 22) u50 50),(R (R Z889 u22 22) u50 50)⟩,⟨Z2043,(R (R Z7626 u108 108) u122 122),Z2043,Z2043⟩,Z3670,(R Z5525 u90 90)⟩,⟨⟨(R u24 Z1199 24),(R Z6591 u116 116),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R Z2266 u12 12),(R (R Z7765 u98 98) u122 122),(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R (R Z4783 u72 72) u126 126),Z5733⟩⟩,⟨⟨⟨(R u24 Z365 24),(R Z6008 u68 68),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1500,(R (R (R Z6847 u68 68) u98 98) u122 122),Z1500,Z1500⟩,(R u63 Z3037 63),Z5146⟩,⟨⟨Z694,(R Z6207 u82 82),Z694,Z694⟩,⟨Z1834,(R Z7216 u82 82),Z1834,Z1834⟩,Z3378,(R Z5289 u120 120)⟩,⟨⟨(R u24 Z971 24),(R Z6475 u108 108),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2096,(R Z7657 u116 116),Z2096,Z2096⟩,Z3739,(R (R (R Z5555 u48 48) u90 90) u102 102)⟩,⟨⟨Z1290,Z6631,Z1290,Z1290⟩,⟨Z2354,(R (R (R Z7847 u108 108) u116 116) u122 122),Z2354,Z2354⟩,(R (R (R Z4823 u72 72) u90 90) u120 120),(R (R Z5758 u102 102) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5768,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1296,(R Z6643 u116 116),Z1296,Z1296⟩,Z2365,(R Z4831 u72 72)⟩,⟨⟨(R u1 Z414 1),(R (R Z6018 u68 68) u116 116),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1507,(R Z6859 u68 68),Z1507,Z1507⟩,Z3086,(R (R Z5161 u48 48) u102 102)⟩,⟨⟨Z703,(R (R Z6215 u82 82) u108 108),Z703,Z703⟩,⟨(R (R (R Z1866 u68 68) u98 98) u108 108),(R Z7227 u82 82),(R (R (R Z1866 u68 68) u98 98) u108 108),(R (R (R Z1866 u68 68) u98 98) u108 108)⟩,Z3454,(R Z5297 u126 126)⟩,⟨⟨(R u24 Z977 24),(R Z6494 u98 98),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2110,(R Z7672 u122 122),Z2110,Z2110⟩,Z3793,(R (R Z5573 u48 48) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5786 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1363,(R (R Z6687 u108 108) u122 122),Z1363,Z1363⟩,(R u63 (R u15 Z2421 15) 63),(R Z4862 u72 72)⟩,⟨⟨(R Z485 u12 12),Z6075,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6977 u108 108),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z3200,(R Z5221 u126 126)⟩,⟨⟨(R u79 Z744 79),(R Z6254 u98 98),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1925,(R (R (R Z7256 u82 82) u98 98) u122 122),Z1925,Z1925⟩,Z3566,(R (R Z5428 u90 90) u120 120)⟩,⟨⟨(R Z1044 u22 22),(R Z6536 u98 98),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2146,(R Z7715 u116 116),Z2146,Z2146⟩,Z3875,Z5641⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R (R Z5813 u48 48) u102 102) u126 126),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1405,(R (R Z6753 u68 68) u82 82),Z1405,Z1405⟩,(R u49 Z2598 49),(R (R (R Z4898 u48 48) u72 72) u120 120)⟩,⟨⟨(R u79 Z556 79),Z6147,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1737 u50 50),Z7018,(R Z1737 u50 50),(R Z1737 u50 50)⟩,(R u127 Z3255 127),(R Z5246 u126 126)⟩,⟨⟨(R u79 Z788 79),Z6323,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2010,(R Z7573 u108 108),Z2010,Z2010⟩,Z3632,(R Z5479 u102 102)⟩,⟨⟨(R Z1176 u88 88),(R (R Z6567 u98 98) u122 122),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2236 u108 108),(R (R Z7749 u98 98) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R Z4771 u72 72),Z5710⟩⟩,⟨⟨⟨(R Z272 u22 22),(R (R Z5962 u68 68) u82 82),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1468,(R Z6832 u68 68),Z1468,Z1468⟩,(R u49 Z2932 49),(R Z5104 u90 90)⟩,⟨⟨(R u79 Z656 79),(R Z6187 u82 82),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1821,(R Z7131 u98 98),Z1821,Z1821⟩,Z3317,(R Z5267 u126 126)⟩,⟨⟨Z940,(R Z6440 u116 116),Z940,Z940⟩,⟨(R Z2055 u48 48),(R Z7640 u116 116),(R Z2055 u48 48),(R Z2055 u48 48)⟩,Z3694,(R Z5536 u90 90)⟩,⟨⟨Z1236,Z6603,Z1236,Z1236⟩,⟨Z2326,(R Z7808 u108 108),Z2326,Z2326⟩,(R Z4806 u72 72),(R Z5739 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5772,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1300,(R Z6656 u108 108),Z1300,Z1300⟩,Z2375,(R Z4842 u72 72)⟩,⟨⟨(R u65 Z437 65),(R (R Z6027 u68 68) u122 122),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1516,(R (R (R Z6875 u68 68) u108 108) u116 116),Z1516,Z1516⟩,(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R Z5191 u120 120) u126 126)⟩,⟨⟨Z714,(R Z6220 u82 82),Z714,Z714⟩,⟨Z1874,(R (R Z7237 u82 82) u122 122),Z1874,Z1874⟩,Z3489,(R Z5304 u120 120)⟩,⟨⟨(R u24 Z983 24),Z6503,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨(R (R Z2133 u97 97) u121 121),(R (R Z7679 u108 108) u116 116),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,Z3830,Z5598⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5792 u48 48) u102 102),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1375,(R Z6698 u122 122),Z1375,Z1375⟩,(R u127 (R u79 Z2447 79) 127),(R Z4866 u72 72)⟩,⟨⟨(R u76 Z498 76),(R Z6084 u108 108),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1629,(R Z6987 u108 108),Z1629,Z1629⟩,(R u63 Z3232 63),(R (R Z5226 u90 90) u102 102)⟩,⟨⟨(R u79 Z748 79),Z6272,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1931,(R (R Z7275 u82 82) u116 116),Z1931,Z1931⟩,Z3589,(R Z5455 u102 102)⟩,⟨⟨(R u86 Z1052 86),(R Z6543 u98 98),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2151,(R (R Z7726 u108 108) u122 122),Z2151,Z2151⟩,Z3879,(R Z5660 u120 120)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5821,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1425,(R (R (R Z6761 u68 68) u82 82) u116 116),Z1425,Z1425⟩,Z2666,(R Z5059 u90 90)⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),Z6156,(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1787,(R Z7040 u82 82),Z1787,Z1787⟩,(R u127 Z3260 127),Z5253⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6340 u116 116),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2031,Z7580,Z2031,Z2031⟩,Z3639,(R (R Z5503 u48 48) u120 120)⟩,⟨⟨Z1181,Z6579,Z1181,Z1181⟩,⟨Z2244,(R (R Z7754 u98 98) u108 108),Z2244,Z2244⟩,(R (R Z4775 u72 72) u102 102),(R Z5714 u120 120)⟩⟩,⟨⟨⟨Z300,(R Z5968 u68 68),Z300,Z300⟩,⟨Z1478,(R (R Z6838 u68 68) u122 122),Z1478,Z1478⟩,Z2981,(R (R Z5114 u90 90) u126 126)⟩,⟨⟨(R u79 Z660 79),(R (R Z6195 u82 82) u98 98),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1827,(R Z7158 u108 108),Z1827,Z1827⟩,Z3325,(R Z5274 u120 120)⟩,⟨⟨Z960,(R Z6455 u98 98),Z960,Z960⟩,⟨(R (R (R Z2079 u72 72) u102 102) u120 120),(R Z7645 u98 98),(R (R (R Z2079 u72 72) u102 102) u120 120),(R (R (R Z2079 u72 72) u102 102) u120 120)⟩,Z3716,(R (R Z5542 u90 90) u102 102)⟩,⟨⟨Z1260,(R Z6612 u108 108),Z1260,Z1260⟩,⟨Z2331,(R Z7829 u122 122),Z2331,Z2331⟩,(R Z4811 u72 72),(R (R Z5747 u48 48) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5776 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1304,(R Z6671 u122 122),Z1304,Z1304⟩,(R (R Z2395 u102 102) u126 126),(R Z4853 u72 72)⟩,⟨⟨(R u65 Z447 65),(R Z6035 u82 82),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u86 Z1534 86),(R (R Z6907 u82 82) u98 98),(R u86 Z1534 86),(R u86 Z1534 86)⟩,(R (R Z3122 u108 108) u116 116),Z5210⟩,⟨⟨Z719,(R (R Z6230 u82 82) u122 122),Z719,Z719⟩,⟨Z1896,(R Z7244 u82 82),Z1896,Z1896⟩,Z3496,(R (R Z5309 u48 48) u126 126)⟩,⟨⟨(R u24 Z987 24),(R Z6514 u108 108),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2137,(R Z7691 u98 98),Z2137,Z2137⟩,Z3854,Z5610⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5798 u48 48) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1389,(R (R Z6707 u116 116) u122 122),Z1389,Z1389⟩,(R Z2505 u108 108),(R (R (R Z4873 u72 72) u102 102) u120 120)⟩,⟨⟨(R u15 Z531 15),(R Z6098 u122 122),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1657 u88 88),(R Z6994 u98 98),(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u63 Z3247 63),(R (R Z5232 u90 90) u120 120)⟩,⟨⟨(R u79 Z753 79),(R Z6284 u116 116),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1939,(R (R (R Z7286 u82 82) u108 108) u122 122),Z1939,Z1939⟩,Z3602,(R Z5461 u120 120)⟩,⟨⟨(R u118 (R u86 Z1111 86) 118),(R (R Z6551 u98 98) u108 108),(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨Z2169,(R Z7734 u98 98),Z2169,Z2169⟩,(R Z4751 u72 72),Z5665⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5839 u48 48),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u76 Z1430 76),(R (R Z6776 u68 68) u116 116),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u49 Z2719 49),Z5063⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R Z6167 u122 122),(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1798,(R (R Z7052 u82 82) u122 122),Z1798,Z1798⟩,(R u63 Z3266 63),(R Z5257 u126 126)⟩,⟨⟨(R (R Z886 u22 22) u50 50),(R Z6410 u98 98),(R (R Z886 u22 22) u50 50),(R (R Z886 u22 22) u50 50)⟩,⟨Z2037,(R (R Z7596 u98 98) u122 122),Z2037,Z2037⟩,Z3651,(R Z5514 u90 90)⟩,⟨⟨(R u24 Z1190 24),Z6587,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R Z2263 u48 48),(R (R (R Z7760 u98 98) u108 108) u116 116),(R Z2263 u48 48),(R Z2263 u48 48)⟩,(R (R Z4780 u48 48) u72 72),(R (R Z5722 u102 102) u120 120)⟩⟩,⟨⟨⟨(R u79 Z343 79),(R (R Z5991 u68 68) u98 98),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1496,(R (R (R Z6843 u68 68) u98 98) u108 108),Z1496,Z1496⟩,(R Z2991 u50 50),(R Z5137 u126 126)⟩,⟨⟨Z689,(R Z6200 u82 82),Z689,Z689⟩,⟨Z1831,(R Z7177 u82 82),Z1831,Z1831⟩,Z3357,(R (R Z5282 u102 102) u120 120)⟩,⟨⟨(R (R Z967 u81 81) u115 115),Z6467,(R (R Z967 u81 81) u115 115),(R (R Z967 u81 81) u115 115)⟩,⟨Z2083,(R (R Z7649 u98 98) u116 116),Z2083,Z2083⟩,Z3732,(R (R Z5548 u90 90) u120 120)⟩,⟨⟨(R (R (R Z1286 u81 81) u90 90) u121 121),(R Z6620 u116 116),(R (R (R Z1286 u81 81) u90 90) u121 121),(R (R (R Z1286 u81 81) u90 90) u121 121)⟩,⟨Z2347,(R Z7839 u122 122),Z2347,Z2347⟩,(R (R (R Z4817 u72 72) u90 90) u102 102),(R Z5753 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5781,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1308,(R (R Z6678 u108 108) u116 116),Z1308,Z1308⟩,(R (R Z2400 u102 102) u126 126),(R (R Z4858 u72 72) u126 126)⟩,⟨⟨Z459,(R Z6062 u98 98),Z459,Z459⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6960,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u63 Z3128 63),Z5215⟩,⟨⟨(R u15 Z731 15),Z6242,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1919 u97 97) u102 102),(R (R Z7249 u82 82) u98 98),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,Z3521,(R Z5419 u90 90)⟩,⟨⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R Z6524 u116 116),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z2141,(R (R Z7696 u98 98) u122 122),Z2141,Z2141⟩,Z3866,(R Z5618 u102 102)⟩⟩,⟨⟨⟨Z160,(R (R Z5807 u48 48) u102 102),Z160,Z160⟩,⟨Z1394,(R (R Z6726 u68 68) u108 108),Z1394,Z1394⟩,(R u49 Z2517 49),(R (R Z4886 u72 72) u120 120)⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z6104 u82 82),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7009,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z3251 127),(R Z5238 u102 102)⟩,⟨⟨(R u15 Z761 15),Z6308,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1978,(R Z7338 u108 108),Z1978,Z1978⟩,Z3616,(R Z5469 u48 48)⟩,⟨⟨Z1129,(R (R Z6558 u98 98) u116 116),Z1129,Z1129⟩,⟨Z2189,(R Z7741 u98 98),Z2189,Z2189⟩,(R Z4758 u72 72),(R Z5673 u102 102)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5853 u48 48),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u76 Z1440 76),(R Z6822 u68 68),(R u76 Z1440 76),(R u76 Z1440 76)⟩,(R (R (R Z2855 u115 115) u117 117) u120 120),(R Z5072 u126 126)⟩,⟨⟨(R u79 Z645 79),(R Z6174 u82 82),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1815 u97 97) u115 115),(R Z7113 u108 108),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,(R u127 Z3296 127),Z5262⟩,⟨⟨Z917,Z6416,Z917,Z917⟩,⟨Z2046,(R Z7629 u122 122),Z2046,Z2046⟩,Z3675,(R (R Z5529 u90 90) u120 120)⟩,⟨⟨(R u24 Z1200 24),(R Z6592 u116 116),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2295,(R (R (R Z7767 u98 98) u116 116) u122 122),Z2295,Z2295⟩,(R (R Z4799 u72 72) u90 90),(R Z5735 u120 120)⟩⟩,⟨⟨⟨Z366,(R (R Z6010 u68 68) u108 108),Z366,Z366⟩,⟨Z1501,(R Z6849 u68 68),Z1501,Z1501⟩,(R u127 Z3050 127),(R Z5147 u126 126)⟩,⟨⟨Z695,(R Z6208 u82 82),Z695,Z695⟩,⟨Z1835,(R Z7220 u82 82),Z1835,Z1835⟩,Z3380,(R Z5291 u126 126)⟩,⟨⟨Z973,Z6479,Z973,Z973⟩,⟨Z2104,(R Z7662 u108 108),Z2104,Z2104⟩,Z3756,(R (R (R Z5556 u90 90) u102 102) u120 120)⟩,⟨⟨Z1292,(R Z6635 u108 108),Z1292,Z1292⟩,⟨Z2355,(R (R Z7850 u116 116) u122 122),Z2355,Z2355⟩,(R (R Z4824 u72 72) u90 90),(R Z5759 u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15046 ok15046)
