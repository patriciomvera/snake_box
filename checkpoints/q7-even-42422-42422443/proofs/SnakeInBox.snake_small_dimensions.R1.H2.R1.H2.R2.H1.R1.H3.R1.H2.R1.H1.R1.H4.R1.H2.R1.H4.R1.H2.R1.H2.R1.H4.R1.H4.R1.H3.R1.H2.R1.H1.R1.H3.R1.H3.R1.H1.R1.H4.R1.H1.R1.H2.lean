import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s26615 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212852977692) (lf 57349) (lf 57349)) (node (lf 12953329817) (lf 9298023790048298139676) (lf 12953329817) (lf 12953329817)) (node (lf 1728595) (lf 936825694683004940) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 108863597101106) (lf 2039929) (lf 2039929))) (node (node (lf 24740152582155) (lf 878307492667850806) (lf 24740152582155) (lf 24740152582155)) (node (lf 12550856883) (lf 7084387489496965791790) (lf 12550856883) (lf 12550856883)) (node (lf 12765696389844703002650) (lf 1564728) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2056439) (lf 1062963868517138488) (lf 2056439) (lf 2056439))) (node (node (lf 14161191059) (lf 9150269686876188377104) (lf 14161191059) (lf 14161191059)) (node (lf 106115557187741) (lf 9150449853951027707962) (lf 106115557187741) (lf 106115557187741)) (node (lf 15503777959) (lf 1044942872669577284) (lf 15503777959) (lf 15503777959)) (lf 3522847)) (node (node (lf 14698111123) (lf 837753100017549336) (lf 14698111123) (lf 14698111123)) (node (lf 58829979623499) (lf 16107044960) (lf 58829979623499) (lf 58829979623499)) (node (lf 13577380161132323242088) (lf 103363488743436) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3162451))) (node (node (node (lf 4630585349) (lf 1116999919636250640) (lf 4630585349) (lf 4630585349)) (node (lf 15503515783) (lf 1116988373152940076) (lf 15503515783) (lf 15503515783)) (node (lf 133605092909203) (lf 122605479067668) (lf 133605092909203) (lf 133605092909203)) (node (lf 8389615675) (lf 108864268189756) (lf 8389615675) (lf 8389615675))) (node (node (lf 10470162573) (lf 1116999922454822970) (lf 10470162573) (lf 10470162573)) (node (lf 134153036513428) (lf 138550143057966) (lf 134153036513428) (lf 134153036513428)) (node (lf 16913219740) (lf 13960208464) (lf 16913219740) (lf 16913219740)) (node (lf 8658034753) (lf 8707800059272789360708) (lf 8658034753) (lf 8658034753))) (node (node (lf 86321931657363) (lf 136349106503696) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564859) (lf 9298276008120105762874) (lf 1564859) (lf 1564859)) (node (lf 7181262891) (lf 1062960569982378058) (lf 7181262891) (lf 7181262891)) (lf 3195187)) (node (node (lf 103914386186381) (lf 119856968712216) (lf 103914386186381) (lf 103914386186381)) (node (lf 44535388921869) (lf 1135039055815114828) (lf 44535388921869) (lf 44535388921869)) (node (lf 1990771) (lf 8707709956493916209164) (lf 1990771) (lf 1990771)) (lf 3440993))) (node (node (node (lf 13355835527) (lf 927848736091652124) (lf 13355835527) (lf 13355835527)) (node (lf 102266259726474) (lf 12885426220) (lf 102266259726474) (lf 102266259726474)) (node (lf 16443416787) (lf 14966636582) (lf 16443416787) (lf 16443416787)) (node (lf 70926889558125) (lf 134153707094086) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 11745222791) (lf 117660831105100) (lf 11745222791) (lf 11745222791)) (node (lf 1405158271937331224) (lf 105565330604086) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 876645) (lf 1004417078058942514) (lf 876645) (lf 876645)) (lf 3293443)) (node (node (lf 14429659287) (lf 9297861658262689251352) (lf 14429659287) (lf 14429659287)) (node (lf 565315) (lf 1135012667535753280) (lf 565315) (lf 565315)) (node (lf 68726792429613) (lf 1099008064269221996) (lf 68726792429613) (lf 68726792429613)) (lf 3522875)) (node (node (lf 188431) (lf 9298239960631389061144) (lf 188431) (lf 188431)) (node (lf 114912858267791) (lf 105013293342740) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727597867109) (lf 107762072190996) (lf 68727597867109) (lf 68727597867109)) (lf 3244397))) (node (node (node (lf 1006739467) (lf 119859854393388) (lf 1006739467) (lf 1006739467)) (node (lf 11142328850567594852390) (lf 6443073580) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16577650887) (lf 122606955462698) (lf 16577650887) (lf 16577650887)) (node (lf 16980549821) (lf 936852081955274808) (lf 16980549821) (lf 16980549821))) (node (node (lf 114909770817673) (lf 117660831187030) (lf 114909770817673) (lf 114909770817673)) (node (lf 9224227824150620029082) (lf 954863182198439990) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852630117) (lf 127550328922168) (lf 7852630117) (lf 7852630117)) (lf 3195157)) (node (node (lf 10268893321) (lf 95667712540696) (lf 10268893321) (lf 10268893321)) (node (lf 14228693186) (lf 16107044940) (lf 14228693186) (lf 14228693186)) (node (lf 7449960495) (lf 7748434226463977652232) (lf 7449960495) (lf 7449960495)) (lf 3162439)) (node (node (lf 1564815) (lf 7822239228152575868956) (lf 1564815) (lf 1564815)) (node (lf 62128917192781) (lf 1044940126038065160) (lf 62128917192781) (lf 62128917192781)) (node (lf 16980549845) (lf 891803990382542886) (lf 16980549845) (lf 16980549845)) (lf 3424633)))) (node (node (node (node (lf 155655) (lf 878287698908119056) (lf 155655) (lf 155655)) (node (lf 352291) (lf 131951865233436) (lf 352291) (lf 352291)) (node (lf 102158438020456222141603906) (lf 1062926485121916940) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13872528070710259515496) (lf 129754318340146) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 42333143932933) (lf 963877534855512118) (lf 42333143932933) (lf 42333143932933)) (node (lf 16308986035) (lf 105564793733166) (lf 16308986035) (lf 16308986035)) (node (lf 14698569883) (lf 12617244732) (lf 14698569883) (lf 14698569883)) (node (lf 2023647) (lf 7453367414664683094076) (lf 2023647) (lf 2023647))) (node (node (lf 14161240211) (lf 79171280011280) (lf 14161240211) (lf 14161240211)) (node (lf 139100906021021) (lf 12483035194) (lf 139100906021021) (lf 139100906021021)) (node (lf 13282196226605860044900) (lf 909835982755938374) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3309863)) (node (node (lf 1286173) (lf 105563317338136) (lf 1286173) (lf 1286173)) (node (lf 99740291233316286277107722) (lf 138554572243056) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 132507192107217) (lf 114358605185036) (lf 132507192107217) (lf 132507192107217)) (lf 3293523))) (node (node (node (lf 1105927) (lf 878307490654584856) (lf 1105927) (lf 1105927)) (node (lf 1908903) (lf 100060658843692) (lf 1908903) (lf 1908903)) (node (lf 8929206032956583854226) (lf 891794096455729172) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8255135803) (lf 129754989428796) (lf 8255135803) (lf 8255135803))) (node (node (lf 3154255887) (lf 1116999922857476160) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407855638) (lf 954858784957300782) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794719) (lf 14966997074) (lf 794719) (lf 794719)) (node (lf 17249050873) (lf 8707800062571324244042) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537345173) (lf 1116971880478933008) (lf 10537345173) (lf 10537345173)) (node (lf 35738222010401) (lf 117660629778496) (lf 35738222010401) (lf 35738222010401)) (node (lf 15906726059) (lf 945870277333106768) (lf 15906726059) (lf 15906726059)) (lf 3359031)) (node (node (lf 10805813389) (lf 138548666662936) (lf 10805813389) (lf 10805813389)) (node (lf 59928820162629) (lf 1117005965339394126) (lf 59928820162629) (lf 59928820162629)) (node (lf 7718199347) (lf 8707745985290935238668) (lf 7718199347) (lf 7718199347)) (lf 3539297))) (node (node (node (lf 7305658333200028598407) (lf 107212853477404) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1053944579064422538) (lf 105559559241772) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1745045) (lf 1004411579695415334) (lf 1745045) (lf 1745045)) (node (lf 14020102025499227553852) (lf 129755928952906) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 44531361882121) (lf 136352529055820) (lf 44531361882121) (lf 44531361882121)) (node (lf 67624059232299) (lf 864791190456238134) (lf 67624059232299) (lf 67624059232299)) (node (lf 942183) (lf 105015977410616) (lf 942183) (lf 942183)) (lf 3178761)) (node (node (lf 14429642887) (lf 864774695634173976) (lf 14429642887) (lf 14429642887)) (node (lf 1614019) (lf 9298113881832055013440) (lf 1614019) (lf 1614019)) (node (lf 110016382146554406048989228) (lf 93467615510536) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3408193)) (node (node (lf 1319067) (lf 954848888547016732) (lf 1319067) (lf 1319067)) (node (lf 8781650092566125297862) (lf 630578720997998600) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13724936103172250681444) (lf 115458653700116) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3375473))) (node (node (node (lf 5033517067) (lf 878301994572759086) (lf 5033517067) (lf 5033517067)) (node (lf 131403384971431) (lf 116554675683372) (lf 131403384971431) (lf 131403384971431)) (node (lf 16711868629) (lf 1004410480452206634) (lf 16711868629) (lf 16711868629)) (node (lf 1056879) (lf 1062957271447273528) (lf 1056879) (lf 1056879))) (node (node (lf 936836693155233932) (lf 1080983770423492698) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 35738222026797) (lf 954863183003811894) (lf 35738222026797) (lf 35738222026797)) (node (lf 7449944167) (lf 882808887433527356) (lf 7449944167) (lf 7449944167)) (lf 3424537)) (node (node (lf 720660063086346376) (lf 8855220865286147522584) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12027736546106338197510) (lf 13825212494) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175194343) (lf 9002902895471056437256) (lf 16175194343) (lf 16175194343)) (lf 3342663)) (node (node (lf 4362346525) (lf 837755297698627612) (lf 4362346525) (lf 4362346525)) (node (lf 12396716473473078771788) (lf 666609717040283660) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 8121147447) (lf 103365502009386) (lf 8121147447) (lf 8121147447)) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 878304191582781456) (lf 1204359) (lf 1204359)) (node (lf 10847144912193109418018) (lf 9150539909450900865052) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 102158438020456222074355730) (lf 860280997248581652) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130805) (lf 13288128568) (lf 16712130805) (lf 16712130805))) (node (node (lf 81000833945388945089052676) (lf 1116999922186387510) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12685041813) (lf 9150449847353957941294) (lf 12685041813) (lf 12685041813)) (node (lf 9224371956382669815962) (lf 14966882372) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445859000902036996286) (lf 8707773033276978577468) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 15944596496403) (lf 102264245534736) (lf 15944596496403) (lf 15944596496403)) (node (lf 16980091037) (lf 102261024456762) (lf 16980091037) (lf 16980091037)) (node (lf 16175145191) (lf 1062958370959122502) (lf 16175145191) (lf 16175145191)) (lf 3391789)) (node (node (lf 33537050976269) (lf 864774697781821464) (lf 33537050976269) (lf 33537050976269)) (node (lf 129206509461643) (lf 116554675683404) (lf 129206509461643) (lf 129206509461643)) (node (lf 141303419347153) (lf 882782497342423052) (lf 141303419347153) (lf 141303419347153)) (lf 3424599))) (node (node (node (lf 4764803079) (lf 1116999920173121560) (lf 4764803079) (lf 4764803079)) (node (lf 1400875) (lf 1135007169977434156) (lf 1400875) (lf 1400875)) (node (lf 46734814781461) (lf 945837291984273428) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980598971) (lf 114362363281476) (lf 16980598971) (lf 16980598971))) (node (node (lf 5301723143) (lf 14362894422) (lf 5301723143) (lf 5301723143)) (node (lf 1107989974220161190) (lf 1116988373153349678) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827035) (lf 15839256684) (lf 1827035) (lf 1827035)) (lf 17249018049)) (node (node (lf 1237015) (lf 6715317487938654404632) (lf 1237015) (lf 1237015)) (node (lf 11806492703664705601568) (lf 136352327729216) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846250155) (lf 1099000918584492112) (lf 16846250155) (lf 16846250155)) (lf 3211577)) (node (node (lf 12684861581) (lf 1134990677303197720) (lf 12684861581) (lf 12684861581)) (node (lf 1695823) (lf 1080981565830070358) (lf 1695823) (lf 1695823)) (node (lf 16577880275) (lf 8707773006888699510796) (lf 16577880275) (lf 16577880275)) (lf 3309923))) (node (node (node (lf 1188963496369373188) (lf 107214061027372) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 59927477723149) (lf 622636) (lf 59927477723149) (lf 59927477723149)) (node (lf 16443416725) (lf 1044926379995160614) (lf 16443416725) (lf 16443416725)) (node (lf 139105067180221) (lf 129756331606096) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10035389081661512728584) (lf 981897981551394894) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 103916399648939) (lf 12214435894) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892547) (lf 108864469516344) (lf 1892547) (lf 1892547)) (lf 3326217)) (node (node (lf 31337759301641) (lf 963853888912719896) (lf 31337759301641) (lf 31337759301641)) (node (lf 1613893) (lf 1116998268757999680) (lf 1613893) (lf 1613893)) (node (lf 138554573168874) (lf 108860778528776) (lf 138554573168874) (lf 138554573168874)) (lf 3522881)) (node (node (lf 1826977) (lf 7084333436405832597532) (lf 1826977) (lf 1826977)) (node (lf 8781650092016033906830) (lf 860280996443275272) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250566740) (lf 1062930883168108564) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3506545))) (node (node (node (lf 13624254603) (lf 927848737299611694) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260750) (lf 119853210615852) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16644751572) (lf 936842187357421610) (lf 16644751572) (lf 16644751572)) (node (lf 974943) (lf 1044943972181000248) (lf 974943) (lf 974943))) (node (node (lf 1543675923) (lf 138551552344160) (lf 1543675923) (lf 1543675923)) (node (lf 68723570860077) (lf 1116992771199860790) (lf 68723570860077) (lf 68723570860077)) (node (lf 16040927463) (lf 1044940129527726140) (lf 16040927463) (lf 16040927463)) (lf 3473693)) (node (node (lf 3959644179) (lf 100065759117336) (lf 3959644179) (lf 3959644179)) (node (lf 118211393151111) (lf 14227865684) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943791) (lf 9003056017858387312648) (lf 16040943791) (lf 16040943791)) (lf 3260747)) (node (node (lf 6509830169) (lf 9150422815860589019164) (lf 6509830169) (lf 6509830169)) (node (lf 12396716473473078755344) (lf 9396019212) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16712130775) (lf 127554758180906) (lf 16712130775) (lf 16712130775)) (lf 3416479)))) (node (node (node (node (lf 1597587) (lf 963877532305375248) (lf 1597587) (lf 1597587)) (node (lf 11745419399) (lf 9150666010240467468316) (lf 11745419399) (lf 11745419399)) (node (lf 120410819158163) (lf 14966489108) (lf 120410819158163) (lf 120410819158163)) (node (lf 17249018089) (lf 15570108472) (lf 17249018089) (lf 17249018089))) (node (node (lf 85771571798154) (lf 927848738104918074) (lf 85771571798154) (lf 85771571798154)) (node (lf 16443138197) (lf 117659421818926) (lf 16443138197) (lf 16443138197)) (node (lf 16980287645) (lf 13557555274) (lf 16980287645) (lf 16980287645)) (node (lf 8658067553) (lf 7674755369545411149892) (lf 8658067553) (lf 8658067553))) (node (node (lf 10182981046451145187346) (lf 113259361976336) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 516155) (lf 981886979791339578) (lf 516155) (lf 516155)) (node (lf 1925227) (lf 936859779543466058) (lf 1925227) (lf 1925227)) (lf 3457327)) (node (node (lf 10478020865789331144716) (lf 10201169944) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1053962173196812426) (lf 131948912312396) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1085498367919587536) (lf 1062926485121597452) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3490139))) (node (node (node (lf 10134560903) (lf 878301993364799516) (lf 10134560903) (lf 10134560903)) (node (lf 90068884478223274941366282) (lf 954865381221548076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1745107) (lf 1062930883168428052) (lf 1745107) (lf 1745107)) (node (lf 16846250171) (lf 134153572876356) (lf 16846250171) (lf 16846250171))) (node (node (lf 11745239183) (lf 16644595832) (lf 11745239183) (lf 11745239183)) (node (lf 35737953558553) (lf 837769591349788726) (lf 35737953558553) (lf 35737953558553)) (node (lf 1585320401457250336) (lf 16376389748) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3195139)) (node (node (lf 5838921751) (lf 7822122132363240767512) (lf 5838921751) (lf 5838921751)) (node (lf 1153027620231151776) (lf 981890277923455040) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 59930564993069) (lf 1099000918718709842) (lf 59930564993069) (lf 59930564993069)) (lf 3391803)) (node (node (lf 270351) (lf 981868288093667352) (lf 270351) (lf 270351)) (node (lf 114912858300615) (lf 1117024657037197408) (lf 114912858300615) (lf 114912858300615)) (node (lf 16309182643) (lf 93468420816916) (lf 16309182643) (lf 16309182643)) (lf 3260777))) (node (node (node (lf 10268778631) (lf 13086851116) (lf 10268778631) (lf 10268778631)) (node (lf 1433647) (lf 786476) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248573974) (lf 1099000915765919782) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249050861) (lf 129757942218856) (lf 17249050861) (lf 17249050861))) (node (node (lf 114908697059465) (lf 981901280086278228) (lf 114908697059465) (lf 114908697059465)) (node (lf 138001260109979) (lf 12214599734) (lf 138001260109979) (lf 138001260109979)) (node (lf 133056612319426) (lf 114355585286200) (lf 133056612319426) (lf 133056612319426)) (lf 3457297)) (node (node (lf 10330428896601853558792) (lf 1134990677302935576) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11953940565910645915652) (lf 13825065036) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1957999) (lf 134149546344456) (lf 1957999) (lf 1957999)) (lf 3227973)) (node (node (lf 1826971) (lf 9297942725255005323292) (lf 1826971) (lf 1826971)) (node (lf 44535523155985) (lf 1004410478170505224) (lf 44535523155985) (lf 44535523155985)) (node (lf 16443662549) (lf 108862791794726) (lf 16443662549) (lf 16443662549)) (lf 3228021))) (node (node (node (lf 13624369291) (lf 107214061436974) (lf 13624369291) (lf 13624369291)) (node (lf 11289668611578869858322) (lf 1117024657037197356) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16644751512) (lf 1062972119015325738) (lf 16644751512) (lf 16644751512)) (node (lf 2105591) (lf 1062960569982206008) (lf 2105591) (lf 2105591))) (node (node (lf 5570453523) (lf 6420151563962208682000) (lf 5570453523) (lf 5570453523)) (node (lf 68723839311901) (lf 864793388137316410) (lf 68723839311901) (lf 68723839311901)) (node (lf 16040911047) (lf 1004417079266902084) (lf 16040911047) (lf 16040911047)) (lf 3408159)) (node (node (lf 10537361547) (lf 8855256894083166552088) (lf 10537361547) (lf 10537361547)) (node (lf 1035945575395639430) (lf 14362083414) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8855513644349823500462) (lf 93467883945996) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539279)) (node (node (lf 10805813401) (lf 7822284264148849655836) (lf 10805813401) (lf 10805813401)) (node (lf 131955422773392) (lf 882782499154460684) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577781975) (lf 936842186350592042) (lf 16577781975) (lf 16577781975)) (lf 3383707))))) (node (node (node (node (node (lf 90117) (lf 107214597963811) (lf 90117) (lf 90117)) (node (lf 12953329809) (lf 10469605404) (lf 12953329809) (lf 12953329809)) (node (lf 50033618231379) (lf 945832893937762316) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528440295481) (lf 114361155321906) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 24740957921293) (lf 13087719478) (lf 24740957921293) (lf 24740957921293)) (node (lf 12282388627) (lf 7822257252446690033710) (lf 12282388627) (lf 12282388627)) (node (lf 12765696389844702937114) (lf 778296) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2056431) (lf 1098992666072973368) (lf 2056431) (lf 2056431))) (node (node (lf 12013723795) (lf 85771570872336) (lf 12013723795) (lf 12013723795)) (node (lf 139101174472891) (lf 9298023806540972556346) (lf 139101174472891) (lf 139101174472891)) (node (lf 9076870068535266164902) (lf 1062957271447494724) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162407)) (node (node (lf 12550627467) (lf 8855274908481676066840) (lf 12550627467) (lf 12550627467)) (node (lf 99740291233317385855918146) (lf 16643981408) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13577380161132323242064) (lf 107761535320076) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3195219))) (node (node (node (lf 1409392645) (lf 1135014318145765392) (lf 1409392645) (lf 1409392645)) (node (lf 100617059360903) (lf 837769590141796396) (lf 100617059360903) (lf 100617059360903)) (node (lf 8929206034056162730178) (lf 882786897200971796) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 8255332443) (lf 111063291478076) (lf 8255332443) (lf 8255332443))) (node (node (lf 1171471) (lf 12885426211) (lf 1171471) (lf 1171471)) (node (lf 1499191) (lf 954858784151928878) (lf 1499191) (lf 1499191)) (node (lf 138553096568988) (lf 13959422032) (lf 138553096568988) (lf 138553096568988)) (node (lf 8657969249) (lf 8707908145663846449220) (lf 8657969249) (lf 8657969249))) (node (node (lf 10268876947) (lf 138548129792016) (lf 10268876947) (lf 10268876947)) (node (lf 1564855) (lf 12885524544) (lf 1564855) (lf 1564855)) (node (lf 16040960235) (lf 1062972121162809418) (lf 16040960235) (lf 16040960235)) (lf 3277107)) (node (node (lf 10537361549) (lf 10201333784) (lf 10537361549) (lf 10537361549)) (node (lf 59928551710789) (lf 1135043453861691468) (lf 59928551710789) (lf 59928551710789)) (node (lf 7852679251) (lf 9002857861673805905932) (lf 7852679251) (lf 7852679251)) (lf 3473761))) (node (node (node (lf 11208417415) (lf 954870333855924252) (lf 11208417415) (lf 11208417415)) (node (lf 128655344124075) (lf 105558217064492) (lf 128655344124075) (lf 128655344124075)) (node (lf 14295916693) (lf 1004400584578973734) (lf 14295916693) (lf 14295916693)) (node (lf 68727329366077) (lf 114362765934666) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 13892706439) (lf 119859854393420) (lf 13892706439) (lf 13892706439)) (node (lf 1405189058262908952) (lf 864791189114060854) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 942181) (lf 1044940128856637490) (lf 942181) (lf 942181)) (lf 3350935)) (node (node (lf 12282159251) (lf 783709901133545496) (lf 12282159251) (lf 12282159251)) (node (lf 581699) (lf 9150512907644345892928) (lf 581699) (lf 581699)) (node (lf 68726792233005) (lf 1099008066416705644) (lf 68726792233005) (lf 68726792233005)) (lf 3326269)) (node (node (lf 516119) (lf 864776894657429532) (lf 516119) (lf 516119)) (node (lf 131405532717255) (lf 107764958093380) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867093) (lf 108861583835156) (lf 68727597867093) (lf 68727597867093)) (lf 3342701))) (node (node (node (lf 2885787659) (lf 13087014956) (lf 2885787659) (lf 2885787659)) (node (lf 11142328850567594852366) (lf 131948912148524) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14430036119) (lf 860290894329774122) (lf 14430036119) (lf 14430036119)) (node (lf 16980484285) (lf 1098981670956531768) (lf 16980484285) (lf 16980484285))) (node (node (lf 720655664502898824) (lf 1080981571400237142) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9224227824150619963546) (lf 1116992771199696950) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315693637) (lf 129755190755384) (lf 7315693637) (lf 7315693637)) (lf 3277077)) (node (node (lf 10805780629) (lf 783709903146827800) (lf 10805780629) (lf 10805780629)) (node (lf 1630279) (lf 16643981388) (lf 1630279) (lf 1630279)) (node (lf 7449731119) (lf 8560090965708674318344) (lf 7449731119) (lf 7449731119)) (lf 3211591)) (node (node (lf 8191210140627507527822) (lf 9150404801462079504412) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 53331750395921) (lf 1044909887320743944) (lf 53331750395921) (lf 53331750395921)) (node (lf 1135043461982863572) (lf 7674737338654227218470) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 3449251)))) (node (node (node (node (lf 155659) (lf 107212047745040) (lf 155659) (lf 155659)) (node (lf 417827) (lf 136349911810076) (lf 417827) (lf 417827)) (node (lf 102157552558725185994768402) (lf 1098983321835044876) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 113643749955258445950943288) (lf 134152364916786) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 42334217674757) (lf 981891933365026870) (lf 42334217674757) (lf 42334217674757)) (node (lf 102816619585683) (lf 864786791067549742) (lf 102816619585683) (lf 102816619585683)) (node (lf 16846119115) (lf 14966816828) (lf 16846119115) (lf 16846119115)) (node (lf 2023615) (lf 7674728343549600366652) (lf 2023615) (lf 2023615))) (node (node (lf 14161436819) (lf 1080943082922672144) (lf 14161436819) (lf 14161436819)) (node (lf 12953559197) (lf 131953878499386) (lf 12953559197) (lf 12953559197)) (node (lf 1621357445551800420) (lf 945864779774967878) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3326247)) (node (node (lf 15944730714125) (lf 864774696439644184) (lf 15944730714125) (lf 15944730714125)) (node (lf 99740291233317385788735498) (lf 138555109113976) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192074449) (lf 127552744914956) (lf 132507192074449) (lf 132507192074449)) (lf 3342675))) (node (node (node (lf 1006706695) (lf 13087473688) (lf 1006706695) (lf 1006706695)) (node (lf 15637733513) (lf 954863182198259756) (lf 15637733513) (lf 15637733513)) (node (lf 8929206034056095482002) (lf 909808494965243924) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599027) (lf 134153036005436) (lf 16980599027) (lf 16980599027))) (node (node (lf 5301739535) (lf 1597516) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407757334) (lf 8855392014166615818286) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778331) (lf 15570821224) (lf 778331) (lf 778331)) (node (lf 17249050865) (lf 9003074068540780544074) (lf 17249050865) (lf 17249050865))) (node (node (lf 14295441557) (lf 9150666003643397701648) (lf 14295441557) (lf 14295441557)) (node (lf 11806208975238779568160) (lf 119859653066816) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040943819) (lf 1004418179583852624) (lf 16040943819) (lf 16040943819)) (lf 3424567)) (node (node (lf 103914386137229) (lf 954846689524023320) (lf 103914386137229) (lf 103914386137229)) (node (lf 44535388872717) (lf 1135020364117311566) (lf 44535388872717) (lf 44535388872717)) (node (lf 16577896691) (lf 9002893890470824935436) (lf 16577896691) (lf 16577896691)) (lf 3162467))) (node (node (node (lf 1122313) (lf 1080971123422527516) (lf 1122313) (lf 1122313)) (node (lf 33538124898317) (lf 1080969471201902636) (lf 33538124898317) (lf 33538124898317)) (node (lf 16443416773) (lf 909818390569893926) (lf 16443416773) (lf 16443416773)) (node (lf 139105067245805) (lf 134153975529546) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 82209907356971112272592904) (lf 138551552344140) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 94902964506261946789871642) (lf 8855301946572114755638) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 106994141370981130044981282) (lf 107764957872184) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211529)) (node (node (lf 14429905047) (lf 10200907800) (lf 14429905047) (lf 14429905047)) (node (lf 1630403) (lf 981890278326222912) (lf 1630403) (lf 1630403)) (node (lf 110016824868412175078228012) (lf 97865662087176) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3440961)) (node (node (lf 1319063) (lf 85768349777948) (lf 1319063) (lf 1319063)) (node (lf 8191291231262545068174) (lf 666607518017028104) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13724936103172250681428) (lf 127553281785876) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3408241))) (node (node (node (lf 9597722763) (lf 878304193596047406) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971407) (lf 1080980466318344236) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430150809) (lf 909832139498405930) (lf 14430150809) (lf 14430150809)) (node (lf 1056863) (lf 909835981346619448) (lf 1056863) (lf 1056863))) (node (node (lf 936836693155233928) (lf 1135026965952036954) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 35738222026781) (lf 9150539923744552026166) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047274567) (lf 891817742196850748) (lf 7047274567) (lf 7047274567)) (lf 3490073)) (node (node (lf 1269787) (lf 9150368770466037219352) (lf 1269787) (lf 1269787)) (node (lf 12027736550504384708614) (lf 131955220676686) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194319) (lf 9002920909869565952008) (lf 16175194319) (lf 16175194319)) (lf 3162443)) (node (node (lf 6509830173) (lf 7822257242551085383708) (lf 6509830173) (lf 6509830173)) (node (lf 12396644407632502292496) (lf 1004384090159480844) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7986667575) (lf 107763548586026) (lf 7986667575) (lf 7986667575)) (lf 3219847)))) (node (node (node (node (lf 1597575) (lf 13087408144) (lf 1597575) (lf 1597575)) (node (lf 10847144907794593103878) (lf 9298113862040845713436) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410953392339) (lf 765693306889125908) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130793) (lf 13556596792) (lf 16712130793) (lf 16712130793))) (node (node (lf 81000834017446539126980612) (lf 1135014320695902262) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16443220147) (lf 11677564974) (lf 16443220147) (lf 16443220147)) (node (lf 16980336853) (lf 13289119814) (lf 16980336853) (lf 16980336853)) (node (lf 2105473) (lf 9002920938456868274236) (lf 2105473) (lf 2105473))) (node (node (lf 46731190509587) (lf 105562780467216) (lf 46731190509587) (lf 46731190509587)) (node (lf 1135012671898730652) (lf 1080966172667117626) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16712016103) (lf 1062972120894373958) (lf 16712016103) (lf 16712016103)) (lf 3457325)) (node (node (lf 10477894764999764770828) (lf 8855301930079440338968) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1053962173398212802) (lf 1080980466318344268) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 141303419314385) (lf 909804095509299212) (lf 141303419314385) (lf 141303419314385)) (lf 3359067))) (node (node (node (lf 2617434119) (lf 1135014318682636312) (lf 2617434119) (lf 2617434119)) (node (lf 32438747504683) (lf 864793387331960876) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327135158293) (lf 1004418175557320724) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315739) (lf 115461874925636) (lf 16846315739) (lf 16846315739))) (node (node (lf 5301985295) (lf 14631329882) (lf 5301985295) (lf 5301985295)) (node (lf 1107989974220161174) (lf 9150666020136072118318) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827031) (lf 15838576735) (lf 1827031) (lf 1827031)) (lf 17248952513)) (node (node (lf 1677910035) (lf 6862891440528599253016) (lf 1677910035) (lf 1677910035)) (node (lf 11806492703664705568800) (lf 138551351017536) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15772246187) (lf 1044950569250971730) (lf 15772246187) (lf 15772246187)) (lf 3277113)) (node (node (lf 6936696433977169445004) (lf 954846690329395224) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 44535523139655) (lf 1135024762163822678) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880243) (lf 9002920912068589207564) (lf 16577880243) (lf 16577880243)) (lf 3342691))) (node (node (node (lf 1188963496839159814) (lf 107214597963820) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1351139265865949226) (lf 13825065004) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 134704470204565) (lf 1044957720237375526) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980598973) (lf 134154378182736) (lf 16980598973) (lf 16980598973))) (node (node (lf 10035389081661512712200) (lf 113262784675918) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 103916399583387) (lf 113261912113206) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990891) (lf 111063492804664) (lf 1990891) (lf 1990891)) (lf 3178765)) (node (node (lf 31337759285257) (lf 83569326522392) (lf 31337759285257) (lf 31337759285257)) (node (lf 11953940565911115702338) (lf 9150666030031676768320) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 16108069098) (lf 114358336749576) (lf 16108069098) (lf 16108069098)) (lf 3547567)) (node (node (lf 1269911) (lf 783712102170083356) (lf 1269911) (lf 1269911)) (node (lf 1712209) (lf 12818907144) (lf 1712209) (lf 1712209)) (node (lf 139104933028083) (lf 11140530214) (lf 139104933028083) (lf 139104933028083)) (lf 3539313))) (node (node (node (lf 11476787339) (lf 954870335063883822) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664227982) (lf 131948912312364) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14363033752) (lf 945860936517435434) (lf 14363033752) (lf 14363033752)) (node (lf 909407) (lf 1098987168514752568) (lf 909407) (lf 909407))) (node (node (lf 1812111379) (lf 1117024662070427760) (lf 1812111379) (lf 1812111379)) (node (lf 68723570860061) (lf 9150666024534118629430) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577798375) (lf 1004411581708681284) (lf 16577798375) (lf 16577798375)) (lf 3490077)) (node (node (lf 3959644171) (lf 819738700165857304) (lf 3959644171) (lf 3959644171)) (node (lf 1035945575865442498) (lf 131955623329876) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911055) (lf 81373255860236) (lf 16040911055) (lf 16040911055)) (lf 3359055)) (node (node (lf 4362346513) (lf 9297996768450533867548) (lf 4362346513) (lf 4362346513)) (node (lf 132505178595473) (lf 14966423564) (lf 132505178595473) (lf 132505178595473)) (node (lf 16712130743) (lf 129753781469226) (lf 16712130743) (lf 16712130743)) (lf 3441021)))) (node (node (node (node (lf 106662426919046) (lf 981891930814890000) (lf 106662426919046) (lf 106662426919046)) (node (lf 15503581351) (lf 9298239962830412316700) (lf 15503581351) (lf 15503581351)) (node (lf 133604958691475) (lf 801722103908155412) (lf 133604958691475) (lf 133604958691475)) (node (lf 1153058410315284712) (lf 15838576696) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 85771571798154) (lf 963877535123947578) (lf 85771571798154) (lf 85771571798154)) (node (lf 1548437) (lf 11677728814) (lf 1548437) (lf 1548437)) (node (lf 16913219796) (lf 13556768842) (lf 16913219796) (lf 16913219796)) (node (lf 8658067521) (lf 7748542345840383574084) (lf 8658067521) (lf 8658067521))) (node (node (lf 10182981044251920580612) (lf 116557896908816) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 516151) (lf 1080966172667281466) (lf 516151) (lf 516151)) (node (lf 7449976939) (lf 945866978798223434) (lf 7449976939) (lf 7449976939)) (lf 3506479)) (node (node (lf 10478020867438799912972) (lf 113259898847256) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 8634058124478159274122) (lf 136347495694412) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1153054011731837136) (lf 1098955282677432332) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3318163))) (node (node (node (lf 11208302727) (lf 878304192388087836) (lf 11208302727) (lf 11208302727)) (node (lf 90068884532266470469812234) (lf 102261024309292) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 14295916741) (lf 1062972117538930708) (lf 14295916741) (lf 14295916741)) (node (lf 16846119099) (lf 114362497499206) (lf 16846119099) (lf 16846119099))) (node (node (lf 13892722831) (lf 16913031292) (lf 13892722831) (lf 13892722831)) (node (lf 66524816023607) (lf 7822257256844736544822) (lf 66524816023607) (lf 66524816023607)) (node (lf 1585337444088922144) (lf 882803389875388466) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3219847)) (node (node (lf 10268893331) (lf 702645111196188696) (lf 10268893331) (lf 10268893331)) (node (lf 1153027620231151776) (lf 105559559340096) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 68727060930637) (lf 1062977068226936936) (lf 68727060930637) (lf 68727060930637)) (lf 3440955)) (node (node (lf 778273) (lf 1080947480969609240) (lf 778273) (lf 778273)) (node (lf 131405666967755) (lf 1135039055815114848) (lf 131405666967755) (lf 131405666967755)) (node (lf 9224480056519836713138) (lf 97866467393556) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3309929))) (node (node (node (lf 10268844169) (lf 113262784528428) (lf 10268844169) (lf 10268844169)) (node (lf 25841409253391) (lf 16107044908) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134471) (lf 12819185706) (lf 14430134471) (lf 14430134471)) (node (lf 141304224653501) (lf 134155988795496) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 88520417976457) (lf 116561319559252) (lf 88520417976457) (lf 88520417976457)) (node (lf 138001260044443) (lf 131953610063926) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315726437) (lf 115461539381304) (lf 7315726437) (lf 7315726437)) (lf 3490065)) (node (node (lf 10330428900450345598984) (lf 6715398552731947221016) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 97926681115943859833552900) (lf 14227767372) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7584211023) (lf 7305712368694143107080) (lf 7584211023) (lf 7584211023)) (lf 3260741)) (node (node (lf 1237135) (lf 6863008536317934354460) (lf 1237135) (lf 1237135)) (node (lf 62128917192783) (lf 909801897895477256) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104933028053) (lf 114360350015526) (lf 139104933028053) (lf 139104933028053)) (lf 3277173))) (node (node (node (lf 13624500363) (lf 1080971124630487086) (lf 13624500363) (lf 13624500363)) (node (lf 11289920815357227327522) (lf 1135043453861691436) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 16644735128) (lf 1099000916034355242) (lf 16644735128) (lf 16644735128)) (node (lf 2105583) (lf 1098989367538040888) (lf 2105583) (lf 2105583))) (node (node (lf 10134659219) (lf 7084234350616960499728) (lf 10134659219) (lf 10134659219)) (node (lf 68723570745373) (lf 7822284280641524072506) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040911015) (lf 945863680263340100) (lf 16040911015) (lf 16040911015)) (lf 3440927)) (node (node (lf 12550643867) (lf 7084387477402337886232) (lf 12550643867) (lf 12550643867)) (node (lf 8486466157489704943750) (lf 14630518874) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974385) (lf 6567806579146423091212) (lf 1974385) (lf 1974385)) (lf 3178833)) (node (node (lf 10805813393) (lf 864776896805077020) (lf 10805813393) (lf 10805813393)) (node (lf 131955422773392) (lf 891817738975625228) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577781943) (lf 11945836594) (lf 16577781943) (lf 16577781943)) (lf 3408255))))) (node (node (node (node (node (lf 155653) (lf 1597475) (lf 155653) (lf 155653)) (node (lf 864779649611399312) (lf 113260167282716) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 47834460741651) (lf 1004418175020449804) (lf 47834460741651) (lf 47834460741651)) (node (lf 66528306077753) (lf 115460666966066) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 42333143965709) (lf 107214598144054) (lf 42333143965709) (lf 42333143965709)) (node (lf 16308953267) (lf 9150422825756193669166) (lf 16308953267) (lf 16308953267)) (node (lf 14698569931) (lf 1826872) (lf 14698569931) (lf 14698569931)) (node (lf 2056383) (lf 1062977062656868408) (lf 2056383) (lf 2056383))) (node (node (lf 14161207443) (lf 9664036880) (lf 14161207443) (lf 14161207443)) (node (lf 12685107357) (lf 12482871354) (lf 12685107357) (lf 12685107357)) (node (lf 1908841) (lf 1062972120760156228) (lf 1908841) (lf 1908841)) (lf 3211559)) (node (node (lf 14698111115) (lf 9150422813661565763608) (lf 14698111115) (lf 14698111115)) (node (lf 99739700883462732043010058) (lf 16912449632) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13577380161132323209296) (lf 108861046964236) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3227987))) (node (node (node (lf 4630618117) (lf 878287699444989976) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981531652230) (lf 864791188308672556) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8043744303020015894674) (lf 1004410478975811604) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8255332411) (lf 114361826410556) (lf 8255332411) (lf 8255332411))) (node (node (lf 1140973579) (lf 12885450816) (lf 1140973579) (lf 1140973579)) (node (lf 31339772796967) (lf 95663954690094) (lf 31339772796967) (lf 31339772796967)) (node (lf 16913170588) (lf 14094426194) (lf 16913170588) (lf 16913170588)) (node (lf 8657969217) (lf 9003056050843736145988) (lf 8657969217) (lf 8657969217))) (node (node (lf 10537312403) (lf 954842291477512208) (lf 10537312403) (lf 10537312403)) (node (lf 1564847) (lf 113262583201856) (lf 1564847) (lf 1564847)) (node (lf 16846266603) (lf 1098989372571549770) (lf 16846266603) (lf 16846266603)) (lf 3309875)) (node (node (lf 10805813397) (lf 131951596797976) (lf 10805813397) (lf 10805813397)) (node (lf 42336231399437) (lf 954876377143345230) (lf 42336231399437) (lf 42336231399437)) (node (lf 7852679219) (lf 7453367388276404027404) (lf 7852679219) (lf 7852679219)) (lf 3490145))) (node (node (node (lf 13355901063) (lf 963877533110681628) (lf 13355901063) (lf 13355901063)) (node (lf 128654538793098) (lf 954868679756480556) (lf 128654538793098) (lf 128654538793098)) (node (lf 1745093) (lf 882796792805621798) (lf 1745093) (lf 1745093)) (node (lf 114852675792889672658419772) (lf 115462277578826) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 13892968591) (lf 13087014988) (lf 13892968591) (lf 13892968591)) (node (lf 1531963) (lf 7822284278442500816950) (lf 1531963) (lf 1531963)) (node (lf 827427) (lf 1062972119552196658) (lf 827427) (lf 827427)) (lf 3482023)) (node (node (lf 14429642899) (lf 819738698689380376) (lf 14429642899) (lf 14429642899)) (node (lf 614467) (lf 954868680561950784) (lf 614467) (lf 614467)) (node (lf 110016824881924623630630988) (lf 76974940848136) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3350935)) (node (node (lf 778255) (lf 10469343260) (lf 778255) (lf 778255)) (node (lf 113813078204559) (lf 115461539487826) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528306045013) (lf 111060607123476) (lf 66528306045013) (lf 66528306045013)) (lf 3211631))) (node (node (node (lf 5033271307) (lf 131954482479148) (lf 5033271307) (lf 5033271307)) (node (lf 11142328850567594819598) (lf 136347495530540) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804116164807) (lf 1004406082405629994) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513900345131196) (lf 909834881834975288) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7674566190327676371080) (lf 1135024766928781398) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 9224227823600260169882) (lf 1135007169977614390) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564549) (lf 129749620613176) (lf 7852564549) (lf 7852564549)) (lf 3293461)) (node (node (lf 10268876937) (lf 8043564126041450856472) (lf 10268876937) (lf 10268876937)) (node (lf 12027736550504854511682) (lf 16912449612) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 110620845065368920025317422) (lf 891787497708126216) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3227975)) (node (node (lf 2214830105) (lf 7084387479601361141788) (lf 2214830105) (lf 2214830105)) (node (lf 62127843418129) (lf 1062924286098661384) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023543) (lf 97867943788586) (lf 2023543) (lf 2023543)) (lf 3506553)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878297594512916496) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 138548935098396) (lf 1368103) (lf 1368103)) (node (lf 102158438002440724053245970) (lf 1099000914021089292) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13872528070710259515448) (lf 12616958008) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 42334217805837) (lf 107214598307894) (lf 42334217805837) (lf 42334217805837)) (node (lf 1089973376620322962) (lf 864786792409727022) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14698504347) (lf 13154902084) (lf 14698504347) (lf 14698504347)) (node (lf 1958111) (lf 8707746011679214305340) (lf 1958111) (lf 1958111))) (node (node (lf 7748434236364146507923) (lf 95667175669776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16980123837) (lf 136351925076026) (lf 16980123837) (lf 16980123837)) (node (lf 1621361843598311524) (lf 1044943978019749958) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3162411)) (node (node (lf 33537051025429) (lf 7600923333064909127704) (lf 33537051025429) (lf 33537051025429)) (node (lf 129207314800843) (lf 113256140750924) (lf 129207314800843) (lf 129207314800843)) (node (lf 141303419347177) (lf 129751768203276) (lf 141303419347177) (lf 141303419347177)) (lf 3490133))) (node (node (node (lf 1543577607) (lf 107212584878104) (lf 1543577607) (lf 1543577607)) (node (lf 1908873) (lf 100062001020972) (lf 1908873) (lf 1908873)) (node (lf 1744981) (lf 936830092729516052) (lf 1744981) (lf 1744981)) (node (lf 16980599019) (lf 108864805060676) (lf 16980599019) (lf 16980599019))) (node (node (lf 5301723147) (lf 13826023502) (lf 5301723147) (lf 5301723147)) (node (lf 135801968418983) (lf 9298113871936450363438) (lf 135801968418983) (lf 135801968418983)) (node (lf 778327) (lf 15570108511) (lf 778327) (lf 778327)) (node (lf 17249050817) (lf 9003074085033454960744) (lf 17249050817) (lf 17249050817))) (node (node (lf 14295474325) (lf 702645107706527768) (lf 14295474325) (lf 14295474325)) (node (lf 11806492703664705601592) (lf 12885688384) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040943787) (lf 1044949469739343952) (lf 16040943787) (lf 16040943787)) (lf 3522871)) (node (node (lf 10537312397) (lf 1080947480969445400) (lf 10537312397) (lf 10537312397)) (node (lf 59928820162573) (lf 9150666037728258162766) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846332147) (lf 7674755338759085572108) (lf 16846332147) (lf 16846332147)) (lf 3195235))) (node (node (node (lf 9739988966106397196292) (lf 1116999920441557020) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 59927477723179) (lf 1116998268757737516) (lf 59927477723179) (lf 59927477723179)) (node (lf 14295802005) (lf 936839988334166054) (lf 14295802005) (lf 14295802005)) (node (lf 16980599029) (lf 115462680232016) (lf 16980599029) (lf 16980599029))) (node (node (lf 10035389073414974177288) (lf 954876383787122766) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 94905178124558541550665754) (lf 9150449851752004452406) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925351) (lf 107758515421240) (lf 1925351) (lf 1925351)) (lf 3260681)) (node (node (lf 7896026202252887867526) (lf 83567984345112) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1663171) (lf 9150566950839874437184) (lf 1663171) (lf 1663171)) (node (lf 139104396091627) (lf 9127264264) (lf 139104396091627) (lf 139104396091627)) (lf 3473729)) (node (node (lf 1319055) (lf 1080949679992438812) (lf 1319055) (lf 1319055)) (node (lf 8781650092566125297806) (lf 1004384089891045384) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13724918087124272316500) (lf 129752305074196) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3457393))) (node (node (node (lf 10403029131) (lf 13087653934) (lf 10403029131) (lf 10403029131)) (node (lf 855780147877691534) (lf 1135023662652096556) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16711868569) (lf 909820589593149482) (lf 16711868569) (lf 16711868569)) (node (lf 1007735) (lf 936857579513495608) (lf 1007735) (lf 1007735))) (node (node (lf 936836693155217544) (lf 131954482479200) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 68723839311931) (lf 9298113876334496874550) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047274535) (lf 909830485197799484) (lf 7047274535) (lf 7047274535)) (lf 3375389)) (node (node (lf 3959660571) (lf 9297942723055982067736) (lf 3959660571) (lf 3959660571)) (node (lf 98531217821735768159698950) (lf 136353267253326) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175194287) (lf 9002947931467330224136) (lf 16175194287) (lf 16175194287)) (lf 3195211)) (node (node (lf 2214797329) (lf 837755299040804892) (lf 2214797329) (lf 2214797329)) (node (lf 12396716465226540220432) (lf 9395757068) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16712130803) (lf 114360618450986) (lf 16712130803) (lf 16712130803)) (lf 3375485)))) (node (node (node (node (lf 1204363) (lf 107212048007184) (lf 1204363) (lf 1204363)) (node (lf 10847144912192639614982) (lf 981870487116922908) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 133605092925651) (lf 12819005460) (lf 133605092925651) (lf 133605092925651)) (node (lf 17249018101) (lf 13959299128) (lf 17249018101) (lf 17249018101))) (node (node (lf 81000834017453136196747268) (lf 13087752250) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1466517) (lf 113261375242286) (lf 1466517) (lf 1466517)) (node (lf 14698586269) (lf 13288333382) (lf 14698586269) (lf 14698586269)) (node (lf 8658067577) (lf 7748569363040101335100) (lf 8658067577) (lf 8658067577))) (node (node (lf 46731190542357) (lf 864770299735310352) (lf 46731190542357) (lf 46731190542357)) (node (lf 1564735) (lf 1135009369000869946) (lf 1564735) (lf 1564735)) (node (lf 16712081641) (lf 1098987173548294214) (lf 16712081641) (lf 16712081641)) (lf 3359023)) (node (node (lf 10478020867438799962132) (lf 9150449835259330035736) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 981897982089117834) (lf 1117009263874179148) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 9445818464107210014928) (lf 936825693676175372) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3391835))) (node (node (node (lf 4765048839) (lf 107212853051420) (lf 4765048839) (lf 4765048839)) (node (lf 25841543503883) (lf 12482723884) (lf 25841543503883) (lf 25841543503883)) (node (lf 64327135043605) (lf 1044940126843371540) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315707) (lf 127556503011396) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731956875) (lf 1597536) (lf 9731956875) (lf 9731956875)) (node (lf 1107989974220062870) (lf 9298239972726016966702) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827023) (lf 16376127604) (lf 1827023) (lf 1827023)) (lf 3162371)) (node (node (lf 3691192343) (lf 7084252369413516525592) (lf 3691192343) (lf 3691192343)) (node (lf 106115624304800) (lf 927847081589702720) (lf 106115624304800) (lf 106115624304800)) (node (lf 9224444023324234301610) (lf 1062964968028889170) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309881)) (node (node (lf 270363) (lf 9150539907251877609496) (lf 270363) (lf 270363)) (node (lf 100949364644900102929465358) (lf 1080983764853325914) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846315731) (lf 8707800028486463782924) (lf 16846315731) (lf 16846315731)) (lf 3178857))) (node (node (node (lf 1188963496839159812) (lf 107214866432044) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 11068532865973856059404) (lf 14227767340) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1761367) (lf 1062940778773078054) (lf 1761367) (lf 1761367)) (node (lf 141304224719085) (lf 129756465823826) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 79724190736521) (lf 1080977173353726030) (lf 79724190736521) (lf 79724190736521)) (node (lf 138001394393259) (lf 116560447045686) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925315) (lf 111057050353720) (lf 1925315) (lf 1925315)) (lf 3326221)) (node (node (lf 31338296188937) (lf 1080947480969183256) (lf 31338296188937) (lf 31338296188937)) (node (lf 11953868503918561476612) (lf 9298239982621621616704) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16913375466) (lf 127552476479496) (lf 16913375466) (lf 16913375466)) (lf 3178821)) (node (node (lf 1269903) (lf 7822203199355556839452) (lf 1269903) (lf 1269903)) (node (lf 53331750412365) (lf 9127583752) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712114419) (lf 103365233573926) (lf 16712114419) (lf 16712114419)) (lf 3178869))) (node (node (node (lf 13624270987) (lf 963877534318641198) (lf 13624270987) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 136347495694380) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 136353804877976) (lf 1004418177033715754) (lf 136353804877976) (lf 136353804877976)) (node (lf 115457138689183988937637950) (lf 936859778536783928) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3422724115) (lf 1135039060579942512) (lf 3422724115) (lf 3422724115)) (node (lf 35738221912093) (lf 9298239977124063477814) (lf 35738221912093) (lf 35738221912093)) (node (lf 15638257863) (lf 909834883244310596) (lf 15638257863) (lf 15638257863)) (lf 3522845)) (node (node (lf 6107389979) (lf 8043600154838469885976) (lf 6107389979) (lf 6107389979)) (node (lf 963883583311200390) (lf 136353669906516) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911023) (lf 6272640659568023879692) (lf 16040911023) (lf 16040911023)) (lf 3408207)) (node (node (lf 6509830161) (lf 105563585773596) (lf 6509830161) (lf 6509830161)) (node (lf 16107839694) (lf 105012756152332) (lf 16107839694) (lf 16107839694)) (node (lf 16577880279) (lf 134151828045866) (lf 16577880279) (lf 16577880279)) (lf 3539325)))) (node (node (node (node (lf 872488965) (lf 107212048171024) (lf 872488965) (lf 872488965)) (node (lf 12282290311) (lf 11677319212) (lf 12282290311) (lf 12282290311)) (node (lf 133605361377491) (lf 105013293023252) (lf 133605361377491) (lf 133605361377491)) (node (lf 2056315) (lf 16375513144) (lf 2056315) (lf 2056315))) (node (node (lf 9664831626) (lf 107214866743354) (lf 9664831626) (lf 9664831626)) (node (lf 2007229) (lf 131953073193006) (lf 2007229) (lf 2007229)) (node (lf 14631469212) (lf 14966931530) (lf 14631469212) (lf 14631469212)) (node (lf 8658034801) (lf 8707773037675025088580) (lf 8658034801) (lf 8658034801))) (node (node (lf 10182981046450943836164) (lf 9664462864) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 516143) (lf 1116994970223116346) (lf 516143) (lf 516143)) (node (lf 7315742795) (lf 1004418179181199434) (lf 7315742795) (lf 7315742795)) (lf 3522863)) (node (node (lf 86322065875085) (lf 116558433779736) (lf 86322065875085) (lf 86322065875085)) (node (lf 44535388921925) (lf 138546787385420) (lf 44535388921925) (lf 44535388921925)) (node (lf 1153054011731804368) (lf 7231970430594467725324) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3375457))) (node (node (node (lf 13355786375) (lf 13087506460) (lf 13355786375) (lf 13355786375)) (node (lf 102816082649227) (lf 1080966172666970156) (lf 102816082649227) (lf 102816082649227)) (node (lf 16443416787) (lf 1099000914557960212) (lf 16443416787) (lf 16443416787)) (node (lf 2072701) (lf 127556637229126) (lf 2072701) (lf 2072701))) (node (node (lf 11745222795) (lf 113262784528460) (lf 11745222795) (lf 11745222795)) (node (lf 66524279136281) (lf 9150422830154240180278) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450596896) (lf 1004410480989077554) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3260675)) (node (node (lf 10268893319) (lf 8855139800492854706200) (lf 10268893319) (lf 10268893319)) (node (lf 140750441922720) (lf 1080969471202000960) (lf 140750441922720) (lf 140750441922720)) (node (lf 68727060930605) (lf 1062977062656868447) (lf 68727060930605) (lf 68727060930605)) (lf 3473723)) (node (node (lf 221207) (lf 1116976278525444120) (lf 221207) (lf 221207)) (node (lf 114912858300559) (lf 9298276037806919712880) (lf 114912858300559) (lf 114912858300559)) (node (lf 2007157) (lf 9932570644) (lf 2007157) (lf 2007157)) (lf 3342697))) (node (node (node (lf 83572548509830) (lf 116561319460908) (lf 83572548509830) (lf 83572548509830)) (node (lf 61026049777679) (lf 16643981356) (lf 61026049777679) (lf 61026049777679)) (node (lf 16577650899) (lf 11409285162) (lf 16577650899) (lf 16577650899)) (node (lf 17249050813) (lf 134156257230956) (lf 17249050813) (lf 17249050813))) (node (node (lf 114908697043081) (lf 1080980471888609364) (lf 114908697043081) (lf 114908697043081)) (node (lf 7010609527555859234970) (lf 136351656640566) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852597349) (lf 122609640030264) (lf 7852597349) (lf 7852597349)) (lf 3522833)) (node (node (lf 10330428900450345582600) (lf 6862972505321892069400) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1614018) (lf 14630469708) (lf 1614018) (lf 1614018)) (node (lf 7584210991) (lf 7453286321284087955464) (lf 7584210991) (lf 7584210991)) (lf 3293509)) (node (node (lf 1564823) (lf 7084369465202851627036) (lf 1564823) (lf 1564823)) (node (lf 53331750412305) (lf 945830694914506760) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980582645) (lf 129753513033766) (lf 16980582645) (lf 16980582645)) (lf 3309941))) (node (node (node (lf 7453250302387237781643) (lf 1135014320159031342) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11289920813158002606098) (lf 7084369475098456277038) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1794139) (lf 12819251250) (lf 1794139) (lf 1794139)) (node (lf 2105567) (lf 945870276460675128) (lf 2105567) (lf 2105567))) (node (node (lf 10403094675) (lf 83572547584016) (lf 10403094675) (lf 10403094675)) (node (lf 11658900736126696767532) (lf 864793389479493690) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 16577781959) (lf 1004418178778546244) (lf 16577781959) (lf 16577781959)) (lf 3473695)) (node (node (lf 14698127515) (lf 102264782405656) (lf 14698127515) (lf 14698127515)) (node (lf 50033081294923) (lf 131956025983066) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129856946281) (lf 97865930522636) (lf 62129856946281) (lf 62129856946281)) (lf 3211601)) (node (node (lf 12953329821) (lf 8855301932278463594524) (lf 12953329821) (lf 12953329821)) (node (lf 131955422773392) (lf 891789698409218060) (lf 131955422773392) (lf 131955422773392)) (node (lf 16577650871) (lf 103366038880306) (lf 16577650871) (lf 16577650871)) (lf 3506559))))) (node (node (node (node (node (lf 286725) (lf 878285499884830736) (lf 286725) (lf 286725)) (node (lf 319523) (lf 10469769244) (lf 319523) (lf 319523)) (node (lf 63228026216531) (lf 1044912086343999500) (lf 63228026216531) (lf 63228026216531)) (node (lf 70926621024313) (lf 127555295051826) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 42334217707533) (lf 927848737836482614) (lf 42334217707533) (lf 42334217707533)) (node (lf 12550824083) (lf 9297996778346138517550) (lf 12550824083) (lf 12550824083)) (node (lf 16846119123) (lf 12819333180) (lf 16846119123) (lf 16846119123)) (node (lf 2023663) (lf 1099005860212703288) (lf 2023663) (lf 2023663))) (node (node (lf 12013756563) (lf 79169937834000) (lf 12013756563) (lf 12013756563)) (node (lf 16980091067) (lf 116560715481146) (lf 16980091067) (lf 16980091067)) (node (lf 66528037642341) (lf 1099000917779185732) (lf 66528037642341) (lf 66528037642341)) (lf 3260711)) (node (node (lf 14698373275) (lf 9297996766251510611992) (lf 14698373275) (lf 14698373275)) (node (lf 99740291179273090748661770) (lf 136355548954736) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192107241) (lf 111060070252556) (lf 132507192107241) (lf 132507192107241)) (lf 3277139))) (node (node (node (lf 4630683653) (lf 878301993096364056) (lf 4630683653) (lf 4630683653)) (node (lf 1368201) (lf 12214255660) (lf 1368201) (lf 1368201)) (node (lf 8929188018558074372242) (lf 891817739512496148) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8255266907) (lf 127555966140476) (lf 8255266907) (lf 8255266907))) (node (node (lf 1140973575) (lf 13087801408) (lf 1140973575) (lf 1140973575)) (node (lf 65424633258007) (lf 1135002771931103278) (lf 65424633258007) (lf 65424633258007)) (node (lf 1826911) (lf 14093639762) (lf 1826911) (lf 1826911)) (node (lf 8657838145) (lf 9003074065242245660740) (lf 8657838145) (lf 8657838145))) (node (node (lf 14295408787) (lf 1116971880478769168) (lf 14295408787) (lf 14295408787)) (node (lf 1581121) (lf 116561118134336) (lf 1581121) (lf 1581121)) (node (lf 15906726091) (lf 1099000918181838922) (lf 15906726091) (lf 15906726091)) (lf 3326259)) (node (node (lf 103914654638221) (lf 136349643374616) (lf 103914654638221) (lf 103914654638221)) (node (lf 59928551710733) (lf 1080977167783559246) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986896979) (lf 7674728317161321299980) (lf 7986896979) (lf 7986896979)) (lf 3514795))) (node (node (node (lf 13356032135) (lf 981891931620196380) (lf 13356032135) (lf 13356032135)) (node (lf 128655344099466) (lf 981890277923356716) (lf 128655344099466) (lf 128655344099466)) (node (lf 2007253) (lf 1004410480183771174) (lf 2007253) (lf 2007253)) (node (lf 14020102025499227619388) (lf 127556905664586) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1187857) (lf 131954482479180) (lf 1187857) (lf 1187857)) (node (lf 33539064487979) (lf 8043645207327418089526) (lf 33539064487979) (lf 33539064487979)) (node (lf 876647) (lf 1099000916571226162) (lf 876647) (lf 876647)) (lf 3383707)) (node (node (lf 12282159239) (lf 837753097467297816) (lf 12282159239) (lf 12282159239)) (node (lf 680003) (lf 9150539929242110165056) (lf 680003) (lf 680003)) (node (lf 110016824881924623630630956) (lf 9002641686692668473352) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3375425)) (node (node (lf 86441664369572614215221262) (lf 85767007600668) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 131405532684431) (lf 129755190755423) (lf 131405532684431) (lf 131405532684431)) (node (lf 112434676557187077582389332) (lf 114359142055956) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3285391))) (node (node (node (lf 2885804043) (lf 138551552344108) (lf 2885804043) (lf 2885804043)) (node (lf 96218744414351) (lf 138546787221548) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798001593970114710) (lf 882798991828877354) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056891) (lf 936856480001851448) (lf 1056891) (lf 1056891))) (node (node (lf 936828446616682632) (lf 119859854442586) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1548349) (lf 9150512902146787754038) (lf 1548349) (lf 1548349)) (node (lf 1892455) (lf 134155384815672) (lf 1892455) (lf 1892455)) (lf 3326229)) (node (node (lf 10805780617) (lf 783709904489005080) (lf 10805780617) (lf 10805780617)) (node (lf 12027664488512300269574) (lf 116562057658446) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175194347) (lf 9002893888271801679880) (lf 16175194347) (lf 16175194347)) (lf 3293511)) (node (node (lf 2214830097) (lf 102265050841116) (lf 2214830097) (lf 2214830097)) (node (lf 62128917192721) (lf 1099000913752653832) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147479) (lf 11408965674) (lf 8121147479) (lf 8121147479)) (lf 3539321)))) (node (node (node (node (lf 1138823) (lf 878301992559493136) (lf 1138823) (lf 1138823)) (node (lf 56628540137479) (lf 8855392004271011168284) (lf 56628540137479) (lf 56628540137479)) (node (lf 102158438020455122562727954) (lf 747678908379611156) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872528070710259417144) (lf 13153894456) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 80999653353768227677749252) (lf 1080971125167358006) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1548467) (lf 8855301942174068244526) (lf 1548467) (lf 1548467)) (node (lf 138003407855819) (lf 13154115652) (lf 138003407855819) (lf 138003407855819)) (node (lf 1958079) (lf 9002893916859104002108) (lf 1958079) (lf 1958079))) (node (node (lf 1220629) (lf 100065222246416) (lf 1220629) (lf 1220629)) (node (lf 139101174472861) (lf 138550948364346) (lf 139101174472861) (lf 139101174472861)) (node (lf 136905372803303) (lf 1062958376529264710) (lf 136905372803303) (lf 136905372803303)) (lf 3375405)) (node (node (lf 33537319477269) (lf 8043645190834743672856) (lf 33537319477269) (lf 33537319477269)) (node (lf 120410416439435) (lf 1117005965339246668) (lf 120410416439435) (lf 120410416439435)) (node (lf 132507057856721) (lf 134149814779916) (lf 132507057856721) (lf 132507057856721)) (lf 3408215))) (node (node (node (lf 2617319431) (lf 107212585041944) (lf 2617319431) (lf 2617319431)) (node (lf 15570616456) (lf 1116992771199516716) (lf 15570616456) (lf 15570616456)) (node (lf 64327135158341) (lf 1004417076045676564) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599003) (lf 111063828348996) (lf 16980599003) (lf 16980599003))) (node (node (lf 3154239495) (lf 14228676692) (lf 3154239495) (lf 3154239495)) (node (lf 855784546461073558) (lf 1080959575597514798) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 778319) (lf 15571083368) (lf 778319) (lf 778319)) (lf 17249018097)) (node (node (lf 954848893111279762) (lf 6420169582758764707864) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 96718788228421268288241696) (lf 131954281152576) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846250187) (lf 1062963868517261392) (lf 16846250187) (lf 16846250187)) (lf 3178809)) (node (node (lf 12684861589) (lf 1116976278525280280) (lf 12684861589) (lf 12684861589)) (node (lf 59928551661581) (lf 981901273442500692) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662547) (lf 7748542315054057996300) (lf 16443662547) (lf 16443662547)) (lf 3260771))) (node (node (node (lf 1188959098322862084) (lf 1135014318951071772) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 59926403964941) (lf 1135012667535654956) (lf 59926403964941) (lf 59926403964941)) (node (lf 16443416725) (lf 1004418176765280294) (lf 16443416725) (lf 16443416725)) (node (lf 16980599021) (lf 127557308317776) (lf 16980599021) (lf 16980599021))) (node (node (lf 10035389081661512728588) (lf 963883583041880142) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 94905178124558541550600218) (lf 9298023804341949300790) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990887) (lf 122608700391480) (lf 1990887) (lf 1990887)) (lf 3293449)) (node (node (lf 1253401) (lf 954846689523761176) (lf 1253401) (lf 1253401)) (node (lf 1728707) (lf 1080969471202164800) (lf 1728707) (lf 1728707)) (node (lf 138554573168874) (lf 103363220307976) (lf 138554573168874) (lf 138554573168874)) (lf 3506497)) (node (node (lf 1564833) (lf 1116978477548273692) (lf 1564833) (lf 1564833)) (node (lf 8781650092566125265038) (lf 747672311309844488) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13724936101522781798484) (lf 134150351650836) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3482023))) (node (node (node (lf 11476770955) (lf 107214061273134) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176664260774) (lf 117654187327532) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16711852185) (lf 936853737262678058) (lf 16711852185) (lf 16711852185)) (node (lf 1007727) (lf 945864778902454328) (lf 1007727) (lf 1007727))) (node (node (lf 1204243) (lf 136352529055840) (lf 1204243) (lf 1204243)) (node (lf 33539064438813) (lf 1080963973644025910) (lf 33539064438813) (lf 33539064438813)) (node (lf 6912794663) (lf 936852082962071612) (lf 6912794663) (lf 6912794663)) (lf 3391773)) (node (node (lf 6107144219) (lf 6863008534118911098904) (lf 6107144219) (lf 6107144219)) (node (lf 127008023109831) (lf 138552290541646) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943823) (lf 9002956938666584981512) (lf 16040943823) (lf 16040943823)) (lf 3244363)) (node (node (lf 4362346521) (lf 8855274910680699322396) (lf 4362346521) (lf 4362346521)) (node (lf 101553901350691461298487312) (lf 12818939916) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16712130791) (lf 115460130095146) (lf 16712130791) (lf 16712130791)) (lf 3391869)))) (node (node (node (node (lf 1597579) (lf 927848735286345744) (lf 1597579) (lf 1597579)) (node (lf 12282355879) (lf 1080949679992864796) (lf 12282355879) (lf 12282355879)) (node (lf 118211795902611) (lf 9932890132) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712114409) (lf 14093533240) (lf 16712114409) (lf 16712114409))) (node (node (lf 86321394720907) (lf 107214866579514) (lf 86321394720907) (lf 86321394720907)) (node (lf 2007219) (lf 116559910174766) (lf 2007219) (lf 2007219)) (node (lf 16980336797) (lf 14966898758) (lf 16980336797) (lf 16980336797)) (node (lf 8658067569) (lf 7453376426261984362564) (lf 8658067569) (lf 8658067569))) (node (node (lf 10182728842672787832836) (lf 9664299024) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 532543) (lf 963872581281824826) (lf 532543) (lf 532543)) (node (lf 136355549880550) (lf 1099000917913403462) (lf 136355549880550) (lf 136355549880550)) (lf 3408175)) (node (node (lf 10478020867438799962124) (lf 9298023787849274884120) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1053955576127045770) (lf 119853210615884) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1153054011731837160) (lf 945832893065134092) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3473755))) (node (node (node (lf 9597689991) (lf 878297595318222876) (lf 9597689991) (lf 9597689991)) (node (lf 58827026571307) (lf 102259682132012) (lf 58827026571307) (lf 58827026571307)) (node (lf 1531287650685304852) (lf 1044916484390510612) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 16846250203) (lf 129755526299716) (lf 16846250203) (lf 16846250203))) (node (node (lf 9731956871) (lf 16107724912) (lf 9731956871) (lf 9731956871)) (node (lf 9076653868811560468630) (lf 7084387493895012302902) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1585337444088922192) (lf 16375513183) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3187075)) (node (node (lf 5838675991) (lf 85772107743256) (lf 5838675991) (lf 5838675991)) (node (lf 140750441922748) (lf 954868679756578880) (lf 140750441922748) (lf 140750441922748)) (node (lf 1941613) (lf 1062972121699680338) (lf 1941613) (lf 1941613)) (lf 3359035)) (node (node (lf 270359) (lf 9298113859841822457880) (lf 270359) (lf 270359)) (node (lf 100949364644900102929432590) (lf 1117012562409160794) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846315699) (lf 9003074034455920082956) (lf 16846315699) (lf 16846315699)) (lf 3211625))) (node (node (node (lf 9731907719) (lf 1597484) (lf 9731907719) (lf 9731907719)) (node (lf 1351139265865949196) (lf 14362001452) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 12618104422856248672278) (lf 1062972118746890278) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249050869) (lf 134154512400466) (lf 17249050869) (lf 17249050869))) (node (node (lf 114908697059469) (lf 1135020368882270286) (lf 114908697059469) (lf 114908697059469)) (node (lf 102816351084699) (lf 117659958689846) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990851) (lf 114362027737144) (lf 1990851) (lf 1990851)) (lf 3375377)) (node (node (lf 10330428900450345598996) (lf 1116976278525018136) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11953940561512599404548) (lf 9298276011418640646208) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16913400045) (lf 129751499767816) (lf 16913400045) (lf 16913400045)) (lf 3195205)) (node (node (lf 1564827) (lf 783712103512260636) (lf 1564827) (lf 1564827)) (node (lf 62127843434573) (lf 882780300131205128) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980549875) (lf 107763280150566) (lf 16980549875) (lf 16980549875)) (lf 3195253))) (node (node (node (lf 11476885643) (lf 981891932828155950) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 138546787385388) (lf 1466419) (lf 1466419)) (node (lf 136353804877976) (lf 1044940128319766570) (lf 136353804877976) (lf 136353804877976)) (node (lf 2105595) (lf 945866977925742648) (lf 2105595) (lf 2105595))) (node (node (lf 5570207763) (lf 1135043458626453624) (lf 5570207763) (lf 5570207763)) (node (lf 68723839311917) (lf 105565599039546) (lf 68723839311917) (lf 68723839311917)) (node (lf 15638257831) (lf 936856481008582724) (lf 15638257831) (lf 15638257831)) (lf 3359007)) (node (node (lf 10537361555) (lf 819738701508034584) (lf 10537361555) (lf 10537361555)) (node (lf 1035941177349128326) (lf 138552693194836) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040714415) (lf 91268860657676) (lf 16040714415) (lf 16040714415)) (lf 3457359)) (node (node (lf 6510092321) (lf 864776895462899740) (lf 6510092321) (lf 6510092321)) (node (lf 14027440272) (lf 860290892316508172) (lf 14027440272) (lf 14027440272)) (node (lf 16577880247) (lf 7674647268860702900266) (lf 16577880247) (lf 16577880247)) (lf 3359103)))) (node (node (node (node (lf 1409359877) (lf 1080971122617221136) (lf 1409359877) (lf 1409359877)) (node (lf 15503646887) (lf 954858784151683116) (lf 15503646887) (lf 15503646887)) (node (lf 120410953375891) (lf 81370236256276) (lf 120410953375891) (lf 120410953375891)) (node (lf 8389615707) (lf 107764756545596) (lf 8389615707) (lf 8389615707))) (node (node (lf 10470137994) (lf 1080971125435793466) (lf 10470137994) (lf 10470137994)) (node (lf 2007189) (lf 136351119769646) (lf 2007189) (lf 2007189)) (node (lf 138553096568988) (lf 13959299135) (lf 138553096568988) (lf 138553096568988)) (node (lf 8658034785) (lf 9002920942854914785348) (lf 8658034785) (lf 8658034785))) (node (node (lf 10182981046451145187332) (lf 131951059927056) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1581247) (lf 9298239979323086733370) (lf 1581247) (lf 1581247)) (node (lf 7315742763) (lf 1044946171204460618) (lf 7315742763) (lf 7315742763)) (lf 3162419)) (node (node (lf 10537361557) (lf 117657945423896) (lf 10537361557) (lf 10537361557)) (node (lf 59928820162635) (lf 1117024657037197388) (lf 59928820162635) (lf 59928820162635)) (node (lf 1153054011597586640) (lf 7453331359479384997900) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 3408225))) (node (node (node (lf 11208351879) (lf 107212853313564) (lf 11208351879) (lf 11208351879)) (node (lf 129205167055019) (lf 1116994970222805036) (lf 129205167055019) (lf 129205167055019)) (node (lf 14295916693) (lf 12819152934) (lf 14295916693) (lf 14295916693)) (node (lf 68727732084845) (lf 129755660517446) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 13892706443) (lf 116561319460940) (lf 13892706443) (lf 13892706443)) (node (lf 66524816023577) (lf 9297996782744185028662) (lf 66524816023577) (lf 66524816023577)) (node (lf 12987084341976450596896) (lf 936846585403932722) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3285391)) (node (node (lf 12282175639) (lf 9150287705672744402968) (lf 12282175639) (lf 12282175639)) (node (lf 1597507) (lf 1116998268757835840) (lf 1597507) (lf 1597507)) (node (lf 62129722466349) (lf 1099005865245966440) (lf 62129722466349) (lf 62129722466349)) (lf 3506491)) (node (node (lf 221199) (lf 9150666008041444212760) (lf 221199) (lf 221199)) (node (lf 131405666967751) (lf 105012756471820) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727597867123) (lf 103364025614356) (lf 68727597867123) (lf 68727597867123)) (lf 3178861))) (node (node (node (lf 1138699) (lf 117660831105068) (lf 1138699) (lf 1138699)) (node (lf 11142112669538808283150) (lf 16912449580) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 14430134423) (lf 105014769418282) (lf 14430134423) (lf 14430134423)) (node (lf 16980549869) (lf 882808885621522488) (lf 16980549869) (lf 16980549869))) (node (node (lf 114909770817677) (lf 981902379597906006) (lf 114909770817677) (lf 114909770817677)) (node (lf 9224227824150620029098) (lf 138550679928886) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047258181) (lf 127556167467064) (lf 7047258181) (lf 7047258181)) (lf 3178773)) (node (node (lf 10268893333) (lf 7084333434206809341976) (lf 10268893333) (lf 10268893333)) (node (lf 14228693186) (lf 786508) (lf 14228693186) (lf 14228693186)) (node (lf 7449960527) (lf 7674647250169005228040) (lf 7449960527) (lf 7449960527)) (lf 3342661)) (node (node (lf 1826967) (lf 100066027552796) (lf 1826967) (lf 1826967)) (node (lf 62127843434513) (lf 1004418174752014344) (lf 62127843434513) (lf 62127843434513)) (node (lf 16712114389) (lf 134151559610406) (lf 16712114389) (lf 16712114389)) (lf 3252619))) (node (node (node (lf 1155085) (lf 878304194132918326) (lf 1155085) (lf 1155085)) (node (lf 11289920815357025861650) (lf 9150404811357684154414) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 67626072629275) (lf 14966734898) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105535) (lf 1044949469739221048) (lf 2105535) (lf 2105535))) (node (node (lf 12013707411) (lf 684626314640162832) (lf 12013707411) (lf 12013707411)) (node (lf 12953559227) (lf 8855301948771138011194) (lf 12953559227) (lf 12953559227)) (node (lf 16577781927) (lf 1044942878508122180) (lf 16577781927) (lf 16577781927)) (lf 3490079)) (node (node (lf 12550627475) (lf 837753098675372056) (lf 12550627475) (lf 12550627475)) (node (lf 58829174317131) (lf 136354072559706) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129722695761) (lf 9395699724) (lf 62129722695761) (lf 62129722695761)) (lf 3244369)) (node (node (lf 10805780625) (lf 9150449837458353291292) (lf 10805780625) (lf 10805780625)) (node (lf 16107839632) (lf 909804096918732812) (lf 16107839632) (lf 16107839632)) (node (lf 9150697582724241866934) (lf 107764085456946) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p26615 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc84776426f864a09ba13ac32504e90f4625a83d086c30d341b0439b869a0e6a1cac34d07290e4e1a68392879712d41e543c9896a0f221e7c4b5079d0ac619182b0856b0c8c15a42b786460ada211c34f08450b9619082e485bf0c8416f42dd86420b72764c0731d9110ae1a7842a884b0d3c212437986960de2233c4b308cd0abe19182ae85670c8c159437b86960dea1bbc34b06ed0dce1a5837286eb0d2c1ba4397869a0e5a1ccc34d073110a61a78428866f0c7c19b4335863e0cd2248c4b109213f061a58fc09f170d3c7c54f5983fa3d62783c3231e0d3d3607a827d1e9a04727f0c1571fbf1e84374c7e30dd11be637c81c69fbb009c1ac4fdb823a3f667af83589faf03dc4f8472b8fc61caa7eac03f03c53f4e2b685969fa307fc0754fcf8b9a3f361ac8fcb8eba1f727e4c0f513e13f1e0fe833a9f8b1b943ee44ff89fe13dc30d4fc38a9a13627e0c0470a020dea7dfc6310c560a327dec0c1017a006a1acc34106b13eee19185f3027e0aca7dcc4a90d4e12ea7dbc2eb1f2d109e1a784269f6b0bd47cb4fb3864a02e477b4fb183d20bac7d7c16d03293eae34f84ad1f56100c3c987950ff21fc43ce878f097606dc22b4fad8d3e3e740f587a9032a1bd63a986f49f2f07dc7cb4fab82ea18a420184809f5307fc0b44fa78c620b7a25fc4a9097d3e9625984709f4715a42b384d89f430c8c09f82ae9f3f1e843f0c7e30fc13e7625481eb09753e6e1d183af1b6527c61a0802702363d7c1ac44278b72109a4e7cf8513fe27c417489ce9f3338e46e784311cad109e0858426930b26544c282e912ad3e5e25486a709763ca41984f95869a14cc26c4f859f0a29341758a3e85c30c841704f938392074c0b44f9183a2077c0b44f8f820210a27c6c4b308e93e2e25884b308453e2627f84fb0d2109f6105827c9f0f07e40b44f8585de0bd45804f83869e04042134f818c620b82790c6ab1e413dfe1a784269efb13ac018850d00a23dee3dd86cf8f361b3a771c34b09ea0dda19cc31f04020c3419c47159dc61c52171c32105c53de6190863105c53dde299807b048d09ce19282729eeb0c7c0fe83349af335e46c0824d1b193dce26f850c9ee309bc7b7c5750ae213621aac34106a93db648b8a03010629427b5c4df06b13da615982249ecf35340648d7e9ecb1a5c3234f63804a3d86271835a8ebb1e6c3ae46e58f361b927afc75f0dcf1d143734f5d8aba0c7405482628f971a5c30f853b0c92160c3f787f10f953d6e05c80e89eb30c3c7abc6ad06753d562ae853d0b0512f625486a307ce12f27a9c20306753d461a083a909c60d5a7a7c4e10c86152a7a6c71f0dbd29de79b86a90d211c7e3f4871e81db03b429e853f173903b6530853b14ed039e07681cd01cd3d2e26c85d30a9d3d26085842a85530c6c1544f478d961d5a793c3171e4d3d1601083569bef08241058df69e8701c41ca4f4182fa05e41ca4f3f89663b4400d817703c53cf63fc87149e7712a425e81931e731e7c377c7f10ddd3cde316862b09b13cd61018ea9817203aa750c071072d3a6672883a31c8536d66da8ea11b4e3a626dacea9074a0e8c6da4ea99d520ebc6d64f338a5e0e4c31984d8867b0c7c19e4f3182de120a6d3c3a70746369a1e6c4b5018a0f32797c07107313cb629385529e5712a40fb8f27097a3ca63a787a58f4e1e92793c1f706653c96778801a9e470c8431c8f218ace1a4278fc0b90406038a78ec43501ea047278dc4ef006a0daa365c7eb0d953c660c484a29e2f18c43484f158362027a789c6b70ea93c4626587bf0fd21eaa787c1af09453c363ac87c18fbe1f02785c1a701b60262784c6430b9d1afe35f87db0b9d3c1e2fe814b05651dae3b587e90ea93c162bd83f89e071394013843506b53c062c685870d213bfe21980f702393bf60f581c709761bdc3fc879c8dc71f1c3714efb8ad6166a77cc1cd039609cc34382b49def15b41394ef58a2e3bce30986198c321a422cfc34d1de516662cc867b0b3d3bce299807b072d3bb631c82de800f001c0028eec9de303f407d81e29dbf1c7c3f487d48e171434381cedf0e050d7e063870b06bd0f362bb83cc84e30c941384eef896a15dc1e84eed8b4a09f2775c13f02d13b9e25a83cc8e170d7477346c38d861c2a774c7090ecf1e6c3b34ee78042007c6e08ee5835a0282771c7f90f911d863f4876a8d6f1adc3b04ee18ec23b7e3f487b488a70d24229470d8fd21c323dbc44d0ed91e1e0a081e28ec71afc3c346bb8d761eda391c6bf0e45113635d876286bf008400e801f1b060d246b9844d06bd3b762a5876b0fd21efa382c7eb0e09114e229835e84db0c9413646f18e261f3c3784edb889a3b661a4835e9daf1fa4381435d86920d7276ac0d31da71e8c36cc7cf0db13b460a2814900353b3e0a3814300353b3609e813b00350cee18f833a8d8f02a40684331862e0cc2362c55d07c21a8c25580a903ea12f43ce87a30d8e1b143c986d90f9a120c06783a70b053b2e02b801a9d93099c1204ec79d8e39e41d78e649d8f0e9c1d28e689d870d341a48ec31d223b161d78e889d870e9c1d28e8c9d8319fc33b817b05c13afe714857f1c4d3af6704857f1c0d3ae675c8eb51d772d7c1f389169d732d8475bcb8107c6247a75ac3e107ae2da2759c03f0086078a758c251049a35e2757c1f7065d) (q (ReplayFast.packedGroup 6 0x3be629d869703d60f8482e8ef9204d41ee3d7907aa19302140f390c787c6430a862c0ab03ce0f74861d05d21833b4c067507da0fa033a7b1c4a9026e3d8c25f50bf805e0852859c577216542f60a182aea1770ed43bb87a2a17307c485bcfe31fca191a813c699204d42d67de8272a167031413950b18bd60aa2857c3cd1eee3fba3bcc6fb0ef142b619e90a58cf219ec85250ab8de61cfa3fac16d0c421fd40cb4fe78a7a0f9c34c84bd1fce3be63d1866f1df142a626f8356a14f1aec3d650a3842e09bc13686872145429610b82732147076c15a4fef818a3fba850c093213f1b543af509d8a1a426e35d8756a133012c84bc20d0a0a08ba837c32120dd42567f28fe2a127075407550918dd21d2c199508f8a663b9a846c04508c613f41bc508b83ee402a74cce991c6142263c887a0832704540c950878f2a1e7a842c331032e1bcc3a7428b8156033a111c2230516006a841c6b31ea505de0bb81791d951af639186bca0af05b482b508182ee05e400d505785e6415a83fc2031ead41f636c86fc8eeb1e543ba507b8f92160a833c17b1ef13d762ae80a90f3a1e8c79e86d90f9a3d7483380cea0f31b543e15077874a38da83ac5f50d2141ce1be90718ac60ed2837c63505c241b62d98690a0d707f4359833aa0d3158c1315067849e160a832c0250129418e0b682eb032d418617c869b0661417e05480cea0bb1a6425f505b8d060b8a82cc16d20af188416750558a52090a829c1f70d4e12fa3c3c4b30f0d414634d83310c921f1c3a441218242006a7efc4bf1fbe056a7f3c6a31fce12f2827c26d04e615c4123504d82da065c377879f0971412e76984bea093016c0ff903b208f076c0b450458c520df42415043865e4106375815aa07f3b3c15a43b781660eda81ec63b092140460f583e7010612f480887a3037e1b64067503b80b607fc0715039827e0aca36dc3310db6033a81bc0b701d540d62ae901b20673fec2c146f98dde1be23fac6490deb1bd43fa503182ea40be31482cea05b04fc15a502b848a0b92814c6990a86409e7f384bea04b1b6c19850238a020de2810c1d501c9407e30f8482a02307ac8084ff99ff2160a80ec6210fee15741198ff78f923cf439b8ff704c5406e0f490198d4a0cc236dc6db0e9d405e05c8270a02b0cc412b87130e99404e3538330a02312f4807cf39032d403605c8ff0a0171a9c19890099e5212fa803c7cd0b0940160b68196a00701c404f50018752360a7ffc1971ffb3ce425f4ffb8ea21f4a7fccff3097d1bae375874e9fef06fc1674ff58aaa3f4a7f9c7a50fa13fc62b682709fdf15dc1384fed8aaa165a7f5c7630eb5120630f84809fd31e843c884569fcf19247f2c7c70f3d3eae76980d09ee31f1c3244f6b8e9e1e947dc4f638d821e727b0c1fd06793d5601b803903c53d16100833c9dab0f9c76a84bc9e77071c3d846dd819e160c36e87d29e6715ac1e74f3189ca3f3a2cac56b0b293cae34c8fe29e4310bc6e04f1d9a8a355c1278d489dfb362c72c824f1be13be63e685828e831d043d44eaf80fe039a6d3c64709c219223ffc4a91df91ff62f38faa8ff70c947b847f983d63cea25dc69f09751fde34b8f548fe30c5c79547ef875e3d8a3f5c0211ed51fa63168f208fc70d047b047df86823d123edc4ab1e611f3e0e78ef88f4f0e7c6d3479b869a3cca1c5c0271e3909e6105827886670c5c1994263863a098a11dc209047508e61048238868b0d141c5479983e61b1a1b2c34306c90dae1a1836a85570c6c1554215840e0852108c2070421084e103821284cb0c74132425f863a097a1c3c345070d098618e826084ff082c13f427b841609ea3a9c3171d5d0cbe18b832e865b0c5c196432b862e0caa1abc34106ad0d4e1a0835286b70d041ad440d868e10321b3c34306cd0da61a1836886db0d0c1b64409868e1022208c3470821102e1a3840a890712ac24143b5895e0ed237dc7530df51d463a987508e831d4c3a0472d8ea61cb238ec7530e391b763a986dc838f1e9c0e3478d8f4e1e32379c7a70de51d163d387988db71e9c36d46eb8f4e1baa3a1c7450e851b563a286d48da31d1436847278e8a1c9a006c79b00191e263cd87888f9b1f3c3e647778f9e1dda38cc7cf0e311c4e3e787128f231f8c3c847c78fe21fba3cac7f10f291ce63f887388e231fc438847af8ff21eba360c7f90d811e4e3fc87928ee71fe43b947378ff21cda394c7f90e511f163e387da8e671f1c399477f8fbe1dfa3b7c7df0edd15963f585648efb1fac3be47318fd61cc23d5c7e90f551ad63f486b48f031fa43c046758ffe19d23d9c7fb0ce91ec63fe86748f5f1fdc33a45658f8a1592265c7af09951eb63d684ca8f571eac26547018f66132a37fc7b10995071e37f81c68dfb1bf40e346fb8e02071a37bc6fb038d1b0637b81c6801b1b0400646bd8d7a003235cc6b900191ad635a800c85970c6416542cd86320b32167c319059d1206255848088af12b422b4459895a11621dbc4af076d0e161a2838487130d141c44383868a0e0a207c347081d3f8e25484ba896f12a425b44b9895212e27dcc1f71f713e9e1908fa69f030c847c04f8f869e3e3a25ec1f509793c9e3538f269e830d347a04f43869a3d0a7a4c5b91e913cbe1a68f2e9e070d047814ea1869a3a8278dc3431e353bde1928ef69ddb) (ReplayFast.packedGroup 6 0x3dc89d8f0918be1f543ee851f0f021eac3ae840d09ce13bc781845519a20ea41d1837319ae0ee4669440fa3160a3c11a8297052a46348a18c8d182a19fc29b86850cca32943ec80f70b4610d40e781d717ee06cc78487d50f02103c5e8c47d09411f6689d8c5b190e147c07b8435004e190c784824d0fba1f64372875d0f82046c781854702a60ea42bd8bd322d632824adc15313e108d614b8cb5191a32c48c6823517dd1b8e30289ce846b44d42de9143064219fc345831f052a0a3c11a8c1118e6317c6318027086a03dc3718eff0236054c5e8822d0c3631dc3028f848dc703dc2d184350dbe1b8c37287810eb61f742078f030b9a173c23e86050c7a456463b855718d6163c1ce8c6e846b320464383410b7a0c8433f868b063e30546528027086a168c07b8235045a186c65586051f0a17347e2811c846b305411b820703ba073c191832502d22f4c0178153023644f436f91310d6a251411a895aa31b462c2728c8ca3170a5c65a5189802a02728c3c00f0139461600a809aa2d3005404f404d805e054c0264f098866168c784515b85760afc4ad5137996a10bc6524d418c0a1732687c0311a1d34fe2758d3b8afe142a692c04f1a2b3dec2854d0f87660da2686c4eb0a1500ee01d917c8f6f1edc1c34c3f8b5e3dfa11bcc3f045208da67fc2b9057e2b72678c1ab013d33ae56082bd1661337e30b85169817149c5fdc58f0aa52f8601083591e8e013a11bc35d187e32ac5f08c8d1902457c5fd8c0b186a08da661c5a5214d309e15e82bf144908de0108341064219fc34583251926316c275916f0412054c60a829f0c3632d4302829505363dcc89b8c7d190e1aec2d282c70f5a08dc5424c0b844e2f4a5fdc22717f600845e94bfba2be2fec64086d10f7a1b2438f8c35044e07740e79169224a0a7414f829702d2316c5e98c15190e31f40a982c701ea44f415d827897f71b443af835706b20c8433f868b063e186c5fd8c81181634543028435184e0a6c0d689cf19d5302e3688c810f7a44943028cb497f71ef46408bfb075e0e946058c9309d6449428586050af63cb46924c0b9a82330c6874bfb97f6302c661c605224930d61908323064a090c8ad824097c3461467f84e31a762f8489a8c7697c3461467f84e51a7e457c686822717c200842618cdf17c20a5c14e829f198633c461a82c702a603d413f87250d9e45ba8c2c4df1919460e266854ea303178c269854ea2ff13342a9517d82ca01728bdc5271d4145e632f85e2a2ef1f142e65175899a15528b9c485084545c621a8fc8a2df00c4028516d8062054c028516b81ba0ffa8b4d15f1925459e299807b049145962908386935f26bc8b1cae30572458615e8b3e8d8b05d431486c49e0b031c782491992322da41ec891ca2bf0c8c192915d8a02011c112515b899a003c11251598a4e3cba8abc05d22ab003c04d5153825211ea8a8c4eb06c9453e2428f2ea29b116c8a5c03d06f12b2e0c48aca94fb29f415e895ea293054c89e51478622270a8a2c5af0bc5450e19083232283042c2dc828ca27f149c2a74acb8c7a0c4a38ecb53057a2b2a33ac71d0ce944f61908325063e25ec4af8233129144ee1908325225544e60a98f7ca26f0c8c18f8a2f949a0ae4517513586420c9482a51338b4a03d4898827d0e4a1c7c37287d502360afc2e6513185760ae4897c11b1f8a1732896c063012944ae0378240a25313ac893c03106d544962758f729f07116c7c1512388b613d41bc51218b5203e4206511f88963b6288ec5a50b993fa62188fe91f713cce1f98f32a2370c6431087ae8e531ca43a351198d4a1b6e0f986daa22f133c1bb842108cd44563598f44a2271abc28a8596a0db16dc83651118c421922887c5290a9d41c6059907089971d8c265510d8cf21a1c2cb510b8bce04dc22c50bb83ea02ac85d84bea213080419a50b78d3242da883c0b5016e006a166c16d0c420b32145c1f507ba0a2a882c5eb02720aaa874c2032205416617d823320b13c7e10180b91e3e43a2881c6b106791fd617987f4a20312fc87b872d8e5a1ea287fcecf00360a0c1594f2580de3c92305c5e9057a182a5cccb9901da29ca78fc203066a3c7c18590fd80de027a87dc3db141143e60f5816f201f403c7f150cb83d6432a78fc0b904063c7c19e867b044e09ca084c2bd021143de15e8bbb826a17a41554b9981da2eec2a18b98a1eb052c23350eb83e2056a084c13521d50416084810503c543b629f853b14f540be0b7902e92ab256429d8954938343b429f89c0a1e70f441fa50f1825a06ca877d0ed138214fc4d850ed8a8614f44d650eb8d3e3f7e0f88fdea1d309c433d833ca1cf080c872c6b30679438e186907ea1c3003c04f50df864205ec0f150dd82f60b8a847c2450ade423a495c92b1771436e2bb80c5079d42c609c90b0a1b30ba41199030a1af0b3c86b8330a02708cc174862902ea404c16790d78e721d2286ac06f21a5427684e8356a1a714a4122470f8aba0ba411982550e1e1c4c79e874d04c606e480c50d192522e1a833c30920cd433e0fb9012a19b1cdc167466984660ba412a870f0e263cf43a682630cd20cc248cc3d507c624625d6c92912572e7c1ea8bac92530f845b14927a19a24a449583e1124d433686683e307ce2e7a866cbb907ca2e6a865c16d0c5242ae16790ab032d))) (q (q (ReplayFast.packedGroup 6 0xce635683388f0b1e1462951ab839207540744de389d613b46f151a989be1f7a11cc0630a3e08e28d2c485073145b68278240a27313c42798690855317a4154511780de01ac13850f9802a037c0d4809aa18300440a29116a13713e41bb50638082078a7e7c21d05693e361f183e716c13e2e0fd80b703c53d3e27682129e9312d405d81e29e8b07bc0ab4f118696140479b4f0f8a6601ec24b83989e0b15bc26c4edd81520f9c86084bc8fe31a9c3f84ed580de091a69bc6b11e89341e0fc904900b6025c76681689a0b05bc67ec1eb032d33ce0f49062992f0aec15c89bc991713743029138989f169413e4c47896a4742621c35d192131067af811c98771a7c87c47858a0a30ec64b8cfd06ba311c26f89f10f0a325c620835d188e141467984df06b21d5c35d814f1f1a18048924785992e0d74623850519e6137c1ac875b0f8a1d7c3738c43189e111c62c85a30f09310e64b85050876311c26f8cf30876311c25984b1069e3d246218cfd1a0a10f462c85a513e2322c7e74d058876311c2598471234a3e2c3008c590b423f3a67ec4b3096203dc07a8c4f2342310a679c0271875325e65e850519e610b40878cfd192e311a67ec42d021e10d462c8c97844e325a679cd05197a10b462091a519fa313c26f8027044e33740878bdf1f2233ca682ccbd085a31042188433188e341c1138d3709b646ac6824d3797b2007c0878f91199e33ce7c681530c023df2662c01f22d932f62168ed8992f19f425986891f22186c23a4c41896612d464b8fc11881322e300814f08f1173621985cc98f7009c1ac87550e3e03d413e90f713e11f0636586e08a8b1d643e0854498eb12cc23c85df08e5312663a8c490cfa12cc344850508f231e623984470c35312627584ed1f2247241138c4898eb1414047c10f011d31a676b86c898cb134c2aa4c6180de091262bc6d10ed130ee0478c1897e717348d68508811f023c0d684b10892127236ac59707e9023e0478bf28a8f1adc78d409583ea3b52047c095233e023c60c449f88824692047ccaf0daa025476d91a9237a023c24f854718ae31d22a3d1bd0b460a7c62b8c7a893f46a46458cfc811f46a426d91bd096212d424f8c6919e633f41048063049e147c2248347197a3c4436987bf19f2475424d849d17b218f40c4801d0a8e3c14047449fa37a315c24f8c610c0a30ea62bc3af004a136c22483570a3e093c03183af004a3b7224fc4db0892127c61d45c7a1363dca24fd1a918ea0d04258842f0fde1d6c3e285c70c7a190c24f81af18c930ee14f8c7a8dab32bc61d86d509be3b6c68246d5995e025461d91bf1a6e46f463c8c57096212d41c985191db634140128cc50eaa0d6421786d4998b08246624c57896612d427684eb18ad33161a387ab0b52168c66282991a8532f628f87ab191716a42d18cbd0532341a04acc191916025264ec44923a9322e2248ed9004a324204acc19012a16f422491ca8f870ecc1b44095812a306436a91c319711b5614f8d42812b306404a829f1971025660c91dd23be327465784db096214741d380950daa1f0c2a58f4f0c7a3c3c6454095874e019425880950312127276ec4b10ebe1d6436a8edca3bf477460c84b104a2322c0d7849ca3bb112460c4edd8f82025476e854a9a2713b4017821298af344c7e08c56a3b717a43d751d98a52091a7b5c1f70d4e3dac19951d7888a12723bcc779076933ce25984b509da13ac6238fc119e5472e33e868923954756259816508e546e67c891b8a25b44b484f87e2a3a712c425a8f4286d300d42778368a3a303741fb51cf885a11ca8dcc4b308e51e162588eff0b9e06248dc4389874614743c287630ede1d6c1c480030fc546a621f91a8a39b00bc35a51cb8c363e9221dc43b1db1472625984b52331471e2ce854e8d7f1afc3ad51c589ca27c28d5c4b12355470e32f84b108a2126a8e0c3a506b5466e0e881d9096212748cd81b2a37f12cc25884b5072a0e4c00a84d3085531ce639875ea37b12c425a91bb80f614cc1cd51b98c7a1282058c3110cc902b605680b10d6946de3f0860ea36b12cc25891a0a36712cc23c51b185660ad414291af843e1362834c0b320d13fce35183e7097a3fcc2c25007a00e1d328d6c7c50f7146ae32f849aa35312cc25891a2a34f10b421a8431181a30148d2c5af1f15468e0808424a3430d3c7a4519f896212d48cec5270725466e25886630935466601e8374a32f18ec0c382e2a32b35cc6e283a51b81408e0239022a32712a42e184bb1f3e183287dc3071f01281687d8a049e2f1aac78b5135a136142a810c1c920411e263c487249e233c4489a51918cc6463e2948554a31b14a42a9518b8bf213621cbc527072d45ae2998398a26b0eb42bf8548a26315ec1ff50f588f63e14357869082fb126c0be84a4a10b126c830c4a51f8b05f42484f8588f617c42394edd8c7a3c62687c4eb00620da266dc4eb1a1d335e784819119a31f743728efe999713b485f4cc989d6143263bc45508e531ce373811a98df17f487a4c6b80ca14741d38edd070d318e83086c10e8d317e0f49084983b19842524c11874614742a5400b801609fa5fbc5270aa92fd613f87018e4e1c023ecc4d30bc51b0e361875e881f132413e4235846a0a548c69143046e081c147918b081e332c60e8cdb17ea33241a084350b46) (ReplayFast.packedGroup 6 0x15e296bc68f0d061a3433d92d6a5c702ec1fa52a9a5a64aa2970c68f0d1a4b7e036806b03c54b760208376a4ff01b493f52db8a5a091296cc07703c54b5e7c48224a47b3b3491e801aa5ab0a3c17252d389e213ec11752d1883a119a966c68703fe016c95a92cca59f04ac23852cd80b607fc2b4856d0ad61a1c966858b045e0894007813d02d24b3c05b903aa59f1a3c34680d703c606760ce809ea59b016c0ff8fd103b602dc0b482250256048c1178ee308e2119c1a79106a127072484952cb850243ec964c1d305654b1e4fa8b2d164649e4595526f965a49bc59152c5813e005409752c3a13648ca960c2bf0ea54a6608a8699253142660e59098a57f003c1bb46f58dea3f8a95ec0b5013d4aee2968242a573003c060904ea3d715b4948510187b6266a858d0b108cd31a60f892690f421f8434f8135220231a40844f9f860a0a248f54881857a3e7a414c829057a220295bc80f057a201a942c6871f9e3c1c0a5909b250a119a95ac13f20720a540b452b382d2048c88352b18cbe155291ec12302d11e5625790450c521e52197c1e5065e1d2c3a786e90de648f242fc34f069631bc42f51bd85be46f417052af9e0e11d291dc18304891bde91d86f6a55b076c075509983b603a27cfc1f124d23e7c34f9098a557072419d52a9844a08ba953c14108e14a9694a822e8af313542bc52a3809e4a863678724a53f148c2a850b98c4242e294ec17b060a0a04170529b8a5a3182949c6830cf64a4a94cc1e51fc61e843cf86e90dde48f691e815681631a0c33d80b08f2b1e543d9529782d6124294ac4f10a2d4a4e33292918a46154a782c5731e0911fe23f83b49d230a241704e8d8d2a170c3064da19d223684746528f802e027a518c2b914614a36347868d1de204ba860d0c11d954a2e0bd90faa4f7085c93d44158d061a1c20a85d90b754a261a7834b10be31bc4295287842e08ba93dc285056147d633d868724f5309e52082b9144d28be6138a2e98d331a48fa5285869e16e426c50ada15a4a0e10b87cea133492c084909923e94a06186833690c7218c26c527f8346027a93ec285056549ee2ea861a92cb17ac09c86830d0e1e4439589649fc307c408a8fe11f3942c620a847a92cb115c858840104ee16ea4b1c699096d191e17686210b86191a0ccc95f12c624bc4b286a703ee02340cc527983d612e43cf808d0dde341293bc3090cc949d60398244a19708cc04690ca8eeb41143ba905ca4e712440e98466a4cb07c409a92648deb1e7c04686ef2009065637a8194a4e326641ea899aa4df0f545925095a12a4442804c2bf201149b621c849094a7296452983d514a1057608a815c85a30b44121526b8ad60fda4e9c0870106274a934c69f097d499e04289c4a4cb3f8425c526385023c1a930c14b056d497e2488439094941ae185906aa4bb04e422b525ba412413a634cc69240d4966018912918ae013a92bc30d0aad2bce15f82b915e549560fd8f48a4a70be43a95251850243ea927c08d20090aa609a82a8a49b013c35cc6cb0d7140160f582ef2009492e0f89100a4931a8c25f52478d4612da8fec03123fa3432922cb2f05722b6a921cef102993b1e2f482bd0c1d364e7638d991b220e8c6c9436d89de0db2920c3a30fc548fe0c3817f08513ff60a582b4836f004402e40cb83ea12fc76980ca83370fd407341999ffa34120aec199036a066a0acc15d036e056291ec1bd032948ee39582a8a4733ccc79c819aa46f266459182bf16c548d622a8478a46711ec23c843908cd48c65978adb05722692917c17f1d9548b63509042a4570c1404f504383de410a90bc06d242d48a6038809ca44f14f45a052258a7a14fc5b25223830e0b92910cb890a862d827a3cf4700a9482605e92089a2713b468987030a151ca635081ef0e51487e2f49192a43b0114231837898d3007c634521b83f60fd40754f3b8bd204d479d52198d3e07c425f46c38d86451a90bc1a1013148561d187dea42704d47ef521194be14ec528520f80da068404f4205840a078a148c2911e0d483652e82bf14811ca687b8729065d482e15d8944a36f0cbc8db874aa01307bc804520980de09b2903cfe1097d48160fb9008a4070cf40fe80a0a403126405051ff83b6038a3a9cfb91e521d4a804c6a720121d4a8fecf7b009d47ee101833ca3f306c4050442b820a10aa8fbc44708f547ce8f984bea3eb17a430751f38f4217a48db51ef804247ba8f8c03d1dc547be02791ed9e8e1f7a8f5c17b05c147a65258a4f0a76290a8f3c0b904d9367e6cf83a31b3947960fd80ea9b430e946d051e380de02728f0c00f00b93aae0e481d501c536de7538eab074a36da8efc2e321ba060c04f4c69805e344c634804ea3bb037404e51d583f606ca8e8c03d06ed472e2d280f504fd472689a8356a38702e48e0c1fb01c546fe07a8c4ea37b01dc122495b89be256a7b1c1f11ec5350626e8d409a77136c69d51938d2a464a66bc4e119ad42ee1ee90baa1731a6485c50358d4a40d280ec2f120393b760fa8edca35b00948e0514789be3f7278bc3211e2d34fe26d8d3e9823138c6085073861a451a82ec0b320e541160ba9044a0230bec80844bb895212ea11cc24f04713f3e0a38fce859b0bcc1664f83887e3e0a799c1eb20b91fbe1a087ee8fd70d043f547538d4e1d4a629c0bb1e65)) (q (ReplayFast.packedGroup 6 0x19ec8fd86e30d061a1c0cd91d10e1e177458e80b10cca141411582e7060e0fd48f3904f241208c400b8f5b21323dbc3e7892908d2124c51d85591f2e281c3798964925311cc968849c8e1f4c1c0cd82530aee15d48e8867b23f61b8c34185590d0e11ec2f083f50cca0b9c1839233213201fc50c89288337094c2bb85710cf61b8c341870f0bba2c74332830703363b5411491e68e1f094c05c85770d0e486c0cd83f521c24ab496146f1874648da129c67b23f61b8c1298b1d0a0a1a0c33d85dd0cca0c1c17380b10ab21bc47cb8b09140e2d7c52c8a9b170214fc046870e96330e7c1d48e2e84a74c1c33d91fb0dc61a0c33d847b0bc21994183849304a52c464f389f514820bbc57b4afd9bd2093c71449e384963ac46f946498c92278a37ad0e11d5515e6517894884a70b9c2ac82530de903962bc83f501c92bce7cb8a06946729245198a7183d64132379d32b148d1bc64f186f309261bc2379c32f165e1a8c7f1879d0e6e1bcc52046f18de22cbc3518fe30f461f349818584948f1a94803901a94772cd49638a4081cb07fc0729323256528d65c382bb15b5279e4f382f505d628d24f3c9c505d2279a4e5c16d18bd07a60f48af292ef4a9c0b4495f945e482c4ab493f860e0b8a498c931127d1f6e35193268de3278c57e89fb16762a345248991169e2d140b6808d0a7e08cc0c986f104a91d164c5895f131e25ec86589348deb0b9c183831113c60cbc5d886f50d3a3f8c3ce87a30e6e1e4c3e686f320e6290c5198a4707c218a461d87db0b051bce9938a8b13ee2be459c8233205d0cbe5a58afd13f62cec5468a4902de18a404682332155094e34389770e9a1f343a387370e9e1d1437986490ab2094c7cb89cb065e2ed486c90b11632062c5888a6114e228ec1d0862909052c460468b10963333cc0cb816f1631436686c8a6114e228ec3148cf30fb70e9c3ed50d98a7e2c465cb8b1121b22a925dacbb5163629cc86c8aaea5d31cf438c906893c74bd497446f5969e4bc48db86f48e930bac17a8a3684a71a1c4f189cf0e923e5c3888a7517362ee429f8252942b0bbc57c49cd942a273417489ee92630afc498492992522cb45918a4113122cbc34f81f1264f0f8429f8ff8a41b08cc8344c9783ee07bc4d14b3f9d6a2e0250cc9770e9e1bcc7cb8a18925324a459f8b530a7e29325d8cb3f16a22d4c5268b4d13fe0f8493c49778c92278c35083309123325c44882bf12ed20c6906894a904f209c4184965a65a2ec450b8aef16362ed44b2816d0c521cec16752e19f2e2e02942c3f51fa11b8e29186e30ada154a938c6a5066549be2338478a45b0f6c5ac497385760afc4b948299b1618146c74827904e0afc41450b18d4a160a790cadb07b62b4a371d2910b0e2c7496686e309324a442c38b1d08f51b8e9488587163a16242b585692162474437190990d0e48ca371d2912162161c58e867b23f6148c06d928f013e4b847d193270dc611ec23c828f08291b8e9478fa30bae04c4291856b0ad2161c58e85890dc649bc938922d14a649bc02584791e424a1417a8e0d1c563e5c3028890a45b389c70c82bf139d3c865058937138a279c15f82e924591b8e7128e531c9e1b8c70a4dc99e423722858d2910b0e2c742c4856b255a039c04f800f213642c2996caef057226ea995ceb516bd4ca61198260a64f0c1c144923a8deb2cf452589fd0dea2bfa494c99516a62d440f88929264b1a8c7fc531f965e4c0c5964b1d8cf61a1c51ec5dd0c35094e5588a75163a08cc1294a1585ea0bac51e49b992ce254c4dc90d91301272e4f68a15139643644eb51af82963ff493e91aea4773e9c91d8f80865f1a8498f82bf065d4c8e0e581db01c94c86970809e93c719244f193212596273c867901917714c8649f8891219e0bd4517895693c70cac19986a513c54c7e3d286f31fc626047d8893a9433281c6798b0893c7286417a8a788c934bd40f781e91275105e23d841708f10656310816d032a192249fc9e3057224fa3a0cf330e82415a448cc9715e110660c0841890632244418531d87a616627ffc1f51ffd4c6e2e190b69fff02147ff531987ba2c926d6c37d1b594c5e01a8214a62b112423d52a98a764442934c13f02c24aa2210c1f524d1106e20d842108e93f56347868d25ae3f541125313821610a2988d2dd08cd4c3e48c8916a61b04fc96b4f8782523e1a964c28125920b82579c5e905762bca1b6c03506d94c2e14285baa5cf22d497388aca4e71a0c3439272a18315ac34390c11f4549c693889a2a6130aec4bb4931926a0aec49848a992f60aec4b7482790520aec413489191520ae44484add85722b72983c49908f5440688089a2a45f060c9175305844e0ad2981c3e116454c060838ecaa5ff040409752fd85da279a20cc41909214bee29d9026a5f302ec1e551b78d3e1a845a74af38d4246da20cc4190949264e05b804892f325e415d89928e3b2bcc38e52d780864b5a97bcb2f170e0afc4d252f583ee07ac0f88934a5e73f3c87f52f1969e07c44c952ef89f20dca8ffc1cb23fd3da67b4822ea5db011c84d52eb93460afc5c14ad7826e04d456b50b1a16211e2956c1cb255942c6343846721620d3c7d152e9932207944fd4b35965e2cb41ed83e1166948e60f59238a5cf0f5445552e5874647be27191eea55304f4954457989a2) (ReplayFast.packedGroup 6 0x12142458bb3088a33ec99187810faa11246118bc300063404234846b171a0d341e9856b17d219e42c68d031e1233a45fe84f509b20a3c2dd4bfda4fa48ca5f4c56b094e44e43488bc98bea13625d9c4a916e12e363b6838d0fbf12bc2548b688ef712bc2548b8c8edb12ac2548b7a87d7116c21c8485234a134c211400386ba000c64783a9265d0fa625784ab2659000e1ae8c8f000632ca1c2c025260e1dac1ab400380060eac1ce8bf11936014e293855300a61552001ccb7095e12a45d9800307d60fa4063857b0aa614642698527264e02847b684dd095e12ac5ff83830eda1d8422687552655000e26e84af09561dec3be86b70ec21d5c8a883570fbe3c0c1a98003004a10bc1c293370aa6346c0298bc91805014e80180711d42014c04e4bc997d22ff45e484cf2299346e5ff8d1b17b64c84615533789a6149c68d8d091f0630aa5d9ccb709ba12bc25584a90aaa155c28c84d30a4e15ec1f4877b0efa1adc3b0875722a20e0c78183531a1230ac2178f831a352c5e25784ab00d214841a24a6f895a12a458b8a6f05e22eca8c5c5530aaa15ac355862f0d2217d48c553358efa1db2999c45b1a354cc6008812ea65f12a45af532d8eca1adc3b78755070a000c1ab532ba2a23c0c1a9842f17d14c9e25584a9092e2e5a983c4af09564c1a5f4cc0317d23e0c5fe4feb885e0d647f59323895612b42d18408a62701c400d47e3895612b421785a326261f8a990c16521554c4e7f58408a61f01ac0388ee68a3b12bc255851d0705454625784ad22a14c1e0328384a60712ac25680f708150d9e0188366a5eb16a413e50898d5a0cda37bc01d009d1166924908908b103c607980f101ea1bda48cd30f12322d7c1ee8b58a5e34aec8b38ee6a5db0c8c2f98690a5af179434382ab041a09ca8b5c07b22d51dfe023877ea5a717c430d4eb39d660892933c08724cd1dfe280837684df15b477b877f04dd16c62da85b10d214b462fa86910b6a119a966c0bd04e11dfe05e82468eb33b8c27a92dd008e3bda1f8c3f10b5b1dfc3ac45ab8b5a16ac34852c383ce0bec0418196a56b3cbc31c853305c54ace0928fbca54f07cc1748330a51b17bc2f684d8a50b1ac47b052818d5e3f0c2f685d30c3549f60ed83ce8dd71bac938527b871e0f42934c2bf1e4d0c3e187908280a707ec1f980bb00a603a202ac66323a9014e1f980bb0ad63b9c355859b092e4562000c0550002014a916c30521b944b61d7912ca43713f43484715a272145a2c1d02304e615dc97742658aba160c38a82648ceb12bc18e85630cea0992905c85710da225480e88baa36f133c28b516590ae006a880c4cf25b9435e31081b4a0331a0c33b85968e8f1a0c33b90330b2d1c5e34186770b3506d617482330d4a15740da8263037206fc86b41b58e2e3cf439c8747059e06d480c50338a223cda196c6a520660cb286cc515023f1abc2ce4119823e001408c50cba1ca073477b44f189e2337a860ce351b160e94723404d803e0132784c4e11e11335e0118cd6a02707dc80950ab835a110a49fc631127d41ce34e91b6a09b1ab494050418bee49f27fec5f724f50aa615e82a8876f158c1db4f9f8c6a3e7a7e6c5fd1ff91de6257877897eb082c5fa4e9d965e3dac5c04e65826a41026dace1b1c1e0ebc6bf4da99b6a36966d483a9075a0e7c6d24d999b3239941d483ad1b2139966ca83af1ccd36667408e69075636626d8c39f1cc9271e06e8598872714ac1c9474994861d244e34da99b520e841d58e9c9b5336a41ce8db09f3300f484d432b82b61bac19545478a8e1d526e4c4e5004e10d47e685d0948f291c6e48f98a05f112494650078172038a758ceb124e13fee1408fa69faf29043f88a5897530f5c5d44fc99d6240627abd10113493d1e9168b609d633fec8584cf380d245925dac9cd149528e652289c905d628e25d8c30d1ead2dae7668fa8969713947eb4b4581ee10c44f84b3f9cba10d46e64b3989be3f22584c0211e612bce1d491ee8887110c97f4a479f3210cc21a8e329477168c2e74a3396e62d9c1ed8b709433268c4a5898912fa258480989a0938717844e149cb827e3ea24e1c5dd08f526e6956909301d63d2496e496588f611c40a084668f9f1a0c33d86650bae3e8a3a2c2eb13951c3e59f8b5e8de715bc79792f88dc70f545b5426984d24b6a2b4c7df00423d1a197c027086a3cc2129c031005e3762072c5b9262502c6058856d033615ac2b485670dc619ec8fd86830d0e0394025805b23a211ec23c85e10932199417383070872124c91992bb18de0e4c09881d30396076c12980e900fa0f4c197882721810cbe32486f3065e12e43d086e921d61d1452046f39f2e0cac3a587470dd21cdc0ad89b884a70374116859881cb02c40cd92cd01c9066e28a8b1c81cb02c42b5847b0932066c976909b21c20394073419b88f610e423c856d0d0e48cc63792ad25ae03962c5822e8163066c02d86e30d0619ec12985dd163a02c4332850505ce0c1c379805b0cf647ec387903b01760392387c1ff00fe4c8495683d30ab21c3c3e789f5165a2c8c597892983d61f6a3e7c55915e63e5c5238b808e1f1c3c51989c28e1f15645798f97148e29ca129c19b00b6094c379c57701724a12129c19b252a016c96981ff0d0e08bc93492b51f0e4c847558fd48337094c05c85770aea)))) (q (q (q (ReplayFast.packedGroup 6 0x3f667ec811893c70b9c4f18d78a31717f493045c78b8e46a2897c48501c91bfe72e8d8f049e37d2202c63905c90d1e14b8f06801b00c42758347003a136c10480630a3e1eb437f844d001a101489450f5a4ce2412848c441212143b68b58fef0729433603a83bd07291236246819f0939427e1ae83af1bfd42462d784850851421e10b82729d630ae4758419782da0bcc0cb5075848202fc978420f8e3e081c2d280f50f561ad41078c4ea07b12cc83a46eda19a1bb2817c2ff066d1e5e836828c8eef0f7c7e44483811a317a1dac37d0c5205d482284830f2e06e43bb83b4859705b41654fff8b4603dc8974ff38a7e42c2069c71d137d033606681b901a51bee18d81350df53fae0e982e09ebb0df4241c4bf210e120a784c6b3066d3a4631a8e909e030f8c7ff4eb58d2e4aa23a3c6510e8d3ab617f83349d1b090403992d89ba315747f94d3d8d4612f41f38f5c9a6737442188e68905b20b400d415982b207bc8484d1b81f24bd21ccc527073133ee28a859899eb144c26c4cb3a486078a604c68108cd024684f809094cf302453382ed146d302617b82e9162915e64af8578977b138c26f84e51d5929e68768a790a862ef2601c4d50a9d1f2e17387ca97fb133428b4bf98be60aca5f4c283055d2f2684081b2978f3e8c2cb495f864e257a5e2c9c700b923fe0f781f311fd152e28f854a97870d4c7e58d40978313b4152850d0f6a3b5c38f8215001209f23e0c7c100a12e962c78556973b10bc8d68fcb14752b1e359859692eb07ac85b47f383960cf231bcfa30b3918660f5900e86b70a5c170400380061f7a090c6af0d56178a001c003088e000c090861506b6195c2f144a784060cd2232c465057e0aec4ba4465931e0af4563435b89522e940018447095a12a45bc8121000616bc33d86770cf2129c1e984650c323b9c24686570cfe18541ad84a488cb08141e7435b86b607e423d412189520484001844716e10fbe15d87f30fc23a321e3c1870c760b82090c1210ef50dc669a84311a05048625484ab16f60dc41e98121078e0fbc1e4838d069a17e40f084a7000616ac26c43ef8d02119430c43c783c2076c25383d30d220f1c1a5836f0c650f1e233848f07910dc6343812103b60f1c23380030b5e0d3c7824121a65e1db41e9812107960fbc1e74121885a3b643b681210c5e0d2c22d846106e218dc1e18491030306140c0463780060f4c773865f178d04863b683d3085a000c76c8637071a0484308861707de471c5e343ef871e0d345ce4121885a3b6431b876d08f60504090848507dd04863b68637071e0d342168003094e0f4c1e7845b06e2178c2d58bc5178610c4252812117812f1e5e48bc307522f1a5cec4851da20fba31bc3d31dce18dc2b5929f17392f26253848b0d212efe2b9836f079d2eae0cf812e974b12ac5bd4b9d9a420e746814637873e0ea467a41818302006a30cc1d5078a1242001c4ab0952000c5bd441d87920f2c343820583b6119a001c7df040a000c30c834f083a1dea30cc4ad09520f4c1e4845b16f1000e3ef820507a61dec31b834b00062efa1c4c62f0921000e3ef82050ef60f4c31b834b071210b40018cb7094e12a4341868f0ade15ac1e38fc50922072476c8b5f17924a54236918b0c312da60c3903c871312bc25483890eda2da45d2849317552da63bd84a916e211ac23483d3040a1db45f4876d08f60e241028003094e12a433d86830d1e15ac38a844509262f245ce4389895612a45bd84af09522da41e982050ef60e245f4c3c906962efa1c4c2050ef618f40018cb70956129c33d86830d1e15ac5d9846908261c5468f8d33088a4c8c680929f071234f220ec41d1e092f2668f839d1a012efe1e48ee708b60dbc0ea8633092118de93983c88c6718cc31b84d8974f15ac7734b8d81760f3a3bec4e51fd50816102877b895a12a45bc46198c320ea467d8433205e308a30ccd03085e34d22d6c07907310816102876c87df1a1c1e1846686b7118c1e281e2840b1dec65b8b8d0c321234245834d095e129c25483d3174e10b4224846b08d21254249835b26461e0c3b1877d0eb616b42bd8be9177e2f045fc83ef179208125fccbc1094e0ea461c8bc91e012efe30c8cb706b613945df4be9996e2e9c1ad8449000618642728c37177f009c7f545ad800632dc1e9854f0b5a34f461b83a91e0516b628b9295179216b21adcba7092a11a42358449085a1dec65b861909ca12342458485171a0d3400183d31a6630c40138bc906b6145c94a85ad89ea2ff21adc34d17922f1425383d306b60816063856b17fa0814348435b8af62f1425784a917d2163469a83a906b616b41f74ba7996e18642428bb3085e329a3bdccb700062e3430c848b090a0d3425784a709523a843bd83a9075630246038bbf18062f242178f010a9e124c5d2461997f218645d3877a8c332fe4001848506ba2f0c680848b171a129c1c7834d17923b4423384f50786186428b4ba7895e12a475a8ba697f332cc216848d091612145c68003196e3b646808cfb0866308c68d8bf90ef5346e5e1834d094e15ac87a846d02c61e1c1e28bc912c92fe65e1834d094e3a845fc8bc91a3532ce25784a919662da268dc3ad1e02340a659cbb3092611145c684a916be2e146598b810a9e14ec68142058d66118c1e28204979313cc5e44cb3996e) (ReplayFast.packedGroup 6 0x1f1c377879d0e6e06242168133114e0be492992c1114218840cb82cd1f6242dc6d38089226504ce19381110d3207ac7f1879f0f8e1e743b9818909aa0d241a684a103860b9c2aa928f1b4a0e04417885510a204cc80791111d6a202c1d38865248641c442d438183d61a641a6834f2052023430e9297201d070e19381110d3207ac7f187a30f9a1e7c3e386ef038621ac784889f10aa0f843fb41c385e6065c88885371d8506f641588bb01e61a640f58fe30f3a1cdc1a6834f037a070c088886f11862da444b905910b1084e1798fae8387494c15f88c8837b06245e8415b86960d3c4438c6f119d055e1a5834f0c4504ce0f58fe30f5212a4428831d01521ffc37d8137251103ce41588b903e222ec34c80f30dd21e847f140f391760d2c1a780f318de11e2079c0f3057a20cc41340f383e21a64254842d067e0d2c1a78fe30f421e743f080f30f2643ac0ad8839100604c40de81c3026e04cc24a8889110a222c233861f203e12042f287af0702084c306860f09d210342e084ca81e707c434c84a9067e1cac0798213110604d42f482a91d8e43dc0ab860d041603d426e84ed005e007c77f86df1dae1c7c3d58fe31e9e20ec3ce85612235084e2d385bf0c1903ce39581f101e6055c09a888281e707c434c84a9085a007c7f1879d0f52084c079811d0dbe1c7c40088b302ea220c41dc5e9055249f43064801867e0d341a78b69092a20ec400883902e6473487b42138f26007c216834d069e12044598b69092a20ec9aa88392236183c15486fb21ee097427480f50056084c08e86e50e1121d61a5834f10d231bc43a535586960d3c2f385e926cd4c5e46f8c6f111542de4ba90b703e2209295bcf59114d1dde2ad8776a4cb0d2c1a683d307b64be445652158d4e1a6c47851f386960d348f6c3f507fe469605d83d0a18b124447348f3815602a44794e93874a3a4a62fc08318bd07660ec8690a15b17cc1584721854a346c390870511c1104625684ab082140be69b88a69fd71a648074fe78162405a682c11110d933f6358833697eb0a0415882af0d023faa47bc4e3242923d62ae855b11e721bc9af88bc91cb47b402848e189de4c5a433c6810cc9213e4498c6f11c9213618d831d10d11f6e2ae87da909708141e84389869a0d3c1c4481986960d349ad411182223c7c4534111914e206408888e087bf0c049aa411182221acc2b6801709aa40bc43390e48223413408888f51eea213c425935f10820f7c4248881109a1ac4479833691eb41340888f75104a213c4258201066a2124479c2e71fce20d2470c819114e42b44194867839a4d92419cf751071206645386f9103120be1a6834f02de05b44308b6910a920660888819105e021442c482fa6be216c43384d709aa13448628862903f0e8c6c64819903204449af88b5115a079c40f82fb01060f74799879f0dde065c6828821869a0d3c44a8b691165207e88a90ad0d66135444988f110660f742aa856d1fa6444c28288f70d3e0af48f948198222020c0c4801701324d7c26a85511032363429e93689033020c46a88f5218a23b237cd04d114d064e0f388d3113a20bc46d84af01560c640b688190df2064a40cc34b069e04d409b86ad911a31bc470450791821bec637888482232074088881f0d66005c26a8507048e3fc40e6833c8a0f044440f85070f3e3c247ba88090606208c313c6991f39141e7ba88090222207c4058507069e0d345b4881b02de1bbc479450785ce3c22088cf75101207ac9af88170d460f6c25f879f0dde044441086b11016141c408862705ce0cda313c34f069a2da440d816f11e50446088880a8c47203c63788188223044440886a31eea20240f5935f102e0f6c25f879f0dde141e283900482231a8c7ba880903d64d7c40b83db097e1e942ad84af022242b48d2880e82230d3c1a68b6910360b1430f86270c46208c356830302224aac92848f399fa141e04688148223203c35181eb097e1e843f0872b067e0ce440392b724ca492c76382a9022213b42838bf491df4dac47786a311e54dae34e869f11d94da629f88caa6cf20e46378844a6cb091c13853638ab64c929b0c6ad06064aac7c0511185e644429afc57706960d3406283d0a6bb0d2c1a6856b07a14d6e2b583c8a6b31a044b253578d060f42777c0c51ddd4d567608fc6a6a70a045fc4b9d89ca2e72287c4cf0a1e2f1a9a8c3e10a764c929a6c2ed2635426e859909b04e5123e348848f26994d3e32c864f0d214d362d88428a6974d1415a5349885a11ea9a3c3f30b314d1627e85fd22954d0e32891748c3305b4177808d0c314d061769110a04f07ac81345db8d52186c2ed8472a67f13f42f8914a9f3315ac7cc533d8a46149434850eb826a0af4875533b9ede13642948270a67342040fd81e301d2025c76753378a4614a480b532d874639d2995c5af08510e4605f83908ba7174c26c5327a166167a990c245048214c417052f586a613b489a52f1875600941ab50a18fde009485052d98d5e18da20cc4190941476629491d8a553009c1ab4f7586163dd2743c4e509be3a1a93ec5a504fd499e01284df09da472211dd117013d002e163800b047547668ec824300e609ca1c8c3911dcd31066208356a4c302e41395243817615ac1f98ee6a38f14a476a51a98d563f4a8d2c31b0bd21ec25e0c5a51781)) (q (ReplayFast.packedGroup 6 0x22e40e183b7037a229c044800d093612940b986771ec106f61da81bd0d2a0ed432383ef11190f5e6db8f9b1d3e0e9c6d543b786960d3c637808908e1064e0c9834d069e0224006849b1f8a19dc45c81c3117e23141da8f61114d0ed631081f726990a2e0c48193811200340c984a28387003445d4193801a02241a5834f051500360068497002e027c0c9800d071207540e4808901c6016c23d4193801a0e240b58497063222e40c98849107e202434f81f51fc60f8c3d487510b7e0ed40e18824876b12a41a5834f1ec61bec9b3430f8d7201420e1c69f0672229c95388348327005c006838903aa05ac18c88b90032004c0c988c5102a1a7c0f58f9d11e61ea43a881c3061e20b419c88a7254e2162187c4a906960d3c7b1850683870d2c1a683d307ba0f2c45e4193801a0e240ea82c51172022418781c30d3e23bc9ae8192838700341c481c903862ec44534193903a02140c9430f91720c3c35086ac861f0ce445381c385d600341c4816b0386207430c880a8387135c26a84d11e02070a164c1ef24e1055e26a8552801b22e4006815711ce2184461869f0c32211c164881b07c607d40ad84bf10ee1ea40888751254d0b261a58c53061e234445383d505530ba48454157916a055c37c415b87c607d421080870f461b6482f415781123ee43ce879302b641140ab935f055221cc809885c855322e43fe8f6b1f2e0aec174928882b7022445c834b069e22fc3fe88c118de221415d875305d221620abc8b9011223343fe815b05761d4c174885a8213100c92e400d91de0c6445c808906960d3c154800d117e231446388f5118620543fe84a90c5212f430688c0801b22e4044834b069a0d3c08483b7001a237447688e90ffa238c1ff841c801b04241db935f11de003445a862909564d7c477831911720d2c1a683e1096e1e940ab87b10ab20ffc1e441578bce17a443a86c502ad003618c88b901120d241a5834d069e236447388770dd2206c25483e1096e02a46e8855d03ea3b743ce87a3264a3cf43d786d9074e0ebc131862501a23a5c0068e9a821323bc1a483b107f6042408884bb0ab60f5c1da88e710ee206c0fa90bb1dba4c9403f87a6821323bc23f83b511ce23a440d83d5096e07dc85d87a3264a1b6408442a991de0aa41db85610592158c088847f076a239c7db88468ac723bc25d855b076a239c423861910c112ee47688e910f60f543ba42c985520edc2b084bb0592156c2b1887a859312bc477831911720ed447388e910ee0f54923879d0f4a3cf437487b11eb2229c7cb82c920d11ba61a5834f0bce17a498b4561895e23bc18c88b901120d2c1a788bf118a231c47a88c30ffa0f6c31488c10c1a491a25dc2a9076e12bc4778319117202241a5834f0222158445f88c5118e23d446187fd03ee18a446084bb0c1b31bc3ce91db1109158608882a9076e23bc23f88b3076b15841ea83b48ac30c6445c81bd0f2911fe337855b11da23a40fb83d502ea3d721dbc8ef063222e404488cd11a6235446888bd09521ff41f0862902b612dc2f487a50f621574438811105761fc2154c08906960d3c307868712c90a2e9ac8173869a0d3c8304109874e0a2a079cee1199103c60589260819702c42cb40899172022423585611161022645a856101120d2c1a6834f08f231bc079847f07a620ac06580f1018e490c1db40f187a648643d087e10e561ea40f886ab06960d3c637869f095218f42168883026a0af49258801040e00bc00f83f705523b1c15e834b069e31bc259833f26be4d742b58807109a028c0f086910bca1bec30680f10b4a13742e787d50e3e1ad40b9883a819702242b088b506960d3c23c8c6f01e611fc41583d30d3e0424374880f07ee4d7444280a30196021c42946e989260f4c084888b24321e743b9834d2486221c442905d10ea044424c900910a60bd441c447f869611e41a6834f083a022407992e70af631bc45a869f0ac2124c23f88030f421e7441588b3110622b445587e10ee60af42f4924b1d8e042482e860d09ba344a079c34b069e11e463788b50ac20224249834d0ffe107407986e908ff031c1dbc69f096e1e743b987a10fc21a7c4158883115a04d415e8ec70212200400f8c6924b20eda079c69f09523ae440188130f3a07d441588b7116603cc44188ad0ee604d42f4855b01561b0423f87ae900f0d2c1a6834f0d021a0c4254803a4321084403480183e2481a3ffc08907fe02c48f945618ac222d23fbc56b0b2d15862b080890c46204c21087a30db207d424988b3002e0d344558857013a021c82f886d26be0fdc6d688ac8c47204c1f188aa8ac30d2c1a6862307a61582374d265116d188e31188b48d5b0ce44534623a46a022424984990672229c45588b3107a0064009801722ca0bd493c460f86960d348d245c186320c7443545bf815602a4420935f106d169e0fa8d3c8ac34be497344cb810630ea100c0b9210d022645a88bb04020222240c0190026005c8b242018032004c00b916505ee3e5a044c8bb011222d44538201066a229c88a811106160bfc240883d116e404442b4481916e204c206d26524150e0602d8fa88387317c4314089811222d20dec34b069e179c2f486ac826712b425588de81e70c5c18e8d0481130d341a780f3031202245b484a0811306f441588bb01e61a640f58fe30f3e) (ReplayFast.packedGroup 6 0x387215ac0190fe105ce396910481330264201800c8267003428a88b6813322dc0068fbb0be60a5c1fd40198266026400c8013002e20ac8b2800d21d2229c45a81f708de22bc1a4834f1f6a20f40b988b724ca402c17b88bb02521774523417380b607fc006801309aa0d24268834f0d5e145411781291dd6291c11285dd1fe904ce04c882b026622d4240881303ea188c80582e7002e3ed4174883d112a04a40fc817b013a06ca099d02f0019026604c8133001a0ad40b9830b03e2499487488a7057221fc206885282e70ad404c800d02e617cc09988b524ca0edc124928724150ede04c82b502660edc45381ef116a141493292490f461f34352801709aa091c851848120161614174855d10d50ad615a800d029e100e1a5834f18de11cc2ef85f3116e0fee35785150c350ad604c8133029e003426a83fb114e0ae444782b50a2a1abc30d86871f0a444c201855487f70edc04c430b8132003444682b921d2229a15ac14f001a0d2c1a785bd1386177c239845518de0c2c446889305da42e20b9c14f0132003487488a7057204cc00b84d5048e05cc1fd822b090222dc8f3886d001a43a4453834d069e11f444e888d036a0ad430e862903a6431223ec1ef112a4994206c2e920150fee00b801300320fec2019165081a22da201c00d08d2005c26a824721d2229c20185db0d0e405a206c01709aa091c00690e9114e220c851840d113a21e486b88f087f70d2c1a7847318de220a0b9c133002e1354123814f0132003487488a70572403428a817307f6100e00684690926176c2f9887f10a621a4446901311150fee00683ef9f0a09220b9c00d0a2a1abc26a855522261a1c341861b07de05cc24d43ef8bbe0032145d2d308e509263548a3c813304cc00680170132044415c8883042e0ad40ed904e8133053c099834b069e170404c8c6f04922254409886d11620fbc0f680a9095a04dc36086d7116a188c068425f8ec233ca124c86d049208340a8815506960d3c04c8c6f026617040a78895102622c405484ad07de071c38d80190026005c145825e87df05d40b688b3107a12542394249801a004c0a7805d102621b411785050a2a22dc6e888b48133204c436813307f6229c441800d00261344112801909ae0a3400b84d504922254942883d0132215c11980831af60a946ba428b84664592099c28b0572220c14583ef058a208400685f325960a04856821726a6074c098834f069a2da41a58c6f026607bc23f88f1080611f44244403802e1354201447f801a17cc965921503de3f8c0068281215a085c9a981d30f521d4400b84d5048a0b7417390ce88070c14201447d862e05bc6314403848a0b721f7c3ef05160fee15c888287df053c14582b903de0fbc0068281042e42b21f7c00d07de17cc20192cb07f5100e051800d002e13541a5834d015202ac43893530502120a1fdc00d07de17cc1a5834f18de100c1fd86af0a2a31e21fdc3ef0146003400b84d506960d341fd847d101a4d4c140847f0907074c1e88683205511f61f7847d10da11fe05988d288fb00342f9834f069a2da41a592f90c1e0f4c2ac8683118a239c47687cb2591100e006801710fa208c05993530502235c0e9847d21590fee1f7800d002e100c1fd887b26a60a0405981d3215a235423ec60f0d0609a41724403801a17cc051834b069a20347cb80b305ce205c9ab92c887f70fbc0df834f069a2da41fd88771f721e743c9901f10de3ee43d187cd06fa0f8429d88712162156430743fb8166157400685f326a23e5c45e82e70c1e1a0c96443ef86960d3443480a90166203c44392f92486183c1e9888f0ab202c44429215111a3fe429d8892856b17cc15a43b7a1d200321dac3011f8d0a2e45382ff19fa00320c9c02111c9055e17f9108801b22ac0ab800d07a620649734109875610bc6d9400d801a064c084828b069a0d3c722834d085e392a084c00d02120a2e1a4834d1c5d0426006834d069e39140c9800d08620a7c1a68dc4811323ac1be88d6801b0034044847d1041022645a81090112126c0ab935d03aa4d7c00b84d50516091449f428b82ae0d2c629935f001a22e4408886b02b62152084c28b0326003445c8089076a1a7c25b87a10f220edc44c88d1093a126c318830920ce07e40bd8321002e13541228129253a06cc443809d0bd2042405c8787119d0ede1be83b7111622e4044849d09364adc15d8f6a876b239c1be88d28517022423d4157916e0a2c0c988b901120d241a6834f16d2055c1da83ef0cbe0fec24e8f592516229c14c82bb1c1e384c1d18d3287df0ed41a7834d16d2064c45c8089069212747ac88a70576387470b842f1c1d0ed61a7834d16d2022424d415789aa0fbc0ab8553069e0d345b48193117202241da83fb080623ac445849d083b18c494e4157869e0d345b481930112135c2f181570c620fec201888b253a12721fdc349069a0d3c7198e45074639521f7c34f069a2da445c869d06960fbc318888318de4a7414088df108a4d8445381bd10bd0fbe0c988b90112135c1a5834f0bc6300c42783b58b8614ec72e430b86960d3c44d8c6f10fd0a2e0068894838702c42cd41bd82de0bd42414193811222ba006c1bd01120a2c42181931172070c34a800d11b60fbc1da88a70616126c0b986771f8d0fbe2a1885c876b4d047f28fb8837b))) (q (q (ReplayFast.packedGroup 6 0x34e461984e51b92009c21a863d1e323f620efc1d1029e1804621808f093e185c6578c4909be059460c802703be2d1441b868d180a34741d2909c83a331d43008c43096611cc2168449087207446178c33187a213641b85a317d6009479841d19886009c621835103a1210e5d68ba88dab3274047468d8d1a19f425a919f0da920de623808e83bf2d14695849f236a34c44288cc083a312cc2588cb9109a16942d18836811f023c42181d103be339c2598439089211e466e8c21088a18042d1832f199d210e0e8842d011e213c22284390892210c42a8cb90c0221646128c330b463cc242cc601192213944128ca890af30bc6988d2b169633e242ac1df2365213e0ef84b308f2023c5f381d108722f7c2d184450892210c2168601109d20ee2d282a5237e3b7c6a041df83a211247c841d1896612c48dc847302521272047c08f107632ba047c505011e07440ef816918e9214e74884d890a313948b8484f97b23cc45f3484d99223cc465c46c38d862382425c447093520ee223883a9093093c89648459e061d5438f80f51089211e15e916e908b16948df84e51e0620f43ad82bd22ed210e421802700422f32421cc25003e2f62420c2a51a3520fe013811d1ebe0d5241bc83718fd20ce4198a0c907b3c0c0138c729077185c7d248398f461b6440c4837a34232a241ac4d30aa520ce97e89f4905f085c7fe81430f271ba43fd43d58bd6497219dd04507aa1e4c3ce896284f709ec96482b30cee0cea1adc29d06b520b62ea84d89057436428a8827a3ea1b5a079c0f3225120960a98ffe9047020c861482187c6422a40ec1350655206e1ff83ce903307d406748178dde4b0a40ac23325d24162409c04520c51b6e04186da8a6701ec2998244902307e47c981b2901f030c00d480d81621032405c1f5263520260fc81d30366025c31248078cc216bc91f8f8086c30d847a184952005201631786649007277449a89fb110227fa0cec06d03391ebe30f87af0f3a3caa400c6870cf6186a27cc4f92435003600692d88fff003499d47fd801a4ce22e9c00d0ba5143e006850e8ff7003485a4747801a1d1a3f9c00d19e91f7600693128c67003431947d7801a2f1a0c0c00d03011f560068bc88c6f003431b47cf801a42023e5c00d20651ef600692808f5b003494647a9801a4aca3d3c00d207d1e560068b6a8ef300343e74777801a46c23b9c00d235d1d9e006922e82ef00340bb472d801a4bca394c00d24791c6e0068f048e0b003468346f9801a441a379c00d21fd1bae0068f248dd300347b74223801a088a36ec00d1f851b5e0068fa28d9f00343fd46c5801a29da35cc00d1e951ab60068f3e8c8f003479b4629801a3b3a312c00d1d99188e0068ed08c1f0034765401b801a006a26cc00d09b10e4e2cf90ed07264b32195c1ef0655183601283548bb71a0c2ce41d983ae0762251c1eb094517260f58fea870b0e941c245c18ada421a0fbc1f711fd050e0a18be88b7f0c1c7fd43918ade0e422d3c003185916160018ca28ac7000c67b4561800634b22afc003189915660018cbe8a8b000c66c4507800631c227dc0031801135e0018d2e89ab000c68c44d1800634a2263c00d1f7912ee18d8f3a832b0bcc0ca44a38d324252241c6f317191206193893088ff13ec7ea447d85721ca2206c0bb1dcd101e1f280870a7e1b72201d18b08f10f660018cee8677072c19d43b79c060b1c6f6438983ee0f6c992437f83e61dda1a7c2b1055e19e43f9434d801a02ec191814b0bfa0acc7a4930100da03a21a5c2330aba3fdc2c0427b8d0219e417f92ab05c105c6006805b16d505565cd8b8f07b624aa0a8c5a509de13940108341005e081c15288e10e121c1c38287670d9e1d7439187ad06d245bc0278357189e09ec2af837f07b202ac0aa815102e21de21a4c45b20450cfe17082dd0a623182185c6110c2a1a4215ac4c70a89066e2c485910b5505669a2902c82670f9c1f089068223124431784a48113052c2fe92328033361c71783af1c9100360068856802707bc3758f44801b0064088800d0026204c43685a71169006645a801301120ad2006c013001a43a445386a5018e006430083490696383c70881330096016c1168e19224a20ac3dd830b02b21d748a3413380320d2c70883491c1e0d3c70b800d0c0235340108031009e1b443af87bd224a386430b8e1d085e0266272835881134994311401783f643c2009c017002618f4099800d09aa22dc35783fb0d0e3fb200bc00d0bbe0c2c4574013801a004c2ee88ba8027003445b88bb0336004c1e990d8802720140068133076e0064743801709aa02241228099002613441128601067e0d2c1a6834f071237e473f8e7d1cea3a0c7368de30a4244942d190a68713022404c801309a208941db81330032005c1a6822f1156477470983a51afd022609983890112006470c408981124d7c1db8133001a0064300834d069e137c89287b9116622b445d87c5049217742f888ab11620df473b8e7b080e1722044c3b70266003400c860106960d3c7388e6f09be02242ee8e730b4610bc2e487dd0fae1d7435d87eb1aca14241a5801909da089c6f04089869600641a68e6b26be02244654389802e13541a6834f16d2091c45d838903aa3fc445b43b780320d24707430b80320d241a78e0f1c2e10c42178dbd053e) (ReplayFast.packedGroup 6 0x17d627c83790bea1b7216ac2d5048516c62d88f7e81971aac06541e1839e07840714c7398c645d461d82e498c7439c18945db8cee176a047c08f06f1196e10682370ca2196c907865d89661fa2329c6530cb930d661a81cd18c531c606f80d703c531a661a8eab238207ec631d275099a1fa262ccc0d07353136416861a98930c4c623c4a5094210e45b44c438be6092223ec20d08f930f62fe8478987714945e8c63509b12d5e81e85f909b12d46145847a91e323c45ab47ff8d563f4c294856d064a19441cd87ad060e08bc764821b17d61ffa336c1f5101619b48c94ac9864a07ec53b441b845e099c7e986770cf2106c6198312883708bc10c821b053a0a3c20d45bb95922f445a8441b847e08f426c801b083616ea5ddcac116622eec4c44c338362470247dc1f111f530be30280f2985b18e426c4c25820a3dfa32ec65d07352b0e00f8c8a90f721ec561446598761192561c2bd1585308686d91ba983313e41bb4c0d8bf617dc26c4c05848e134c146452f8a5e0e6a20bc417021905360f1903d0299300e41685250615300629484d897d740f423c4be9802a05325f3d3370aa92f7e783847897b345845614bd1857a26425e6c2fb132d2f262c980d701be0e6c04f85ff0c461a42462c1cf03c203aa2a8c85b0aa202c44624bc7835a0a825e0cfcd08f12ede0e98767109d2ec642d8554975b09242ab4ba98c1e1be403e4b9b93fa0bbc57f4a7f83f206ca4b5ca7f057225aa5c7d1c112ea47525b5c67f0d1e165a5a5c76705c52d168ae90230efe011c78385fd0ee615bc987828300352d0e01084df23f92c662aa862b09b12b9e5338b2295c72e1c4d282bd15b52b3e20b926e94ef1ab423c4a3d8d5e20b4509c7ad0c3528360468087120527ee04189f492f3057c0b181e292eb049437c49658c0a13745e0493190b621642aa490f9d564752483c2e30c72214a46ec8dd0d02092247fc06f067e090247acfa71dda1552479c801222523c656782bd132d23be58082f116ad1ea60ea81cd0f5206ca476c6ab0ef2165a462c8c50aa123262c8820d046e08942669175096623247df82a091d7083411b86bd055a216c26c48e989421294319926c91cf0afc59a411182221272471c72d09b21a04343853491bf083411b81e30c521fa246ec5dd0d52199246dc23f10a52366230839a91af1a0433b861a917b235c45e89f491af0bdc17a8a0c91ab06a40d181e291a7234c17b82f51425088e05c832502f64a2c348822310d2188c312880291a72d2417d89f891a3116c7e048cf8a620c2a466ca0905ea2cba23bc42d08ed232e0a681e29193226c2aa48c783f21e1a44dc6ab0336192c44d48c58f5a12c2461c6550b55230615184550bfd22fe2d584d8917b0bec59948bb89be472245cc4df226a4bc244cc58721a614a48ec8077113122de2319198916b45d48e848b3805e13b469248b18b0e2262457d1e1115b05840b381e291572a244b082bf153d097e010804f0d920e7412f442b8a4a10aa453d17f0a2d22862598224913f20dc04e489d8c6212cc36e489b8966136244cc5110b1a1a2426c4049864607ec04b80dd01ae18a402488978f9e078a07fc0ff003522561908287106e006a449c465176d223e48789210576244a446c0b10961200e081814c8e3b120440140d38e3a25e4069488b96860ae45734889965a0aec56c4887a632244a442c0e92356043437c4883830621fe0bf801a90fb438c49f8b1090f70ae415f8ae290f31bac87048779b0638c41d08e2e90eb3a6458c8e49073a38da439c1cd208d21c62ae932890df4864794926890db0c940fc87cf0f0d09ee14082ff04f521ae11e818320b609c2434c043007e078a35dc4e51fb90e2e21a838b1ebe0262264c0990eae1aec7b984c91e61219603b81e290c71884179897490c307f40bd83010365217e42e921114b5217691292208d1b037c3464813a36e178a047c08f102513e604784f88337023c0cd430b811e0c2a42dc08f2679123e047848e90b3023c9a747fd811e1ff242bc08f196521560478ef2909f023c7464797811e1e5a426c08f25a11c560478714906f023c96f45b1811e16c22d5c08f0b551fa60478eb28f0b023c97646eb811e3e2a36ac08f22711b160478f168d7b023c8364691811e437a346c08f0dd5041604781048d13023c837467d811e3d5225ac08f0fd112ce0478f888963023c362449f811e3c8a215c08f1de9108e0478ef08737023c34841e3811e078a13ec08f0b6210aa0e8c6ab0a2a177412486810bde1ef4332408f8daa3064621802703a212c40478f5104fa32bc26f90a925e20d641ce91a7085a10d424d91d31a46197c693408f84fa0e6c3aa871f011e089c65c8c850f0a127c14b8ca9108231fa1cdc27d0eae1aec6218caf18923dcc3028c8484fb08b404741d198860d4404784b303a209f4238847902ca10b42238439029e215a13ec4b308f2023c25a805b07ed077e1d2923683a307440a7860118860d4404781df08de059413e840107362d1421884e309ca215c6a1883723350e6e6218c3d185e10bc426427d811e0744344867d03be0594237861b029e180425a84b309621a348da8425084603bc00a85a109a608ac1cd8c19096a12cc047919918860d04013832f1a2e34c46738cc718b2349c41b820b054a00d4606827d00ca1af2346cc430962)) (q (ReplayFast.packedGroup 6 0x164c7068e29040e0ddc96e837302923f342778539a4fe31c2277cd8120760ebc0cc42079c3e38a42718d4f0042375401782070682321c71086eb09de1e6c02791ef07361b2429c86b71dae1eac78d88e10b42230212fc3b304bd1dd645e828703f61be434846eb9baa38a46a78e1f1c4600bc972465b962222f4748889c8ca3383431bc795134e25c415d89888837153402b805b176e41540f18e912476200c2fc86dc829b15343238c58806b00d40a6805b044232fc073414d806a20ac0a6803504431abc28a822f041a08dc18a858906760e6c3c287ad266e088219dc651065714942aa42218a2a08bc10682370d5e1dd400780430442434c3de86eb241e3aaa18ac6af0a2a0b4e889850f18e9053601a86af21d21454173804b00ae089c14e8fb3100223cc46b861b21b21e1434585ef07a60fcc07080d914261ef445b8b510a4e312424a817703c604c41698c97029a0cac50c42d3964a2ccc5968b2315ee0cec595414d992e422c50c814585722b62065d1c318d100d601a900d028a053402d81ff05a6483c065829b1dd608bc14787050cb631ca065d20f0b322dac80c8c71027a189404b80cb11090b4e0a2814d00b607fc88a803505ce141414d8eeb10e60e0438280eb02820f4c2c5859308e20c5424992c7211607a65c18ad903d2281a0a6c145006a4034169814d241e106c46292ad0b3221e4147887b0aaa45d42698f690cf218da20dc145006a4034169814d241e035c06f888b0b221624117828f083645d4639809711bd222e0a6901911422dac01a814505a6037c907822f10d2221444584789143032c0a6c14505a600d4147814d212606c4474871703860b94631414d828a0a3c114829d05a600d42c783f301ae037c2c5835d0b2632cc0a681b1062b439c8708c6319de32120a6d20f0a221f2c18890e122d2400c1bb853509b2053418a823717a632046468c93196a054463e489396ba2a4c5af8b2320262c1220dc20d046e106a445c20d046e025c0d087ff8c4631c2169c145006a015c06e822d0bb6321443d81b118c5070e35581c2828b333c1698035028a039c8ff8eab03c2163c2c886630aaa216c23c85fd0dd745d4806822f044a0a3c3758c7288371944259841a828b08b416987ff10f600d42aa8523028921ee35580b10b391ffe169822d006a162433181448f2b33fc6754775841a08dc112934311411a3643b83ab073a361a169c68d198e0b4a38ecd150001105e26f84db1c6d0b4e169910d006a1a348ff90e708ca3bf4147829d05661bfc3028b3115ba269a169c68d01ce0fcc01a85110b1608a42c990e705364124232835d01ce0f4c0f08eab23fe0a3c14e82af0dfe066416984170df2470438e8b01011a2fb46bb8d831b0a05446a2468d806a15ec02d8057045a089c14e90e7268e443477e84650dfe12e430284dd051e0ac40cc82d30b4a4d245f944b989ce13b427583771bb111966f38e1b049e35fa20dcbeb0db900d68c880351f66106c232806f043202e419284b90b321a343ca8ac9013d12e601a82291f65119611589c68837439c01a80b920763ecc23282290ffe106a232c035044e3eca01ad0e7006a1194037829b02e11196667803486fb2e443f88b3685a735f484f8e08806b00d42cc837d00de318489589c701be035c26682d311be08ba1bec035221a16645b58533248615ec1be91ff045e1dfc91943d796461fc45af437d86ba0f4c29982d505ce089c14e80d901c22edc0f184791f9a117c248837d1afe374c7078d9324ce38621bec199218200641eb860508ca222c1be889321162d32232c9bd211626520ccc9af033225cc4c5419990f6458a01ac229045a14cc92182d505ce031c1478cf70d5602c418383110b3644ac121824107a647fc0f084b5001e0d741578c191f0a124c0cc8dd31c22383c70d8d931a9a00d48f741998c921c742328d1d1f2e06644c6898f13161dd44bd446588ca16ec15f82b915e111967cb84b90f3e1bbc232808d17b134764c89309137933de1168533195e47fc0f08c4903f633da68cc4610791345e60690389a274b541894d0783ba073c11681689a0b1acc9014cf987fe436a41ec435107933de182884e99eb14d426c4cef8a221a043e5849f0625339e0e781dd02d1091e03b8246985b0b9431a8c2c99bb01c41e84cd982be31fa667c05b198f07fc81d8cc1816a02dc3944cbf83fe016c95688c5106e3f44678887294e327d45388af69973216c2a94cb3855e0ac43148681181a01c429a4caf80de48ac8954c9d8bfa1cb25e8c6350c721fca24fc3210736127c5e847898f1244824dcc22d118a424c9568879137207ec771930f013d2ec63408c9c91d308b4288858f212606c4331900311d12c061b984610736191c3cd8c4888cb11948028b0097531aac2fa839a916f45d48c78c3b190922166428c62828b0a3c14d805700b605142ed9099190a318c23d81fb087222120a2c28f0536089c02d80e101b20fcc23c8555116e11ec2938c6302ee2ea421c814502191f5e35785d50bba2ec43eb4ca9990a0c4a27fc4ff0c3617cc1124ca3812e1ab21a7c28f069d0b5629882d4993b14d46064a77812e29da45bc3210ece078c17286810c7218d426c88b70a05324631d922299171aac2cb4c85851e220c1724c7f906e027a63cc17f03c6040c1724c758ace28f25f4c00f17d1) (ReplayFast.packedGroup 6 0x29643a98a408faf1f5c4a4481f890e126a404c12910123e1a401c95905da251a3ffc12500351f5e4ac82f912591f2e52f82f913891f0e091801a8f7b29848458a428f77192c2aa43f38f9e0fca3dbc48b09351e6e520908b14b11dd63de85ef049112ce11b84b28ebb29049028a588e8b29047b58a588e0b2bec17789f885a737a470f8e251baa38841698e228e0722f40a481fb23aa25d4348460d83a601f43144091804a024430646f185d20bd44f442d985b2041c14642b7864618a400d81e3020e0ada33ac0b30ce91bae2f9885b1899196e33e88ca8ca30a0481c45f98d421d122d9c5ab0bc5167e2fc85028a73174c33242e586260a0417243f1a5e20eac1f84089811211e2277c8bd02f605221f9c88306250fb63028153134d0e7e26785e286a70e7c1a943b3803e20921a9c3b307da4cd467942d3873a148403483b30f6e1f0a11dc75f1e0501262988242808b012402289e505e22802103c2071b3d088e35782d2840f0e9c76241e196be422c59141c39f0e31fa0d1cde71c3609347064183851e0aca0a6cd7f1c36094470640cb93c62bf46bc408b89e617fa022c2e905ee27ca021ca6715f20bc45a040358086022c9569093029a00d48418207008a155429280ca808b01140a68043011623148498207006a1aac2a6887b016222c476a85110f960e6c36e85b30bae2f1c43e414d806a081c841804301164ab484987170386032e0a4877505c1022e022822d0086015c02d8bc5006a420c103887b0bb6089c7d990d50115012617a82fb05de2c0a022c04301ce08b42cc887b235600d484182070aaa45d40a48529120d010e01a9083040e010c02280df0092162406581d10aaa14948ef81488093145435790190b2e3f4c94d91df11da0522022c035040e010c02485890a2a1abc841814d1d5601140e89175120e05220a6c035040e010c024908303a21554294852501172d2c0a440498a2a1abc4f185970a1e3f4c29692db2576060c4294043808616242c7808b006a012406f80cb201a08bc1068237029a23d48ef828705020a5416c88691191053601a82072106010c045858f009208bc1068237162205242a6889b0346025c106823701ae037c4348c710d5a1ca4314880310ae0a82065d1c70a52435403785550476088c7d940498116010c2c785911d56078401a9083040e08bc5c7865a808b14a42aa822f03c23aac10380352106196c065821f0299010e0458043008a0fcc3bf822e808b022c021804907e61dfc10380350a223b8c1a98045097214e2024c3f30efe012411741df8486090426692be80930fcc10389e30efe14442c585931dc64b741b9800f22da118424f40438116081c01a908303be035c06f8049221a406447688bd012e0524396817b0d220b8431286231006010c117414982922ccc1788af6882f1aac332414985ee0ba45874049806a162c2c981df0a2208a41a9820709720fcc02484172106052445e841b82521c12024cea100e21e6c269809f073601247a087ff0bfd0526103808b006a077c288822906a612e420d8993029211e225ccc5b049a32c220dc0350a2208a41a985930b16037c06b82072106105c53b88bc882f14443e586650a6a22fa1a9cfb30b1644ec0378c612256134c2988bf51791077e04583f3040e00d4841835d06a6278c2cf8cc703be35fc6c686f11b0d077e1288e4903be386a045c3f3040e089c06e84171f32474427e808b0b2245d436291d908362fbc498441b8496316c4984417844e3ecc06c80e101ba08b402d835d07e6081c01a90830af6022c2c484170972360c646824b1bd614a482a85550d8a2fd420d44b980ae089c25c80dd00b6137c28587b50d6e13bc6bb86eb1b0913be26f850b0f761d74012934906b1105e6c58e19049648dc6f885332181022e1138fb301ba08b402b805b06ba0fcc103857b13c614cc12f84b901160d4e6c182511c6d022e20b850b0f761d7423d842d06a60d6400c808b103d097e6c582511cb1081e103882b006a081c28a8e27190e031c2bd83f306ba387c26f825f1c421dfc6ea84ef1a9e008445944ef8a2a4cfc3eb83fa84bf389c26f8601018e44945a187b50f76353c35b875d00b6089c06e8dd51b023c6c0128455239e0d62103c0350e06081c277909301ce00d46a7825f018e15ec01086511c4e137c4598dd5168a1dfc280900d11b642ba328c03509de353c1038e2501ce097c0638511045237540178af31c52161c4dc44ef84be00d410390830af6016c113822d1f32167433c835d1c4e37542768e251c3e194445c8fcd0f4e3604987919884bf00d410380c70af6314c71084ef1a9e039c12f8e2716861c0a12fc0351c4a00c406382291f6621e48bd835d1132388c70f825f1bd121e67128031018e38a4579870386ba387a277c035210615ec02d8227045a37541ae8e271c3e194426f82a31a1a1c0c4704207806a420c063857b07e60d7470f82071c4e137c2778e290b1216444428e210efe37542768879190e474427e8930910b137c0638b431a1a353c3da805b044e1adc6ea86eba46a3c6a277c35d1c3e137c06386eb1c421dfc6ea84ed09de21e66a78021005e3492277c77f06ba387c06e80d9233238347e684ee8dd70d7470f80c71686353c02d80dd1c1a36041d79236840f00d41ae8e1f07e6321c84180c70a2208a4116858f0b16))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc7c288858708f2143c5a442d583fa144420a835507a6164c2c582d5106221a41a78f0885ab07f401a84791f9a18dc18f8f092196439483582e70536072c0e682d51e3a1bdc42684d907ee0f441c684cb02a6151e2a38dcc899723f44d389a31342132c49b46f7863e11841cd87470c6612822a3cdb9049e35ca16ac31f0a660b541cd846115f10d561aa81fc882b07f401a84791f9a341431b435588f611e47e686371e121acc14784150b3507f611781fd0b1e151c5768e0f1a9a374c43d8d7f08f60084017842d06aa1d7c36886f68a8f07f42c3858f006a385448c930f0139127e6bf8de7049638320fec22f03fa22ec1e98a6505ce1d7453288bb0b16164c24f8e0f1902374c70d8d7f08f611e447b842d08aa42cc3ac87ef0a8e3842532c8bb07a6127c0a684791f9a21a245dc49f15da22ce7078d4d1ba6386c70a8881805e2bca24fc03523f2144401a88b307a6164c2c5847b08f23f3453280a12312478c04e8881025a127c03888bb0f2e47dc1504a65806a2c02459c035160222cc52841fd806a07f4530c59924d62b1a0fecb5d0b160f4c359833d039a3bdc0fe8f09063e00d423c8fcd014223dc434488194ca29844a68881145123de22a84650a660b5446c8e0f1a9a374c70d8e131c22151c47b4b5d8d6600d477d89191c292d5e9758b2c93ff248415f88fc890312044ee8935057a27fa1abcf0d06ad2d361c7807c96931554292852702e5183615882af181a076c293860c91e30bec17a88f0968b01d40f149978d7a16ac1504987889212920c2c9870942311c0c28240930f311c02481729117222c15048bb991a338c1d18cd2882f191c11085d7082d0ad61ab82b51175127e24f868121b922ce6cc9229116525ee4c3899705e225ea04dc83701351fee2b687fa916722cc7348db11ccd2c3e32f85568d133e543448f76960714f45bb4b01a3c6068a57ed08d07a12bee01a83f695f30f441fb408f89ea023a298c53104852bc60548faa95db3d9c70a4ae98daa136253bc57714ed2b761bc800f14d92b262f88378954700d40504a77818a09d2536c0350139261e17b82e9130d24ce1cd84f90bfd24be499901d125d295e26f84e31d0926b652b89ac94cf489c59e45d1884604ba2e5c5d10986172a531c5571c35295e29e89b0948b15749924a2788922eaa50cc71b079121fe22384a4847b0b7c170823d10fd2816938833320e62ee2500cb6516460be450149c987b64d8a469c8d314da291417c89c887433a2474583a11b3909560468254900f074c40349b9937238624fcc773034f040c15041a1834e06840f149e98646040c85e49e58d0e2ec24f1c0271fb5222e00d81038206222a4e6c0350aad271e4e68b9b176923064608556937315fc70d46b98c9612cc35c47738d1619fc30d43a78ee6379a00cc3a7003114be354861a8a5714ac29749b78e362e324d7c485084923264648027004a35ca4d5d199229615cc206498f864617cc42d498d8cde41424c5c6a914251f2e3e58a4092eb0c8c62c43a7874e41dc6c643df878e4d841ef84a0874f0e8c1d38d8292e7305463e8845886a21124b1cfef1eee3bba4a3c5f30de524b6531813314c12496532894d148621bc53048f59c5636fc21a8e1e91e73d1c5af48ed9c3a36f421a8e0e91d3281450348df85f22bda308c6110c2a216c2a748cb972224941f38b928ab72a8c5c98b3715c2156c4d548c99b06008c6e048c18caa32e2435ce391c960e946c748499c2635fc1d28e0e900f072c0d946db85ea1b6a1d9c4330765156e0f7855a84cf099c61a438b804e0e2a220c441100d1dce01288488deb17f43b946358c6a1bd205ec0bd10d516de09f8f8685b316dc16c44b3841a12ca45fc4e5178504261ce81088ab7157475843898ab60e2245bc2f518bd21de21e91448d1b1a3443b8e43074a3622459c8b307524cb2459ce79073a3a021d6c3ad1b1a40046c443ad875a38c41d78e50875b0eb41d58e369123224470a48b1971626a415f8b329123386c1d48e0e8b7722442dd48a185722ba244ecb49136e0ae4576489995b2268c15c8b2c9117041c0f1488599620ebc5f7487d8d5e186a43dce151c1e0eac6bf41e983d22cb2412d09305c5202614382dc8deb0a2416f4415882a1b5a298c4d30a62022c1cd45d385d62c3a110c6d719e905ce92f84a0806b00d44048172806b20948738035044212d41c04221904a439c01a82210703297452082bb144d088637a817300b61abc28a822f0442174c88988f31fa64c3414f838090af1124238480983fe016c775813f0646106c0918c7f0df240ea37ac17300b607fc36eccc11fa1174e02d822f041a08dc0ff917517ce08943f488090de905ce873803502e6215a287c6ab0dba191c81e417382e612d628a87750d562dac886850f11e612d42e943738efe13d47e6837290f33b8c8f8903690d3252c52c8a5d1102289a0b9c17321ce00d442bc831104b439c41241738a2a05cc11146eb81c203640f14173806a215c43491750d5e0f4c106823721ce1bac2aa885b0be2297c4a58a4114b2289c52b8963057205ca434c59918ca003242bc515006a08bc02588570d5e439c11188270aaa14943c2894b1482297c5138a590d360ae4909485787a633ec1e986af0a2a16742b3855490572d5c1cd480390062522251c2f30945209601a87448ea7) (ReplayFast.packedGroup 6 0x1ca24f6cbbd13da3a942708ea293db136c26e8ea693d72c447c087ca8e5304ac7d492ad199e04ac870846f08d600d41fa8f9319ce3ea40ff872900de01c47f7808f261a4a9238ac0dd0fba26aa047c0350e2a023c1ba822e93af090c266921c84eb408c13a8a7725dd081e1038da08d7f139435f4915806a039c97180e291f7157449441bd8d4e06f20fbc1f711f607b448a49979c6e3974704838b1b9926460ed810d0de123ee0fb88fb132125ae00c8ae6926702840d4889e91f707d447d492d8a4a24cc42d480f901e0f42484c9091485242e25982249137083411b85910b12226c3cb45038736140c319490991d6345a44dc21f11d5184630891808d9f153444d459fa2aa1b3a2b9c0fd144d14b62b9859e84cf0754133426b8a5a09aa2a8c0350aa11c0e17387028beb19e42fa49078c6e2eea3d7c4ab0f5d1ff619187fc91e717cc62648db91b6241a29cc6a90a71207615c881c847b0a2411e48f18f8a172a472c57911bf23c4240488992d62a422dac5b51c4921ee50b89d7203a27b23fdca75094628fa21fc43f0ff516d66c4824b1bd9074e0e981db0b6920fe17489ea8e93373c70580f51b9e20fc71c434f869e1d22426d1890142419c1464133826624b241cce7d1d0639d47338b9d1b290f8e1f18be907311456993853284d709ac93a43e38a2a2d141cc4133907204cc1f1890a907324241f28a729067085c7e643b7876e3892298c6790a610b8e61d82e28eef04fc0bccc0d0eed01f60bc807c87433b9c1e5857306f10696378871b1dcd04260d283a1085e042474a46cfa30a1f722c1c46308f10dd6367915c8183160c06080c506e91c5606b90f28cab192c32a87148ba7174c75b83e507c2247225bc839096d06960d28e8e904f42cc93083f890473fbc8b58eee901f030c112470f833e4cc2371c70f11e60f8437147fb88b6109a367cfef0efe1b3c880826c8fef07540e681b28f83481459347b1898e09c22d6c8330b5a237c16282f310651de65978b8905f228221edcb89170a0f6c5b7475d8aba1ec2378c0bf101d00fe01f83ce8ba73aec5b045c5879e02fc1cc45b782061e5a2cfc36f0b3d0cb62ae832c82130eac1ce8108834b3a4c6d1419f834a067c0f145b580fa188a084c1091b5d16b62e98b328b1719e42c5459ba32e039416f82dd0b6a48fa2c5c6810d0e20aa2a4cee911c114c634086870d1620aa28ac5270b59144650081e086af0d5c2a4408b811608ba08fc827023d022e28a808a892318cc248441791122e0a1f8c6ab006a0fc21fbd2cf1f250fc63fb83f686e72db415d8ad2869f1bc450a89f684a728346bf408b811608ba0fec9df0576282a0f4c1f5104506160a0884c829b450431d80e4811705340fe91150b6e06141c08185029a00d40fe83f10b26162c04582e7222a0f4c3ae418583fa05347c383f10b26162c01a858f03b63bdc0a781291f0e05040ee81f903a6023c04585b7060a14c40c48977085a47e42a38f1d1192046412987c081173e1c0a081dd03f2074c047812903b616dc408899707ee022c4bb83d1092a0dca0a6c14d05360fc40a681fd02560a7c28885930b1e15a4252414d87e200d40fe83d3222a21cc77b814d051e3e841738f930a0a14440c2830703d228c45068a70830b0c4c6168533030905360fe9115029a0d3c1c08a411f420a044f38f9714b10d3e55183f10b1e07f44398ef7019614cc00c8035222a05342c5851114ca0fdc7d08281069e0f420a6c3f10b1e105c14d8aa3029a36d452845698c8e199220bc3f10b1e07f40a78e1b1b7a383c6a68dd3004e138c0178aa31b6a23921f8c41703fa0fc414f829502460a6c7d087fb025204ac88a814f006a15a401a8381111e292458888bd0b36153491d456995da387443d8e0f1a9a248448d85c50ad10fc620b81fd222a0fc43bc85b710220c4453283ad17ee1a323bcc1fd0ef20a3c7d0841707e221cc7c9911515920c4c33183ad14c92b2677b8511185a14cc3468a6595a22c8c15d8b628ef314440fe841707e23e4c532459b8d561de42cd4a65a22a00d45328fa105022b1e5068b111b01299601a8381111e292458888bd120e18c41ad88530d5614a43324a499b0238940648d4e87e307f41f8818910220a741478dbd1c1e38741c58dfa87e307f488a8a4905ce0a7457680350af60fc47cb8912949300d45768dbd1afe38340c88902882f00d48fc8035082e07f45328a48882f105c38bc1b11545105e0fe87170a22445401a8aa31f0e189490e91e323be01c420b887515ce0b4a532c129014129262c685870a2200d47c9887319ce265c26c80a110b616dc463808a94873034816486580e62192518cf9703d128b6648853316d128365068f6c8a5728b42958934945b0bd45e64a298c0a13741d9493388c224ca3e5c8bd0f95283650690f487e32bb47078e151c3a35fc27283f093f72bac15c8b4693630af415f8ac4891f117424741fd83fa08ba4d0c5ef1591254e1b7847291ef27ec48948bb9dce2864061837890d325645188a4e8eb32d0457282b913611d1e52182b914511bde59989a905722b7a265c4cb12a514ae17b89408997292415c8a2c882b309c4a541fd8a2a07f21b9c52b1e5d0d560358cdc869f3f341b9837907820ee40078fcf22da2ec216acd83049e37aa0fec22f03fa0b545e0863685ab0b5487281c920d6)) (q (ReplayFast.packedGroup 6 0x3ddc29983c71841002e32184e10a3e152c3df870d0e3e16940054961803e47f240ac94b12c2266c4d48937102a25f2402cadb04f62c2a097c1b1100903ee07d812e940b126424b80e492e70ec41fa48058cc221fa329c153022d127607e84a5093a11ec7c286a90ca6201207ec44710fe195c3268f85073503ee07e80fb230925564b9805b006a255213ac4df1a190316062827491870c8463c45f78bee4c2a45dc6871185202605f927a82ff05fc40447d7a3c61c0e01a918c89b70d4443a42b589b60ad2345c71b117517d67938a0489df13bc38145b18d1617d2247c48f0b610d5e27183568f5f07ec65145498d321eba295c52b0fad0da62a4836895f705dc7554aeb8be61cb2549c1630b39245e0f88f2a8feb219412246b381c23b6c3ea4389806a2462078c22701e10556473815483db07b45918b61122e07cc29b8b5f0ba60ffc1c48a4515250e260f68b231c2a2d7c0f98537071242cc4e48b5887132d7c0f68b230a6e085c5688a6505722664359838916b11ace10d82170aee11b457541ed83da1acc84485568d671acc19b81ed83da00d492b41ed861a155c29b81ed05fe2c120f6c917222a26640f68b6520d6280c5068b5f0d321fd257cc71b081922f645e82f185e22c42579c9a311fa0f9c4d246a78d4e1a7c3508b2c8d4f2e0c3538b3083ef07d482581f680270ae40094aed95da1a9434d8ba095db2cf434b8b4092370174117480fa166140486d4429a29e121426990cd085243e4082462587720fd22cfc0710b3e00e431288d4840b49cc7e283d10d0208121bad17518ca1554600852706ea3fbc40741d1923620aa01cc05d22ae00dc01c88d4837b2bb42a686ab02c600d432f86630c9e126424981d1209a2bcc2c48975141a35fc6c088290702299451f8a0b16fe06f45984af3806a16742b58919141a362201fc4b3007d2bb601a9200939f11748424991835e1292475cf0711d63f324b1d26320460ac20a3c147055d200e4bd8802921f1dcc2bc4823835a027c050801500b6112409747ed939e321a385c70b19951f2610f8a428cab009c620464b8c961952322c16508f510ae8c1842a8c0710e423d4581a52a16bc36b43cb80b600d437b84150a7a49121e4c05b006a0d2e877894a83ff243c8ff81fe848f3b5412381b284d70f2413583ca85e3220c7bc4003a03a000c29e869d0aba0bc431085810c060d2a2c0c6210d3a446c3e487ed0b021814322468997d221922e6c5a30b99162e2b488dc84df197c22392b118ca45d42918c0322f1061e192854d0b1209bc2c580c10b223fbc85988231322258c10d8187060e1a22575d02321b600fa2e2c5c52339058e1ae8ace82bf149458c409b80b6058c0af809a8ff743a425390e31eea0bfc3fd46bb886a1aea574d34505612b962f9852e935726ac02e4ae180f222ba53dc62105e6409a2d5c617088e16ac2f14a7780ca304483c90648d731aa435c898a9033070c64545698d52144c2b441f7819e20640fb48678cf2219a2d5c6570c9a16ac574427584ea3bba46cceef14ee15dc46c9022874f386c6bf83a71c1d03ee07d8c709187076c57e47a78de2230c3d347fb8ff62712461c687268a0f423fdc7fb14f5192e355864b0a9a161c4618ae894db016c1ff4931841a08dc25847b192621ec48e3852900de18c4183823d01e2027211ec219043608f426c49319262445c5368556926315b494f47b19fce46248f587b08ba306b42e846c58aae161c2c689308b83085c2e08143098d191e2a6817884df0c94355839b0d8a191c10d826e91e72f44479454f8df203aa215d29f0856153a0a2c05b006a3d5c59a82b91e42016c01a81451ead2b7e5e0819895af00d442f4ad39da60332567c229045a022a4c8c0c11ddd0fd657d83f4807f457401f82248cbb3bbc1e881d5039a076c604865c8a5b07544c8450f8a5a143a533c31b062e2b0248dc52d0c650dfe5b98b2716ce0dfc48d49ad94ce150c4d64ac9a3fe038c05c884e9523188c4624a79967e38da539c04f1ef63322492c05b124907fe09281fe946328c45284a7180b600d44d283e1134529a6037908e94930bd459a4a3f965a0bd45034a3194b60f8452c42e3a306443c17149c183f640840d949ad8a7e2d524cfc05b159d264e53c8ba30a7a2e7a4b9c05b006a270402d8035135924ae01a86e2918b016c23c484388be30923e0c01f1ef91b761a18031249913e627084db1cb504e656b899f027225c210ac4ed0429106e23d805b8836016a0ffc6f9033d070e33d86830cc906767b58a6882e313e41bc412b908624aa091cc8112e632d2047c7c116e1016e02d81ff198e023c46292ad18fd023e66381231a6e07fc04786130a2604ac0af829b052a070c0ce89eb190d04ae0958ce7111a1292047ccc7024611b40ff822f041a08dc66c8eeb041a08dc0ff80351f523e4c0b8806f00e20fd40478fef2619048e0ff86dd146200d428b84f5198e035c1149295147e057c0918993003601c48794a3f825607fc4bb4a3183fe331c117820d046e04ac238814118fd076632b864d03b1289e5708b9505762cda50bcb2715aa0aec5ba4a1597162ccc15d8ade940347d438d49f7965e422c5c049cb970a422c5994893940e422c4fa42d780ee040c16b8c048a6314c423348238182208a095c41b02551ca64498a508257016c09589cb00b6) (ReplayFast.packedGroup 6 0x1c71f8e111b8615fc0a9871c800f001c70d8e5d1b9a071e0a986050f81001e2bf8d3b23fa1ed400f871f1b9e001c6dd412798c203bc093417f802a0a7411480ef039a075413387e922ba1334273829b051e049e0938d571aaa354c6a88d591a96352427c851f068634fc1058cc2824f049c7278e511c7638547018e531bee37b427c851f0686330c0e341279d42049c7238dcb1c7a37c4034801f04121b72093c1270afe386c72e8dcd158638fa093c17f024e379c70883531c2505fe72e8dcd1c7e13744b0412789f234ec38e87b502a61adc6e28cdb1b85011602182290df202dc06a80bb0172035c05a81cd00b600d40638045066a049c7128d4f1c1a3afc9188e271d7e0a0c3798f0713ca17ec1bd83611c422d0c70f4127839a010c19a80b90df2011405b80bb016a076c0bf8127043e410447188bd0292125c7a14127808602e40e683350df20114114817f024e23740a44127824e0a7c0ee80b90df2010c02281cd066a075c0bf80d500b6073c6ab8df31b9a38240a982c711522612093c1dd0df2016c1508125024e4b120eec043017202dc0e683350df201140eb822901aa02d414b80ff02160a0c0ee81cf049a13e43008d491bea37bc1d98db883bb355c72c8e5d1caa28a46e641d783ba386a022c1d511fe0a0c1334043817202d40ea8043008a0a7499081d7034507761268de683af011406a822f053a1be40a18043053e016c0ee861703ad07766ea8d4f1b7e37f40a982a512e1075e0e68045053a0cd437c81430172075402180b526420b7414f80d500b6073c6ab8e091bba37341558df2839f016c01a80d30a7e066204fcf75013d048e09189b11339048e4fd89b4808b1be40a1804301aa02ec05c805b006a08bc091851721d2073c0eb82a10ad2049402288151c520f2c70641d7802a00d428b81cf06ba43a414d8613111a0c4c0c4885d132d073e05c81d5067e32bc616412381aa08bc28984f302461be40ed899e8247035405d80d7039a048a021c0d50176035c0e68043024721e4117404386ba02e405a81db039a02dc14b889504820a3c19a86f9021603fc07780bb01ae291c0218a9704822c1c1198de91bd637cc6dc82ef09c6278a021c01518fe125424c8f4310ea010c169401586ba08dc1908323063e323400a8c81024608d45f78c7d104644ec1528c1518b60c6c65a829d190e0b1c55b8a2309720bdc32f8abe8247005411b8505041a08bc03f8c81046e0c840e781d706460c7c09181dd04860a5c14e8c7d0366321c1a082a513ba0ba44ed4243982a01fc64080150a0a323411b8321039e075c18f8cb50ee6181421a883b18fa0a3c0d987ec83bb320400a8505046e0c84191831f052a0a7c14d8c7d196a1dcc64382a50c0a2af41748acc824700542828c8106460c7c0918c1502ca0a7c4874123821e320400a8c8d046e048c14e828f196a0c6c63e412380fe073c0eb83be802b048c6438015046e0834190868f04864764655825b046a08dc0ee8321039e0c8c62d8bef18fa208c1638c15045a32040b48bd3054a054c4b7425b991a0e941d58c9918163282121c321064a090c03f912b046a12e411b83210646316c1f58c7c848700544428c8c802b096c0918c8d046e0c841918325190e316c8b38c9920aa44ec121824119622fbc2698015051a31f419482a519010ca6128832106460c7c5118a2505d60bb453b425b82460cbc25d8cab190e305464081dd039e08b45e9816902a644f419484e9129a08dc12d8c870642092c334897e89d30c84192894305d2257225dc123052a208c11b83210646321c5f78c7d04960fae1638c81054a288a197c231024614dc197882301960a7c14a8c87196a002c63e43bf836627141a0ca7318290cbe0918c15190e32041978c7d228608d414b8ca519ae32d2197cc87046e0c8419182c7054a2ae2149c0590035048e14d8cab191a3054013812305262fbc11a913b18fa0a7462d8cb5045a341c64084e5086a44cc8a48bd28527323403f83ab110a32842c7832e82470a6c60a8123191a0c8418f91430526329489b8cb501ee1394781875b0f8a19545658a3a8247323414e8122865f32341d28c990cc644fa18dc43510750aae0a982a5058e25ba0ecc0f5022d0446223911f07ea0efc088847108e6408c30b861514da022c8a584cd2562165a088c3f5077e1894223845b08c20dbc0ec811123ee0aac185864d0922126a155c4470d0a270c8424111888e189422d83f5077e11840ec81110782447c02d83ff118e1a148af90850cbe022c33f822d0b2d07660ec817c841f116c61f41c78c0a33220c5c153238902b622d80ac80cf13842d2801f0d7e1aec19786410c7e1d54033875680c310d401383410b4a03d41d785cf0fde20f432a86410c7e1d543ad81e503161c7c3e291bf2396447409a90570bd21cec39f87390e56071c3d982ab00c2146c10742cf804e10d435f425d887210a2056c439135e00541f54067871621440f2871f239605b48df85a501ea082c21a8027068202b4167851f0f56019c37d84e90975019e01580670d6902b62f4831b026a03d4105802706821cec39f87390e561f840e387b318f63b1c05684e90afa146c12e85648fcf16947a646fb8df61f9c76346bf8d7e0262539c191190d26a626f92f49337396c2d28e068f7f00c453945cf89c2173c7e587ee8a97))) (q (q (ReplayFast.packedGroup 6 0x3cb210cc35d191e326c10c8247196e1f5c136842d18ba2c5c3b88763264610e4653426d81ae037c5d9805b0ba210d460b424786ba13542b1821900b632dc123842f086a134485585a6848f1f5c2838b170ee21f1465b82170aae18f42e58601114e158430285448433085c1ff8584842f12ac2548b7b0b0a1f5c01a80a1196e1c5c644858f195a16442548497232e29bc64192d30c0a2e0a103c4af095a0d9a0cec3a30a3901d603a867c828b31bc30840f18c9e15342b5826909ce1eb423840bd9732422c4d6408f811e039a048c059034d023e2ab8043808603aa037c4a3152e023c0378091105e2b5401a8b7300b62674164874b0fc21cac35285bd017a2dd487b90970c1502f603780b9006a2dcc02d899d05921d2c395882f15aa04d496b8a55017a15d42b8882c817b00d45b9901724c21c0c10d8e1b12622c0a048c82f009601bc02d8035017a024456a881d133902f6535894f145607bc73282c881230bdc0788b7680df0c9c02d806f105e02f409182f70bba2272037c14500de0244803406f905e0c9c02d81230baa177403782dc828b20bc0a283d300b608620a2c09100b63d6c15b82068123016c9418206811f2a5c251805b033a023c0488145048e081a0a2c145216624ac70a4145844e039a048c4a3152e0674048808f04da085c1998035028a28cc70a4145864e016c0a282188667400c1e6426d817243f413642b78172085c93092090d0e0ada047c19d064e0f4c04783d300b60864123c05b106611ca05eca2b0572253a048c0bd03f602e404890b324b60fd47ad4091812202e41138c328433422c35642079f2e1ab2048c0bd033a02e40488219066502460fd81890172031c136925b2572413c3818f771b0247047ad86b300be081c0488e1e817b02e41238219060a02f2123c30524c215c42ba851e833b0c9c173819d24c21ad42ba857111a6091c28fc17b10a5091e19388d303f602e4136870324c215c4173925b1eee091c76d896a833b0b9c05c820d0436085c10c819d06670ccc04b8227238102f605e833383f61ffc28f419d80b60ccc17a8a2b129e0ae40ce4333864e234c35e863105ce016c01a8a0f1272278435281ef05720ccc7f3874b0e0608fc395853921ee284235ec32714720bd441f46b581724984136870303850ade02b82b68d5b22844d9468f8a7a0bdc7e445358a7a4c92251cb27006a3c7c5558203143e3dd4871833513aa2aa455682ff0a7a128c54144b38966242c26c86e90a6910a66e786051b95005600a842881fb005407e449d802a127212ec01504b9074600a81d08d13005492a4685802a1a2233fc015115d167e00a859e88570054215464b802a192a287c0150a1d07fe00a81fe8073005401c409b802a026a2e8c0150ba119f600a8ae08cd30054432426f802a09ba32ec0150d8916ae00a85aa8cb700546014641802a23620b8c01502e118fe00a8ac88c23005432e42d7802a0b5a2fdc0151085173e00a892c8b6f005449945b3802a16ca2bec0150c21140e00a850287c700541f14569802a1c3a0cfc015033d159600a85b6891f00542474185802a06122a8c01511a9147e00a888a82070054081451b802a1eba27cc0151849068600a81a08963005425844f3802a2302274c0150dd5139e00a882a898b005432d44bb802a31fa25cc01518e1108e00a897887d7005445643cb802a2ea21dfc01518310ece00a86ce875700542a8427d802a09f20cdc01503350c2e00a830a873f005442d439b802a21621c4c015109d0dee00a879686c3005441b4353802a3d221a0c0150f0d0cbe00a86d48653005435e4105802a0412192c0150cf90c8e00a86ac85b700542114269802a0e6a0f1c01503c508f61f3908a802704e45b08b2315a2004c4cc406f802a0c8c037823d045e09a44678245043620b211ec32300de0e7c3ec8ed5048a0a7442982db047a08ba191c6170fb2178c40980351daa3e7c05042bb8576277a0cbc1eb1e663ce40cb432183b64c4218fc9d3121908de00a81f9106e08da16ec6e9202d0b4e6ab81531b990aae00a885484d70e2437140fb802a03ea133c015180621f212dc5d709b1069e00a81f9112d036e00a882301aa036c0d3860e84873e5440785328483005444f423783f21f5211ac7030141077686d853304d5075e3548c430ad2263c3f941cf941a016c49b8999011a252a0bfc0150fe905a602c8168824f198c844410d863a1d7204fc4ed0e15001e02286f903aa076c147810d087602d404f81db051e001c11482af0086035406b822900b6031c20a88b2800f035411780070df2035405d80b901ae031c0bf4007851e0a7402286f9008602dc06a80bb0172035c05a81cd00b6031c1518143043e251c3798c9d0cf20dec003833d038e049c4188d4c808b1be409292bc808702ec021877f008a02d467881db018e035c05c80bb01aa1be4021804502fe08a41418bf905460a7400381c7024e35542758d50838f393c2758e3a824f031c0938e5b1b9638f4703801f237e00c4951412780b600d42758e3f1c2239046e1857f02a618144df40078452049c28c81c7041613147008e071c06001c6a541c783ae071c6ab8d531aa235646a584f91a7e0d0c66141c7839e394471d8e151ca6371c27c81c683af396472d899b1b9638f470384f9237e0d0c38041cf839e13e426e8e5c839f) (ReplayFast.packedGroup 6 0xe7c2aa401d8076007430b811e8077162400e830b0a4a1eea01cc35507e900761ae801c804b0684189401d8d5e00d43d88acf0c36028446b85f3230e027448587cf00d608bc1f5891a800b001407d8584801710f41074005992a0014653825d191e161407e819f00150056035806d0cfd002e00a800b05922f8c3b486d1003a3382005c00b087a005401291450b0a12ac254847b0ef62dec2c0805b08ba18bc1ff859304d10096005861719590076018802101fa013c66280c7003900568a886b70f6a1da43a186d109be0094005843d01fa19cc0dd81c50cd612b414e829f052e00e4136803b0062005460f8dbf183603cc300804f22de09d48a280c7080e0afc31e91e305fa0b1c6094015a2a21d943b787690da2002c21e858501fa331400a821919aa0674672403ba2a21d943b7800b087a161407e801504322f6c0ce8be4807303f48a886b70f6a161406e913104e90096005802509be454435b875525520a7c60b40258016161400280250eca1adc3b78755007200ec14f8c36807700e4005843d0c2e2d6c00585bd0ce219ac21b878d0fca18245b14039801610f425784ab2552130427183830072051407e80151a4100e607e80151a3d0096103824717aa089c1168c50800b0d7400280250076308a012c025000a4c0c3c1844d048e31141148247188a12bc6808d0f044e2f5a012c005004a32ec14b800a804b001400580fd085a00ec012812f19d203dc2d480f90f161e0c393844d04fe0b1c633803900b6478a01cc56301fa002c256803917ae44a4680861723ed00e606e80388077001407e809b0ac5009676c8c22800b0014218802501f21e0c226803a804b305c07e800b01360a642ac4005800a1d5435b8781260600ea002c4ab095a00942058409000a130c1ac40258f061134012803ba2a2091c00581110076185c1158c0f089e191201dc0fd186e158462880dd007504461038bcb053e002a012c783089a091c1038351001604440128be3179e185c27b8acf0a2d00960888783089a091c012855f04561582012c02702221e0c2268247004a089c6284025848e03f4115814518aa00940e88c4a828b002c30b858f0c9610aa07ec4a916be05f45f884a9010a03f401a891c81fb16141ff858507ea016c0a285850016066c1dd80fc83372fc416e83af074a05140058d210cbe21fa0bec1450952281a0a2c00b02fa197c425800b02fa1f7c2c2877b161e16440cd856b068a0ccc0a2417d8eda12542548b5f02fa0b741a88bf109520e941d78d21187212141b88b7082fb16141fa8367056e4cbc0058bf105ba0e941d78d210cbe05f4252876d0b0a1dec10c849106de081215bc00b0b0a1f7c1de8451091a108c1dd82b686cf113c00543458cbe111c2c685870c2e16ca199c5250cbe111c18585e285bb12b42548b790666002c22384a90016097416e8c2317e2281c0c88c1d19d10cce12e8bf1001612a45af833323ee016c48e808714b10cce00584a908da3334942834711310b76647845300150b268a8820717c503e62d480f908210ade00584ab09522dec98a848b0615097688f800a843316bc32f857d22f2207c2c4830a822308648a340fb8222002e1ae800a803b3b9461b400b991e002c2c2801d013706b4224809b01f500760058585003a067e06e8065807205842db401d8b0a007465b84ad095209b43be819f056e18945af8b7900ca116c1d18d34833f32dc136877d0b0a0b240cf825d1861067e21a86bb033e0b743aa42c9996e09b43be84e5003a0b2421a86bb17661d5421c82dd8d6e081c5ee42c9979630e4615820707460fa215bc01d196e30a46858d11086a067c0128d0884db00840138bca83a303742cf83bd07e9067e25584a908720742012c19d0ed64902005cbf1033e32dc00e84d7004a134421c800b04da3b642b1426d804a134421c807f095612a41a88435059207462428bae8017067c65b801d09ae0094268843909c212bc2d3810105360f64128864318d6135421d912f135e158c2ac845b075e002c2a58506804b00941ae8562804b009415b419f996e07441368025075e1f8c65381d1033e09b41d784a908722e4215bc3af0fc5067e65e8c8f196e074401283af0fc610d4653819f182d091e25784ad06d9067e0e883af085a091c239845f033e110a123c3f5020212ac25486f1084612245cb419f8202067c10bc6f107e9074600e81d11a0632f400e81d11a0612a42228b7083a3009465b84e5003a12ac25483850efa348469a848516f500761ae8c8f196e139400e8385042e2fc20b2c16516a1019625684a90efa4ccc5bc401d803a085c5ff8065185612a4224824719da2d7c52c8087049624743818c6c80cb007464d8cb706ba085c00e8bf100ca137415b8c8e80cb0b2403281d1180d019616e806503a2347a16ec4351a0207462c788a70856184c8bf92910961019603284e503a101960328d010b1e12bc2558ba517f618f428c8bfd068a18044788770859313ec26a856309ca0ade21a81d0803b161410b8cb70a4e154c2aa8bf1056e2f5400e826d86ba323a00ec01d095612b4254877d194e2dec5bc8413083e09b215bc0350b22162429384ad095201d41cc862f09ce2de20e8c3a5260e1dac8d6414589ce07442458633090e14040a2426d8b12164424742478cc6264461542199e26454210bc219042e)) (q (ReplayFast.packedGroup 6 0x4a442a9839b0a4e346434542538142094a15ac05b14e2266214cc80909350a2e1d6900310e90a1e2ab85f309e62b9206ac60f01aa040a13fc45906c633e213ac4cd044109b62138fcd2281097e155832f044109766e38e151c9e354c7298a291c9903ae00380ea84af11148eb80490935094635e8704849707442bc848101a623ec2dd42478092155a110c1630a2d082697f84270541081e6168312840b3b5c38f840f217d07de3c48d1a83af11bc2368f7e82f713d40bd41ab899a1f220bdc16319bd0326895863e801b41ac006883102c6081401a81ab221a3f3c02e817b02c6081400681f7105e03240d5822b044220a4127820722ce075c1518189041210a41ae8019049618147138247086a38d2125ce2b051e3c1c23b8748844307dc0b181ab040a44347e7901902f620bc01a912b00ba08bc10f820924520884142823783620a820d5c1d703ee058c064820502f620bc1518035031214dc82a82070496396c715860704a201fc0d58429046e38ac6ac828f02a6007c12b8e0b0e2603d43a681170dbe1b8438f873104f20b0411992a711f109460eb81f7049638ac0b180c9040a05ec4179055054606244148209051e10a43068e0b0046089c07a8d5902a6045c36f86e10e3e1b2c68d916f1cae0d24720424b82c608140fb817b105e41540eb80c9054606243028e27049620a4104828f0852381c306802301ea46fc11387251aaa1b94329424b82c6075c06486050362389a123cd55051e007c3f38e06846f00d40ce41d783ee058c0648205009241ac0bd882f006a200c0eb8207049620a4772842902a608dc30280651aa908de01a80651ab108ae72e86051cb1075e82a912b1052097c12886051cb903260bd800d20d60124064880303ae23ba064c205001a08240648219851e2f7a107c4dd1ef903260068205019211e40a58c9d03520d82064cdbf20d6003410280351b02201c23c85fd260a353c0a989bd12022654064908a84130034102812d052a4aba0bdc20502c605ec80c929c82f705ec1028305253a2fd4292821f10a5081e6f886051be90816006906b0c6d07de00691f683af0bdc17482bf164103fe2ec86d6801b00340b184d3099e28f2006c00d062a01248ba400d82c60c5401a800d0b12099c2f980490aaa149c1fa8375045e017407f81a6828f08740a341d19112456c53e41c582c616620e1c703202d06ee5698420835f007418a41a7806e0f4207fc163006a03fc48d419da3c2017490b8f0b0649066e23383c10641061e6ff8e331bae1c84716417d8c2e13c45fe91b70b550596797840c828b19041fc410d81223e1a02ac0a903ed0126024865f00a90016002810c80cf00140334061800a0182091c00520f50446002907c81fb001437e40fb800a1b0205bc0050f65015602485e10092177402a847a816b38546e381c71aa638ec8938c5719890156094805500921984038c8070fee024440840558092193432b8055065e058c2ee851680ab015405b8049230e193432b91e3013a01c42eb84b3002a08ba024c0fb093201240d78129016a1964145849922a6012207dc499009206bc09480b501e3193c074c16325220aac45340b58b1611ea024c0f106224a4c02a8f5901e2126476c83110542281452380490d52196405a86a90cf212641888fcf0e5a11ec09f8236816b02d41ff887524520eb205ac8cb144e0df2024c3110092162c02a80f100920c44150832903ae0ffc07e8f5909323b645028a470a6e154c8c680b50a4e419c3fb868d0aca232c0fc855a8093012418880f1093203a4332862d0dea1ddc23a40e9a2fe23ac238404980aa3d6407884991db20c441508a05148e01242a980b50a4e0ffc2e9868d144e3852024c05501fa3d6424c8ed906220a845028a47031203a4332837b00920b648c48a7f02460e9a078c4990d560c4407d811101e22a4a088c4991db20c441508a05096a3d6431e86d7148e16841428a171c1e38741678dbc81ff00f411740f181e20fd207ec05501fe0c4407e40ff862204bc94980ff079a01540978eb90622126431e81891db2044408f87a9231a09c2097c6ab0ada2a4a08fcda91c8638947188e511b12094453b4111a3121ec48f184c7038609c207fc4971e1e3fbc1c940fd87fe0fd40c380fb82c6206207cc57f00420ad2074c63124ed02de09f85b6816b1f5c41a884c80d304fc0d3405580aa01a424c809701ae1544311805b08e501a60fd891500d206bc24c822d016a196432f8164816b016c46e931480d307ec48a805706221f5202ac1fb1eb201a48d580e9017602e405a811f016e475402a849706120e546d48728816f047c0fd806901d202d405c80bb01ce46ac192909901f603fc9458497035e0e541c485b50d1a0edc51b406981fa02e437c806922560a1c945406981fa03ec07c86f901de035405b811106ba3b8c09780c71bda38ec7188d530412008472180690db904be04b84970729044607e80b701f204441bb850101aa08ba088c0fd01aa03ec088811f89323b62088ce4f1c7638c46a9802109be00c402d80c717c249642168c7681fb07ec0758057012e0c8c02d849908e503e60fd80f881f707ec079892b01f302ec07580570176025c0fd83230742125c7978483099a452a079c0e9017624aa04dc35d011501b65c2891d140e2cb452c869b009f1b6c0df88b68077) (ReplayFast.packedGroup 6 0xa946278009042900ae01e81a6805300ac017829f006600a4016806f008900b621c845b234612247c184cf243a448c02084230ad100a60198e3100560a7c7298e150052354c64f8e3b005a08a46ed8151022100b671d802f087200ac14f8e53006638c427280291aa6008470a81011c9e071c3028c2f0b8e3df422a814f135e42ac346402b805e10e46e380291c2a00ac213845b1c7611546a98153003e00b436480b50d6e08a478d8dda80df393c21680c5005d01167278029021100ce21d802f805200bc0198e53089e371c70a8297005500ce2de802f085a00a41ae81091c9e00cc2248dc6805f00bc7298e4d005202b46e380af1c6210bc0848e4f013201146c487ef0eaa1c7c70a82950452380c4208dda808b0a6c77280451c4a424c956806f094e078c12c81fb052a0cfc1288a38813339440178e53015a371c01480af1c9a38c421781091c9e38546a980210b46046c31e811d1c76026458487550ebe1c7c36888471a36044208ec4f50442184c32e411b9c9a394c2d180291aa638c4010842f0d7d02be0568edb1b8d02b601780ad1db200ca056c02f1ca6393421980291c9e3b64084402f9c9a00bc14f80af1b8d00be017829f1b8d00be72680f70052354c00f8e1502a6046c37086cb005e393c4ad80ac805f00a40bd802d805a354a014c35d1c2a04746e38e31045a393c08f8e030052394c18d82271bb500a608e8dc7023e08b47278e31004e00a4017411f823e0a5c729411f9c6204746e3822d1c9e009c21a802e823b08b414f8e531c9e089c6ed8e1512ca044614a8e02821338c46a98021005d031622d8101084a12244d7843f1c06394c2828e1512ca376c46886f108463b9c4008474805f38c40628dc71c2a03a472982971c0603d44ad8d53044e00bc6ed40e98c0a1322062ce3109be0d643ad87c5052a0a7c7018e530b4a350470a40af886202b676c8e308067394c1168e311c9a10c407b8d5303163852016d16f1c7500ae0178ddb045200ac6a98153003e380c07a810f1db210b408d86e10d96331471d844b06920972015ce4f1aa6054c00f8e0301ea043c71884df12b62144218842d1ca639342d7802b054600b405a8e3b08aa3df401891730c02064c8bc84da805b234422d915d22e60f32015ce0301ea38c44ad842d02a6214472984311c9a16bc14e8e25003e327c01581170dbe1b8438f86cb0e6209e4662800105860b0417683b71c76031c3009179015a478c08f402b82a6007c07a818f031a064401586c90d9a1c7c3998279058617e4160402b80a20004015802d022100be70180f5054a00cc6a9801f02a600bc10286c900a100ce701822d1c9e00cc057829d1ca500ce70180331ca602be18d835d1c6100ce282820d045e00a471284ed1c060a9407a911f088e38c401386c31c762ba4515803304220964057872504f20b141db907503bd02be01386e5023a0bd41778ac507be2aea019c0f50e121c1c3728723023a0bbc13c4029844e376c70a822d085a447c71884311c9a16bc14e80290c0221dc8bc8049209a110414582088053389471880271c9e137c70182a501ea13b464f8033029e00a43da850c8053380c2768ed70e3e238410a821104f238ec0148259058a0edc22d9167135500ce15280f509da0b0c39787350e663b5c38f86e50f7208541088279022e142401980af0aba05b4163818f006f03f438c82628027193c074813901be012409381b70026017401b803d0c6e0d7432f81390142196425a8b1d1426149c1e883f90d1a07b2009c01306ba04e406f80490142049c0db86590cbe08bc31b860125a6408c50688c91a8a363c6c58d731b0a054c10740138272037c02480a1024e06dc33186590c9e197c29b810f06ba073c11782950386242c31b84b50d724b4c8c68443089215cc29380c5028a27ac009810906fd073e02e81c388924cc20dbc1cf024e037c0e180490272198c32c824b0a520e7c293898f0142229c1ae823523c206dc11387a707f21a3491b424b839e154a104c34f1c49073e0e180490cc61964327865f0a9a06f44ba86d70dea08242fb41c3839e070c09c85d30cb2198c1ff835d009206ac48485290a4e02842da868d14a108d611782ad1dda2b1a0e7c5230eed070e09f86468273193c32c81cf01be198c83f865f0162070c11a824b25a6016c01a80490c92154c293839b0bca14dc44c92310272094c15b91a507a60d8c52284591531094e4e4826b148a2a52125c05b0c6d08d6058839b0c9e19640e7805b006a0a1c61e41cf806a4a4412f40f180b600d4125819881bf01240e7825301e2196432f863d06ba08d41fa83ff00b62d442498449087236f4167929101be45641cd88bb097508d61ae81cf0cc6193c32f863d0592124c22484391b7a0b3c050823522b241fc058840d23be09ac5888e60859f366c6c88d970b460b3a164c1cf04a603c432c865f16a2016c2e982c8839f03c432c865f039e4b4c0248a0d00b611ec16c835d0cbe094c03f863d0872154c15b852704d620e216cc65f04a6196407881cf25a60124506917f106a0fd4948855311d6149c2e791a4839f012416c82dd039e03c432c865f16a1073e0a781ce85bb197c30086630c7a11142248a0d1b7a41fc16e8191140e3dac4fa42dd9cc6372472f42d98092231450642c981423652129c0350092094a15bc83522fe)))) (q (q (q (ReplayFast.packedGroup 6 0x37402b801321d2005c1f984e907ea036403b805b08e60c8c0e9838f0935005e0b8822d0026200403b80dd01b203840c9860f00be05dc00b807d07ea189414c405f845a004c07080d902e2064c307805f01ba01dc01a85570196235c5a590e9018e16b42528e291b020d74216817d1c3d006602d8035170e2cbc43789a4802700d40098557003201dc0b880dd07a608b402d8e1b02e608ac52d89570ff628bc52690a303de28845228a748027006403b817101ba08b402d808900de004c0b9ce5d1cb2032c113835d05360a3c6ee8dcd14f220ec704408980ee3f9c871804900320f4c02d803514b605cc0888a1d10622c44196401980ee2b5c7f390e3009214dc06e805b003201bc0658227051e100c078401987ea2b5c0bf90e301ba0f4c492818100320ee429b805b04ae36d4044895e803314dc12b80188303037403b805701b206042748b4d152105fe56b8173a1c62902088c0770ece24fa03bc077044e145203bc17f00ae037403b8afb0302128203bc035022247b433d91fb0d0613a4098807702fe1c0c06e83d30096016c1ae8173210a005c173819d08d2052c00c8aed133206648218fdf167506761fa822d00b6280423c411189d20fd40bf817100ae0374070822d00b648742c18463099a14040888953089206743428244833b42b446b817305a21f5203bc0d901c20414307807700d105fe05880490e06038402d8035093a124c8b591ed033a05fc1138826833b1c0c02d8767060e13a4022858282ff275c1c44069887201a20bec3af214105c60b88447083505c62ee85df00ae0374070829f053a1f54252410180b62e0c505892116622e1c0808a5c82ab223c04281fd13e904ae0aa88e7025505161198619249e05b417786670dd9044610d90b281cb2a243f88a9a80f714a40bf4073807a05c2038cb3511d20be41ed402f8c5a18ac3f988d6804f04a4038400b80e601ec1e84009804e1b9c08b80ef023210d40ec810f06a205f4004800b1c16291c21a842d084e11742dc8145044e4c14136828f247e166c028802f26920fec171834b1cb900be02490890a5e24ec49a84811ed5002e004817d004e1b9c08b80ef023210c421681d9052e381414e932b052e0f1c0058dfd26560f1c6f2802f00922714126865f1c1100be2d7887703ae33f4401400b987e117411385af0f26002c99592bb005e140a028c1670cd20a4a004c6d10dce046401381d9022e00240be80e501de10c42168297022216bc61f932b0016115422e80511ac6356c26f9091005e121c2758d5d04d20dac38d86b70eaa4aa41ce83f51abd04460288d6081cb10c421a842d004e382c07280511add039601383510b72109c072814508aa116c0288d711ad2137c897848909d635ac1b586b70eaa1ed4954850b073a04442bd8d6d1a8e12e41ff417d845a009c36886e7023210d408b800902c601440be8d5882bb020c0ae41339e3e297c5c281f1006a2e2455087db16c901962698527143100ae0159109094e33f419a833700ba072c33c803d246500ae03282270346080c02e91e1033a02d4859802b0dfe04cc057402b8a664b6c01541a380ca440c113847908aa11ec2168ddf1c3a0a3c70582a503ee180c72b4065844e012c02d816102ce02d485981a300ca1bfc52d8133120a287452c84bd03ea2bc20d1c2ff0711067e3b388c3098906565298a4911d105965c382bf165d04862ae8fc881ff186459e40c580b600d44b48a8f057e2aca050c13910cd02760b280e680d70c145fa8281253a087c760863911e501a602d84e908be11ca01cc5d30051003601a80a102c6065480c906b006a48a41ae8ee50af6478c9168039001a383c7098de71c3636f40cf80270a420e8c1ab828f034500e601a809d00d6461c3e780ff018a07e41a08069099e2b7401c4069806a461c04e806b00d2058c0ca901923c648b48c48ee5051a08dc0b1819501fe165c2238120833f01240c48e0f1c26386c6de8dfb14ae0e8c07a8ae70caa383414e88ec832b012406281af006a16448ba8c650aaa461c04e839f0f9e01ac0ca81f9068201a42ff4195818a01248c7803522ea057c916918903120d74772800d1c1e36f41378e1d071637ec0cf889b011503160b180ff018905a671a8dc11c72375c41d8dfe818b167435580350b3248a48c48c65034a031207fc56702c62a8c02480ff0aaa166207fc035154606a493f8ee501fe1c5c150856d02c61b5c142847f033e08ba07fcaa300921a0c01a86d701fe16bc9149084815b0f4c05640f387a603ca09ec13d02d105460ea8150828b076c0a2419385b627e20c8c2e713d5063e19385f4831b1a042d8418b8502258a0bdc03d0e2905460e482d6828b072c2fd412785020aba08fd1750aaa196c3ec40758eea01d41cb856b0a1e06f42384075806a01d404d411d931a3f2208dc1e91e6606fc40b879e8223359c1d28d6a82130bec0f5853d0a6a19bc81340438086039a080c2f50479037e01a8246816b0ff405a40c584d600a205aceb9005102be1ff802880f31bc400d80791dcd02b65c6892a80f301e40f1409987a6174c9ad891880df35fc23280df174a386424f8de70536018c2aa8dbd0a32149c709835d04de383c4248e1d09be10d48d687550ec225cc1c340458bba162a020c6a10d3a292a019c6970a760652017c6150cae21da016c71f1dae) (ReplayFast.packedGroup 6 0x22d201ec063044e018c2b5805f007a1644195826908c201ca01ec063007a453402f9174807b01a40318035007a45f402f852d17ee2e9a034c06302c600d401e891b02c215ac0b3807922fa017c08183c5020e058c2ed828f001a06cc20c406382c608bc81184610ad6017c01d855506ea0e44396403b8b2200ea02fc35d00be15ac031808b008e3c441e5406380be15ac01e818d0735017e1ae86ab0efe022c01e864f077d013601382f10f9500ce00280e7044e42cc495402f88d62ca2011c0051b522c8c00ccf9716bd005e00280288027001407340098aee0802002c02300120f4c01a8033000a23344fb4005802600cc00b800900b6008c324800501620f4c00c8b83147e2cb45038069005e018c072402f80b6268c05c882f04e611f456c4019802600cc00b800900b6008c324800501620f4c92487f10f421cac00c80e5017220bc139820d120d00661e9807c802700cc00b802300120f4c01a8019005e004c4e3908b16a62bfc4fe907301fd006601980170012016c01186490c6e2d5c417804d1155004e0028017003202c402d805f017220bc139821b047e096c183847b0026054446d405f802e008c004805b08f2498c07840338066005e00b80048033001400b80050162405c004805b004619241e9803300be006403b80e500fb1f6c1eb4077800a02c480b8023165a008c1e980e5006a002402d80230c92063c3a687cd07a6018e2ae8ff307ad006601a8b8100460f4c00c405f806600140589017004600241e9805b006a017c06280d30b7e271c017908b13fa2bfc0a28b3c805f00d40178b4e80bf00cc00280b1202e008c004805b00be07442df807700c62a344b382bf156101de4ae8a81057e2a12031c3d30d460aa44e886191515017e019800900b6008c3248b57009b1f6c91b403380460f4c02d88311fad00be02d803517720afc4dd4023a09a0012009c449054100160048035005e080c8fd84a71d5a1a4c1738033009a296c4e2805f1df228dc1e98f330f3e1f1c377879d0e6e1e940f58013018e0c6453d8741032e18840b68213059a01fc0318f65004603d4071809301461b4c07d870d0e3e08e462782a70009017e02d813312b10136019802f094e0b9c00982031d5a3c7c064800900b6013402f894113b201dc4f9405f8012080c78f8ead00be47ec34984a7011201f4543855d12522c52044c05b12da1574494899880fb01dc30c8aa680ef08cc0098d491bce054c14d8db880bf00d450d8ab5163e05145d0404d87a6016c01a804d00ee24f402f898280ef0f4c01a81f100ee27bc3109029140501de00983d3006a017c03b808d0a86155c91c8a63021e0b4a02fc05f14f501de01a8b1280bf3ccc3cf86ef200a093c3a0404d87a6016c084892f03e2013433792fb140501361e981f10a6900ce01a802f0026080c7568f1f019229645c2804d163614f4531855700650136017820322063c7c75680130192129c52c8b85006a017c6f385570466013470d405f9536004c1e9805b006a407411989bb1772352415e815308f22bbc1488db8806700241e9803510f6004c6ab8df30012016c0198981130e0b4a019c05b006a08cc5578967154a07940a98032805f0024017404d8a7a2aba004c07700923dd44e6800900be025c06b803514b6016c02481ad0aa204c4311862910d201341e4853b0e8d013602d84cb009227340c4835d002601f44a48951128a355c71b8dcd0bd63fa4026407d80260b4a004c077009207ec0c4835d002601f40ff83050c7e3c7414d829d0a8e1bfc0a980091c6e29e4026400992aa0b54004823a80fb3dd402d807700920f4c01a8097011201f47ba8077002602f441182d2817b0d7471b80131aae022404b80d700b601240fd818912f63e7c3488623017a06b46e640bd809a10b421884f91ca90136004875f018e04643f586e11cb21b2c02682291bb9022604481b11c51022602483d3006a02f203ecb99079226b443782b905ee264c57587590a7e2bd203bc3d3006a037c0248f751c362e643f889ad23d1017e0fd8013122900be02d864907a600d43e5851110be224c4e589f71df2047459640178026005c11780b10556177401740178162177400b802f0555005e35480b10bba005c96983f5204602ec1e885271315005e1ae85dd13da310c87180b10c02004c1e9805b006a031c024807708d2408c00b88dd05ce47b40f089f7200614fc02f407780b60fba00bce591aae38fc00b8e3680d31f443e987a50ea2492480d8b2c8083016c01a92310a7a1bda010c6a50082293200bc0210f7d004e009822d002e09242f785ed188605c406c8077100209c435484d901ba028414d835d11920444070856500ae13fc2f889a100b600d41fa83ef23da0e3421683e304fa01a40378efd0dfe03a40c3406982e208b40098801002e038412485f1006a015c4d091ed0bde17b462184d907ea0e3402d83e306ba028417390e901ba0f4c3de805f882a36d200bc171002608b446b90e900ee015c06c80e100b6005c1f9805f06260b940cf84690949017e116801321d2015c00b83f305ce00d42ab81710c0203741e9818900be04b41ae806913da232403e8a5b0f7a022472e8e551b9a33442e6408981da14ec8458a4e80fb01dc02f842d002600d42ab818901ba08b40b8801721d20d741d382e707a602f40b9405f81c2)) (q (ReplayFast.packedGroup 6 0x2bdc1198003116218bc59590310e7a1ce438c80b710e2179c1068fcd1651006e005800f827e016c007401596622e1c54f81b5161900464c489a5036a25f2007c00f001600fc00a883102f2013401788ab004e0d1c14e82971b7e0abc6fe82272046082c07a8d4f1c42054c00f83430062262447e89a5061e00b405480812231003e005803f002a20c40bc804d04ea0a8c028800f0022087400d822f26960082028c00b007e00544188179009a09d402e80511b7e389c6a783ed1c55014600a821900150136173804b050218e4150814711060d6a00ac03f00160054028804d0096194414081270d02089c7c982e080a3002c013803f051e060c78382af0d0e408c1138873103602d2026c00b004e01440a7803f1b7e389c02682271f0e04043028e2b068e0a5c1ae84711bfa387c2168b38809b0a8c7d08dd5052e38ac02684dd0c0a027c6a7405184ea08a4521404d854608b411381590041012e5888049029100861ae8e271c42375470f8dbf11ea1b0a00ac02f004e00fc0058a1d14b624145208021015207cc016805505020a0c147805f00960a4c02c805101a20054026902480bf29047c389e70f35015615782271f263e1c0c8879a807f002c14a8f0710ad006e00d828f028d00be417800a804f002c00e803f00aa017c013802f00c62a24016801d00c62a240fa813f006a414c84587a300ca1b6402580d1019a028c086831f1439018e0b190a51fa500be013800b0b822a6a013c05f0d4e002c02a813f006a02a4031802f00d207cc36d806d00961b1c36c87a30e9a0cc4173807303f209040134073a0a6281a036c05f0d4e018c01780a9006a00fc02a800b027e01a436d8f87140e019484540698d4e2cb40fa84bf0f461b6406880cf00963e1c47b4063803a018c1e981c480c7017c05486a70016015409f8069165a07d425f87a30db20344067804b1f0e018a034c05f0016015401f879b00ca012c3cc86d90f46414c52c4065827e3e1c1fb87cb24a22c4202fc0350016244c48e802d120a422c15482f705ea2444491841d1205015602a8b31006a244c91b800b105e22ac02f8b5680ab48dc005882f115600d401689ff0d4e2d5c0348054807f00fc91b803f16ae1a9c0058833115600d403289ff005a015401f803500ca27fc034c0871061019601a89131662002c419803f11562d5c91b805f82b6290201fc00b02c60074353805f263a00d44898833151202a4596803f096e018e4fa803512260214591405f82c600742cc802d001600fc0b1801d07e200b401a87cb211601b201fcfcd043e052c2fe8f071f0e0244014819b0216085a01dc01d0b3100b6016805b005e174a016cb5707a600ec15f803f005a249a01fc03521a100ee15a83d3005a2bca017c3d3005b00740e2400b8c6e016c447800b005a00bc20b83d307ce0f7451a8373003a058c3558594805f00b4005802f009207f2017c63700b6223c00586a7005d00b60168a14805f013c1c0402d8c6e002c02d888f082e29941c082f71041002e31b805b111e00b4544802f142a00fc597856d082e017c4fa812903f200ec09e80a3015604344368ff1164a04ec060800b0035017e597801d02c616641e9811b148100fe31b805b111e00bc50a803f13ea2cb41f38109148100fe2bd802f005a2a245988ac10bd218dc02d888f165a04a40fc803b03ea0f9c09e80a3038202ac4368b2504fe2ca2017c02d151218dc02d888f007a2cbc0178b2d025207e41888027093201fc04a804b12ed00be0168a890c6e016c4478a65005e0f4c1f2812f165d00be31b805b14ca05544fa8b2d15822cc445188a50c6e016c44787950d3e10840dd84b70f4206fc05280a706be1e443fc830f022603dc50b83d5005d00f600e8163235100ee31b805b0076223a016c63700b6223c054802d165a012401dc1f5142a29948638087148100b60168b2f02c618dc02d888f01522cc401e86ab070200ec3538417096e00741e98595110d00f659689f5142a18dc02d888f01524324532402d8aba00b4596803d00922cac31b805b111e07d45988ac10bd2299c2a48a14807b18dc02d888f03ea157424b8a1526a22992016c63700b6223c016855d16621a740548381080e299201dc8f701060aea016c1e703e627d200ec01d07a600f413580650aaa00741e9803d04d615ac01a80990b8a1aac01f816300e9007601e80630ad600a42c78591003a15343ba802d037a017c23881850a1e050427383b30a6218bc19d8f8f029a0a82016c029003a163c3ba81bd08f5007603180290b2215ac01e8bf71dde0f44061835d003a45d40168681007608943c28c3c807700d402e808a805b00f40318bf70ad60f440ed802922ea00742c7826724650076031856b007a2fdc1e880bf01861f0c439803b128e11bc00e829301de053c014835d0b22073419e81db1dde163c8ba807b023e089446b806905420b9c654818900e60784016806f0ea500b643590c11192465421a81171bfe375c01686de80e72d6c43590c11092465426e89f102d101a6014803d00c62fdc2c7856b07a202fc06187c310e600ec237811f11ae0a4c08590848077018c2b5803d17ee0f4405f80c30f8621cc149802918ca45d4113803b02be050c2ff846b139d00fe01e90db00ca15ac3178975007d018e1fa802880bf06ac484403d807a1dfc04d803d00be) (ReplayFast.packedGroup 6 0x5c01a8019263d002e005800d82c600ec1e9801100360c9c01387f1004201245c28029003600441938027062e296417b800d003a01bc70d8d7f1c1a08c4147829d0a820a6c6fd8e1d1b7a0d740308e0e8043281c00d8011064e1a9c01a891d009e296200dc021003629045998011004e007459185431c3500868268a41007a2a24008803512262cb4591815b1661002e019800b005a00e4012802117022694016803f14122dcc34c92991fc20bcc09a8804807f4a14005402d9d3a00965c08033004a28240168b2f1f6a296a016cb810066002c016803997120c3467e402d80161ac44d2802116e60094504811503e2245c3cf86ef04262c2c17f8f53123e296c17d815c804b002c94280491712002c59792311f2e0bb40358b0a801700e40128a09005a002c597402d805a00945048b8700422dcc5c0803f134a045415e8adb04f62c2c0b68fad05de296a01fc02116e62e1c0128a0917020ce45c485c310c6055c585402d804200b45c4833908f500b65c3802116e6170c0128a09170207ac8c98863243e179423d8b0b0ca22b6a012cb87007200b401291091d3900960108b731702016c48f82e70cda0092016c04117123d64597802d13ee0b9c01f404180422dcc5c380391702016c48f803f05ce202c7cb8621165e0c04585403f807244240014039804211ea019c05b006d00960248b88804300cc5c48021165e4b8417b8a5a804300dc00b8005004a2df4224802102d605bc0ba8a0916160c0443083b504d64ad433d840c804300dc0198021003e001407384a705ce06c401f4021804200de1ff8038806700cc00283fe80672d8424c8a091702111c01c801f00662cbc79a8a9d20fe296c1818145161500ce02d83271f2e3dac17382eb24622c2c05092ca804b00945c08f8d018e02ba012c91f00662cbc0128493171100ce8718203003e00140478a5a804b247c02d89a5092a07bc34d863d064e1de4198874f0f4a28243138b80802700144db40079c1e386470d8d4d112203e2000c001003e001407380490162400c20680328003007c00280e7006e004c025829d000e007c00292ad004a0b140d0829b051e424c0638001008205e487e8404800337346ab8e091cba0b4c07a927d25420002020c05b00821052026c017018e2202025c35d051e00dc14e82e7053636f470d88ed003e38746fd8d4d00ce383a009c037003e001410180eb002500fe5c08a090b922e2201bc0350272155a019c26b002d00c600b805b006a04ac7ab402f806a1c0c7bc82e280570bd4046901480471774050852e8043001400f8eae8027004c00fc0050052008400f822d125628040564021803e08b40028035267e2eb401180210056200400b892b1462103406580330a6500ae0108023006a08b400f933f175a0014014892b14621754065824315f10086011822d003e4cfc002802912560924500840d261e008406d4023806a08b400f933f175a00140118029125628049878f1480470b9c116801f06ba4cfc87480050046089c14e80292356426428a88d70a5e24ac3448d1280430c2c22387b6803f007c002802912560084024800520062032010c00500520084113822d1c320d747078dd309da007c6bf88b90afe04e470d4021803e438c001401f802e0084056867b000a24ac97c835d045a015c05d83b100b647ec0018e0f08f2384470c84df08aa13ac1b286b70eaa4bc400f8d7e8043015c00b892b0176001402d802b0ffa00bc1018021069a408c4f4817a805f000c3e584791c1a498c189402b802e00bc49580bb040608b40108057000a47ec33d840d0fba0414987882301aa129c1ae805b006a089c14e80530056291c018816915c63af42d280371cb2372c1d48844806f22fc30283e1170500c67078e191ba6386c448857f135100be1168057002e24ac05d835d000a016c0018e0f08f238643a28bbf044e374c84d84ed005e46ac84c8d7f0d1213bc45c8e0d0afe0a3c1898e1b0e0630b2017c0bb000a2efc534851b0f96383414783f3040d008610180f2803f146c801401b806a058c00e8a60802b0b9c2d6852b2592237c517401182c60074111400f803a155a005c05b1702174c84582f514b5000e005800f005e002c4558831003e157400a800311620124008804b003600b48458b5680370a8c4c489f503ca2bdc119816d003609dc165873b0e7a1e4438c826120d208341b48fcd22162ca200dc2331e0e051c594813700362c9401080a9122600140588b8d20460de427e82b080430c7401b401b863a02cc906871901f9004600188b100160a0487d81471105000e00f802f1062005434e88ab0aba0c74008800b0c7a000c29e801b13122bdc9318281253a2ca44fa87cb0bce04dc0108b2b0c3e3dc405b4021906200542f38a2d1922100411884570f1e1c4412a92368037007c29e802f002a22ac001800b005a0afc17b903512fa4a7449b40159156007c2ae8b31134e00b40f780150d1e22c200acb31005a007c455804914160bd481a853f246d0046017800b0d021874341801b115620c40089263050218c40c582b3056222c40ed820d003e14f400a8b31134e00b40f782f70241007e01392f6802b1a5429e8015005a0bdc13281b9024100562ae831d1652179c33a8123164a0f4c1e7401191560c74418861d004e002c008804b002a059415f855d0d3a))) (q (q (ReplayFast.packedGroup 3 0x42003c4a7002e00d40ca84a70b5a0004002805b000e004c00a8687081a239400482810a660b7a009c4a70b5a007c00286830c7218ec04e4007800e129c2d6805b00261a0433b863917a2186c41685df12a5004e25385ad003200140038013081a007c41280050485006600f800509a63a4414481c91d5246f2009c0050d060f0c2b78577237a0a2457c4007894e16b4002800703ba18d40094007894e005c01a807080030d740038001094e007c002909301be38340178b10800f001c1148e0f003e374c70d804d1a99001e0008019006a296c2538017003e001400380431c1a0bec17b81fb13f900664dc80168023) (ReplayFast.packedGroup 2 0x424c021835314a50006000801f000a016c253800303f601240038999001e010c3a340078002016c00184a7003e001400389c1012e2bac396862900621a1c3448b8d0f9e011c56f400783f6007c00281250a9d000e00384a70002002401180028013000425380030bba0114354851301420eaa003c007094e)) (q (ReplayFast.packedGroup 1 0x1400f826b01764794005805b0002000c3248035002e4c7c51883e10a7e1a940158a068003000400182e70021000e00b801f000a080c871800f255a) (ReplayFast.packedGroup 0 0x68037002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26615 : (runProg 6 (evenMask 217) (s26615,get4 s26615 0) p26615).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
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
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h82 h84 h86 h88 h90 h92 h100 h102 h108 h110 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s26615 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3902,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z790 79),Z5147,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2083,Z6075,Z2083,Z2083⟩,⟨Z3071,(R (R Z7492 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨Z250,Z4428,Z250,Z250⟩,⟨(R u90 Z1262 90),Z5443,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2318 u46 46),(R (R (R Z6354 u24 24) u88 88) u92 92),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3253 127),(R Z7671 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4749,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1529,Z5661,Z1529,Z1529⟩,⟨(R u113 Z2636 113),Z6559,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3467⟩,⟨⟨(R u79 Z657 79),(R Z4998 u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1879,(R (R (R Z5783 u36 36) u100 100) u112 112),Z1879,Z1879⟩,⟨(R Z2881 u24 24),(R (R Z6948 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3697⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4044,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z953 84),(R Z5325 u86 86),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2125,(R Z6124 u92 92),Z2125,Z2125⟩,⟨(R u63 Z3128 63),(R (R Z7513 u24 24) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R (R Z299 u66 66) u86 86) u102 102),Z4508,(R (R (R Z299 u66 66) u86 86) u102 102),(R (R (R Z299 u66 66) u86 86) u102 102)⟩,⟨(R (R u90 Z1337 90) u92 92),(R (R Z5472 u36 36) u100 100),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R (R u110 (R Z2398 u102 102) 110) u112 112),(R (R Z6374 u24 24) u88 88),(R (R u110 (R Z2398 u102 102) 110) u112 112),(R (R u110 (R Z2398 u102 102) 110) u112 112)⟩,⟨(R u63 Z3271 63),Z7752,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z486,(R (R Z4866 u36 36) u100 100),Z486,Z486⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5707,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2719 49),Z6623,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3555⟩,⟨⟨Z705,(R (R Z5016 u36 36) u100 100),Z705,Z705⟩,⟨Z1928,(R Z5815 u102 102),Z1928,Z1928⟩,⟨Z2912,Z6990,Z2912,Z2912⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4160,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R (R Z5363 u36 36) u86 86) u100 100),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u110 Z2168 110),(R (R Z6240 u24 24) u88 88),(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨Z3188,(R (R Z7538 u24 24) u88 88),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z343 79),(R Z4600 u102 102),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R Z5598 u36 36) u100 100),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u49 Z2510 49),Z6424,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3325⟩,⟨⟨(R u79 Z545 79),Z4920,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5724 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2771,Z6710,Z2771,Z2771⟩,Z3596⟩,⟨⟨(R u15 Z735 15),Z5055,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2010,Z5883,Z2010,Z2010⟩,⟨Z2976,(R (R Z7085 u24 24) u88 88),Z2976,Z2976⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4296 u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1151 u24 24),(R (R (R Z5386 u86 86) u102 102) u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u108 Z2223 108),(R Z6304 u92 92),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u110 Z3222 110),(R Z7636 u92 92),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨Z397,(R Z4680 u112 112),Z397,Z397⟩,⟨Z1496,(R Z5618 u102 102),Z1496,Z1496⟩,⟨(R u49 Z2546 49),(R Z6483 u92 92),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3413⟩,⟨⟨(R u108 Z600 108),(R (R Z4956 u36 36) u100 100),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R (R Z1763 u66 66) u102 102) u114 114),(R (R (R Z5758 u36 36) u100 100) u102 102),(R (R (R Z1763 u66 66) u102 102) u114 114),(R (R (R Z1763 u66 66) u102 102) u114 114)⟩,⟨(R u63 Z2821 63),Z6812,(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3642⟩,⟨⟨(R u79 Z754 79),Z5120,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2044,Z6018,Z2044,Z2044⟩,⟨(R u90 Z3010 90),(R Z7334 u92 92),(R u90 Z3010 90),(R u90 Z3010 90)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3980,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5154 u36 36) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2104,Z6095,Z2104,Z2104⟩,⟨(R Z3092 u44 44),(R (R Z7499 u24 24) u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z265,Z4448,Z265,Z265⟩,⟨(R u90 Z1268 90),(R (R Z5454 u36 36) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u110 Z2328 110),(R (R Z6359 u24 24) u88 88),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u127 Z3258 127),Z7689,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4795 u86 86) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1536,(R (R (R Z5668 u36 36) u100 100) u112 112),Z1536,Z1536⟩,⟨(R Z2669 u20 20),Z6571,(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3505⟩,⟨⟨Z671,(R (R Z5002 u36 36) u100 100),Z671,Z671⟩,⟨Z1896,(R (R Z5787 u36 36) u100 100),Z1896,Z1896⟩,⟨Z2888,(R (R Z6952 u24 24) u88 88),Z2888,Z2888⟩,Z3704⟩⟩,⟨⟨⟨Z88,Z4080,Z88,Z88⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R Z5343 u86 86) u102 102),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z2134,Z6135,Z2134,Z2134⟩,⟨(R u63 Z3140 63),(R (R Z7520 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4548,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1364,(R Z5490 u112 112),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6380 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3291 127),Z7801,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4899 u112 112),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1618,(R (R Z5711 u36 36) u100 100),Z1618,Z1618⟩,⟨(R u113 Z2733 113),Z6631,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3572⟩,⟨⟨(R u110 Z712 110),(R (R Z5020 u36 36) u100 100),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1936,(R Z5833 u112 112),Z1936,Z1936⟩,⟨(R u49 Z2932 49),Z6999,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3764⟩⟩,⟨⟨⟨Z139,(R Z4176 u112 112),Z139,Z139⟩,⟨(R Z1075 u81 81),(R (R Z5369 u86 86) u112 112),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u110 (R u108 Z2175 108) 110),Z6260,(R u110 (R u108 Z2175 108) 110),(R u110 (R u108 Z2175 108) 110)⟩,⟨(R Z3201 u46 46),(R (R Z7544 u24 24) u88 88),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z366,(R Z4616 u102 102),Z366,Z366⟩,⟨Z1456,(R Z5604 u112 112),Z1456,Z1456⟩,⟨(R u49 Z2515 49),(R Z6450 u92 92),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3351⟩,⟨⟨(R u79 Z556 79),(R Z4941 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5737,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2776,(R (R Z6779 u24 24) u88 88),Z2776,Z2776⟩,Z3615⟩,⟨⟨(R u79 Z742 79),(R Z5081 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2024,Z5955,Z2024,Z2024⟩,⟨(R Z2987 u26 26),(R (R Z7089 u24 24) u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3826⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4320,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1168,(R (R Z5399 u86 86) u112 112),Z1168,Z1168⟩,⟨(R u108 Z2271 108),Z6312,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u63 Z3234 63),(R Z7650 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z403 u88 88),Z4700,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1502,(R Z5634 u112 112),Z1502,Z1502⟩,⟨(R u49 Z2595 49),Z6495,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3434⟩,⟨⟨(R Z612 u92 92),Z4963,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1788 u36 36),(R (R (R Z5764 u36 36) u100 100) u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2837 127),Z6855,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3651⟩,⟨⟨(R u15 Z761 15),(R Z5129 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2051 u36 36),Z6031,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u63 Z3025 63),(R (R Z7400 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4004,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z939 u20 20),Z5176,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2109,Z6110,Z2109,Z2109⟩,⟨(R u108 Z3100 108),(R (R (R Z7503 u24 24) u88 88) u92 92),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z269,Z4464,Z269,Z269⟩,⟨(R u90 Z1320 90),Z5462,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2347,(R (R Z6364 u24 24) u88 88),Z2347,Z2347⟩,⟨(R u127 Z3263 127),Z7710,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z460,(R (R Z4839 u36 36) u100 100),Z460,Z460⟩,⟨(R u90 Z1545 90),(R (R Z5676 u102 102) u112 112),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u84 Z2680 84),Z6595,(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3528⟩,⟨⟨Z688,(R Z5008 u112 112),Z688,Z688⟩,⟨Z1913,(R (R Z5798 u102 102) u112 112),Z1913,Z1913⟩,⟨Z2899,(R Z6972 u92 92),Z2899,Z2899⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4116,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1023,(R Z5351 u86 86),Z1023,Z1023⟩,⟨Z2145,Z6147,Z2145,Z2145⟩,⟨(R u127 Z3154 127),(R (R Z7524 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4568 u36 36) u100 100),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1389 u92 92),(R Z5504 u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6394 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3297 127)⟩,⟨⟨Z512,Z4908,Z512,Z512⟩,⟨(R Z1630 u24 24),(R (R Z5715 u36 36) u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2744 113),Z6652,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3582⟩,⟨⟨(R u110 Z717 110),(R Z5028 u102 102),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1977,(R Z5857 u112 112),Z1977,Z1977⟩,⟨(R u113 Z2952 113),Z7014,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3773⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4256 u86 86),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1096,(R (R (R (R Z5373 u36 36) u86 86) u100 100) u102 102),Z1096,Z1096⟩,⟨(R u110 Z2181 110),Z6283,(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨Z3212,(R (R Z7550 u24 24) u88 88),Z3212,Z3212⟩⟩,⟨⟨(R Z378 u24 24),Z4632,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1478,(R (R (R Z5608 u36 36) u100 100) u102 102),Z1478,Z1478⟩,⟨(R u113 Z2532 113),(R Z6458 u92 92),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3359⟩,⟨⟨Z573,(R Z4946 u86 86),Z573,Z573⟩,⟨Z1712,(R Z5748 u112 112),Z1712,Z1712⟩,⟨(R (R Z2801 u86 86) u114 114),(R (R Z6797 u24 24) u88 88),(R (R Z2801 u86 86) u114 114),(R (R Z2801 u86 86) u114 114)⟩,Z3619⟩,⟨⟨(R u79 Z746 79),Z5091,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2029,Z5970,Z2029,Z2029⟩,⟨(R Z2991 u26 26),(R Z7116 u92 92),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4340,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1179 u88 88),(R (R Z5408 u86 86) u112 112),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R u108 (R Z2289 u100 100) 108) u112 112),Z6323,(R (R u108 (R Z2289 u100 100) 108) u112 112),(R (R u108 (R Z2289 u100 100) 108) u112 112)⟩,⟨(R u63 Z3242 63),(R Z7657 u92 92),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4720 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1509,(R Z5648 u112 112),Z1509,Z1509⟩,⟨(R u113 Z2621 113),Z6522,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3455⟩,⟨⟨(R u15 Z630 15),(R (R Z4981 u36 36) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1809,(R (R (R Z5770 u36 36) u100 100) u112 112),Z1809,Z1809⟩,⟨(R u127 Z2847 127),Z6882,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3666⟩,⟨⟨(R u15 Z765 15),Z5136,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2056 u36 36),(R (R Z6047 u24 24) u88 88),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u127 Z3050 127),(R (R Z7408 u24 24) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4028,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z949 84),Z5190,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2116,(R (R Z6116 u24 24) u88 88),Z2116,Z2116⟩,⟨(R u108 Z3114 108),(R (R (R Z7509 u24 24) u88 88) u92 92),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R (R Z294 u66 66) u86 86),Z4484,(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,⟨(R u90 Z1324 90),(R (R Z5467 u36 36) u100 100),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u110 Z2393 110),(R (R Z6370 u24 24) u88 88),(R u110 Z2393 110),(R u110 Z2393 110)⟩,⟨(R u63 Z3267 63),Z7741,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4860 u36 36) u100 100),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5698 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2700,Z6603,Z2700,Z2700⟩,Z3540⟩,⟨⟨(R Z696 u46 46),(R (R (R Z5012 u36 36) u100 100) u102 102),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R Z1922 u102 102),(R (R Z5811 u102 102) u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2908 u88 88),(R Z6980 u92 92),(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4140,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1046,(R Z5356 u86 86),Z1046,Z1046⟩,⟨(R u110 (R u108 Z2163 108) 110),Z6163,(R u110 (R u108 Z2163 108) 110),(R u110 (R u108 Z2163 108) 110)⟩,⟨(R u127 Z3165 127),(R (R Z7530 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4584 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1400,(R Z5589 u102 102),Z1400,Z1400⟩,⟨(R (R Z2476 u44 44) u46 46),(R (R Z6400 u24 24) u88 88),(R (R Z2476 u44 44) u46 46),(R (R Z2476 u44 44) u46 46)⟩,Z3319⟩,⟨⟨(R u15 Z531 15),Z4914,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1655 u92 92),(R Z5720 u102 102),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2763,Z6672,Z2763,Z2763⟩,Z3591⟩,⟨⟨(R u15 Z728 15),(R Z5047 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2004,(R Z5869 u112 112),Z2004,Z2004⟩,⟨(R u113 Z2958 113),(R (R Z7068 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3797⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z4280 u86 86) u102 102),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1129,(R (R (R (R Z5378 u36 36) u86 86) u100 100) u112 112),Z1129,Z1129⟩,⟨(R Z2214 u44 44),Z6292,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u110 Z3217 110),(R (R Z7564 u24 24) u88 88),(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨Z386,Z4656,Z386,Z386⟩,⟨Z1492,(R (R (R Z5613 u36 36) u100 100) u112 112),Z1492,Z1492⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R Z6467 u92 92),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,Z3395⟩,⟨⟨(R Z589 u44 44),(R Z4951 u86 86),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1736 u36 36),(R (R (R Z5753 u36 36) u100 100) u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2806,(R (R Z6805 u24 24) u88 88),Z2806,Z2806⟩,Z3635⟩,⟨⟨(R u79 Z750 79),Z5101,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2034,Z5992,Z2034,Z2034⟩,⟨(R u90 Z3001 90),(R (R Z7311 u24 24) u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩,Z3845⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4356 u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1256 u26 26),(R Z5415 u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R (R u108 (R Z2293 u100 100) 108) u112 112),Z6344,(R (R u108 (R Z2293 u100 100) 108) u112 112),(R (R u108 (R Z2293 u100 100) 108) u112 112)⟩,⟨(R u127 Z3249 127),(R Z7665 u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4736,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1516,(R Z5654 u102 102),Z1516,Z1516⟩,⟨(R u113 Z2632 113),Z6544,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3462⟩,⟨⟨(R u79 Z646 79),Z4988,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1815 u100 100),(R (R (R Z5775 u36 36) u100 100) u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2855,(R (R Z6932 u24 24) u88 88),Z2855,Z2855⟩,Z3688⟩,⟨⟨(R u79 Z785 79),Z5141,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R Z2079 u100 100) u102 102),Z6063,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u127 Z3061 127),(R Z7427 u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3922,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z792 79),(R (R (R Z5148 u36 36) u100 100) u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2084,Z6079,Z2084,Z2084⟩,⟨Z3080,(R (R Z7494 u24 24) u88 88),Z3080,Z3080⟩⟩,⟨⟨Z261,(R (R Z4432 u36 36) u100 100),Z261,Z261⟩,⟨(R u90 Z1264 90),Z5447,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2319 u46 46),(R (R (R Z6355 u24 24) u88 88) u92 92),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3254 127),(R Z7672 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4758 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1530,Z5662,Z1530,Z1530⟩,⟨Z2645,Z6563,Z2645,Z2645⟩,Z3498⟩,⟨⟨(R u79 Z658 79),Z4999,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1892,(R (R (R Z5784 u36 36) u100 100) u112 112),Z1892,Z1892⟩,⟨(R Z2883 u24 24),(R (R Z6949 u24 24) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3699⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4048,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z960,(R Z5340 u86 86),Z960,Z960⟩,⟨Z2130,Z6131,Z2130,Z2130⟩,⟨(R u63 Z3136 63),(R (R Z7514 u24 24) u88 88),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z300,(R (R Z4513 u36 36) u100 100),Z300,Z300⟩,⟨Z1341,(R Z5474 u102 102),Z1341,Z1341⟩,⟨(R u110 (R Z2399 u102 102) 110),(R (R Z6375 u24 24) u88 88),(R u110 (R Z2399 u102 102) 110),(R u110 (R Z2399 u102 102) 110)⟩,⟨(R u63 Z3272 63),Z7766,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4867 u36 36) u100 100),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5708 u36 36) u100 100) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2727 113),Z6624,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3559⟩,⟨⟨(R u110 Z706 110),(R (R (R Z5017 u36 36) u100 100) u112 112),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1930,(R Z5816 u102 102),Z1930,Z1930⟩,⟨(R u49 Z2920 49),Z6991,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4164,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z5364 u86 86) u102 102),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u110 Z2169 110),Z6244,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3195,(R (R Z7539 u24 24) u88 88),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z344 79),(R Z4604 u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5599 u102 102),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u49 Z2511 49),Z6438,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3328⟩,⟨⟨(R u79 Z550 79),(R Z4937 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5730,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2773,Z6712,Z2773,Z2773⟩,Z3604⟩,⟨⟨(R u15 Z736 15),(R Z5077 u86 86),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z2015,Z5915,Z2015,Z2015⟩,⟨Z2977,(R (R Z7086 u24 24) u88 88),Z2977,Z2977⟩,Z3817⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4300 u86 86) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1153 u24 24),(R (R Z5387 u86 86) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 Z2224 108),Z6306,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u110 Z3223 110),(R Z7642 u92 92),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R Z400 u88 88),Z4684,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1497,(R Z5623 u102 102),Z1497,Z1497⟩,⟨(R u49 Z2547 49),(R Z6486 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3417⟩,⟨⟨(R u108 Z604 108),(R Z4957 u102 102),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1765,(R (R (R Z5759 u36 36) u100 100) u102 102),Z1765,Z1765⟩,⟨(R u63 Z2826 63),Z6815,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3644⟩,⟨⟨(R u79 Z757 79),Z5125,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2045,Z6019,Z2045,Z2045⟩,⟨(R Z3012 u114 114),Z7363,(R Z3012 u114 114),(R Z3012 u114 114)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3988 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5155 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2105,Z6098,Z2105,Z2105⟩,⟨Z3093,(R (R Z7500 u24 24) u88 88),Z3093,Z3093⟩⟩,⟨⟨Z266,Z4452,Z266,Z266⟩,⟨Z1273,(R Z5455 u102 102),Z1273,Z1273⟩,⟨(R u110 Z2329 110),(R (R Z6360 u24 24) u88 88),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3259 127),Z7690,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4796 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1538 90),(R (R Z5669 u36 36) u100 100),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6579,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3506⟩,⟨⟨Z676,(R Z5003 u102 102),Z676,Z676⟩,⟨Z1897,(R (R Z5788 u36 36) u100 100),Z1897,Z1897⟩,⟨Z2891,(R (R Z6956 u24 24) u88 88),Z2891,Z2891⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4084 u36 36) u100 100),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1006 84),(R Z5345 u86 86),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2135,Z6139,Z2135,Z2135⟩,⟨(R u127 Z3151 127),(R (R Z7521 u24 24) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4556 u36 36) u100 100) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1366,Z5491,Z1366,Z1366⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6390 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3292 127),Z7817,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u90 Z501 90),Z4901,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1627 u24 24),(R (R Z5712 u36 36) u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2738 113),Z6632,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3575⟩,⟨⟨Z714,(R Z5022 u102 102),Z714,Z714⟩,⟨Z1937,(R Z5834 u112 112),Z1937,Z1937⟩,⟨(R u113 Z2940 113),Z7000,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3765⟩⟩,⟨⟨⟨Z141,Z4180,Z141,Z141⟩,⟨Z1084,(R Z5370 u86 86),Z1084,Z1084⟩,⟨(R u108 Z2176 108),Z6263,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3208,(R (R Z7545 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨Z375,(R Z4620 u102 102),Z375,Z375⟩,⟨Z1468,Z5605,Z1468,Z1468⟩,⟨(R u49 Z2524 49),(R Z6454 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3352⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4942 u36 36) u86 86) u100 100),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5743 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2778,(R (R Z6793 u24 24) u88 88),Z2778,Z2778⟩,Z3616⟩,⟨⟨(R u79 Z743 79),(R (R Z5084 u86 86) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2025,Z5959,Z2025,Z2025⟩,⟨(R Z2988 u26 26),(R (R Z7092 u24 24) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4324,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1171,(R Z5400 u86 86),Z1171,Z1171⟩,⟨(R u108 Z2272 108),Z6318,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u63 Z3235 63),(R Z7652 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z404 u88 88),Z4708,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1503,Z5636,Z1503,Z1503⟩,⟨(R u49 Z2597 49),Z6498,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3437⟩,⟨⟨Z618,Z4964,Z618,Z618⟩,⟨(R Z1789 u36 36),(R (R Z5765 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2840 127),Z6862,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3661⟩,⟨⟨(R u15 Z762 15),Z5131,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2052 u36 36),Z6032,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u63 Z3037 63),(R (R Z7401 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4012 u36 36) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z940 u20 20),Z5177,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2110,Z6111,Z2110,Z2110⟩,⟨(R u108 Z3105 108),(R (R (R Z7504 u24 24) u88 88) u92 92),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z270,Z4468,Z270,Z270⟩,⟨(R u90 Z1321 90),(R (R (R Z5464 u36 36) u100 100) u102 102),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u110 Z2380 110),(R (R Z6366 u24 24) u88 88),(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨Z3264,Z7711,Z3264,Z3264⟩⟩,⟨⟨Z466,(R (R Z4849 u36 36) u100 100),Z466,Z466⟩,⟨(R Z1550 u86 86),(R Z5677 u102 102),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u84 Z2682 84),Z6596,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3531⟩,⟨⟨(R Z693 u46 46),Z5009,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R Z1918 u102 102),(R Z5799 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2902,(R Z6974 u92 92),Z2902,Z2902⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4120,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1025,(R Z5352 u86 86),Z1025,Z1025⟩,⟨Z2146,Z6148,Z2146,Z2146⟩,⟨(R u127 Z3162 127),(R (R Z7525 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4572 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1390 u92 92),Z5506,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6395 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u15 Z513 15),Z4909,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1631 u24 24),(R (R Z5716 u36 36) u100 100),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2745 113),Z6663,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3585⟩,⟨⟨Z718,(R Z5038 u112 112),Z718,Z718⟩,⟨Z1978,(R Z5859 u112 112),Z1978,Z1978⟩,⟨(R u113 Z2953 113),Z7015,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3774⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4264 u86 86),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R (R Z1098 u18 18) u24 24),(R (R (R Z5374 u36 36) u86 86) u100 100),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z2182,Z6284,Z2182,Z2182⟩,⟨(R u110 Z3213 110),(R (R Z7551 u24 24) u88 88),(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4636 u112 112),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1481,(R (R Z5609 u36 36) u100 100),Z1481,Z1481⟩,⟨(R u113 Z2534 113),(R Z6462 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3372⟩,⟨⟨Z579,(R (R Z4948 u86 86) u112 112),Z579,Z579⟩,⟨(R Z1733 u36 36),Z5750,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u114 114),(R (R Z6799 u24 24) u88 88),(R (R (R Z2802 u86 86) u102 102) u114 114),(R (R (R Z2802 u86 86) u102 102) u114 114)⟩,Z3620⟩,⟨⟨(R u79 Z747 79),(R Z5093 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2030,(R (R Z5974 u24 24) u88 88),Z2030,Z2030⟩,⟨Z2992,(R (R (R Z7308 u24 24) u88 88) u92 92),Z2992,Z2992⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4344,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1180 u88 88),(R (R Z5412 u86 86) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R u108 (R Z2290 u100 100) 108) u112 112),Z6326,(R (R u108 (R Z2290 u100 100) 108) u112 112),(R (R u108 (R Z2290 u100 100) 108) u112 112)⟩,⟨(R u63 Z3244 63),(R Z7659 u92 92),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4724,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1510,Z5650,Z1510,Z1510⟩,⟨(R u113 Z2622 113),Z6536,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3456⟩,⟨⟨(R u15 Z632 15),(R Z4982 u102 102),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1812 u100 100),(R (R Z5771 u36 36) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u127 Z2849 127),(R (R Z6887 u24 24) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3680⟩,⟨⟨(R u15 Z766 15),Z5137,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2066,(R (R Z6048 u24 24) u88 88),Z2066,Z2066⟩,⟨(R u127 Z3051 127),(R (R Z7409 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z4032,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u84 Z950 84),Z5191,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2119,Z6119,Z2119,Z2119⟩,⟨(R Z3119 u92 92),(R (R (R Z7510 u24 24) u88 88) u92 92),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),Z4492,(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨(R u90 (R u82 Z1331 82) 90),(R (R (R Z5469 u36 36) u100 100) u112 112),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R (R u110 (R Z2395 u102 102) 110) u112 112),(R (R Z6371 u24 24) u88 88),(R (R u110 (R Z2395 u102 102) 110) u112 112),(R (R u110 (R Z2395 u102 102) 110) u112 112)⟩,⟨(R u63 Z3268 63),Z7742,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4861 u36 36) u100 100),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5702 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2701 49),Z6607,(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3542⟩,⟨⟨(R Z697 u46 46),(R (R Z5013 u36 36) u100 100),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨Z1923,(R (R Z5812 u102 102) u112 112),Z1923,Z1923⟩,⟨(R Z2909 u88 88),(R Z6981 u92 92),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4144,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1048,(R (R Z5359 u86 86) u112 112),Z1048,Z1048⟩,⟨(R u108 Z2164 108),Z6164,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u127 Z3166 127),(R (R Z7532 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4588 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1401,Z5591,Z1401,Z1401⟩,⟨(R (R Z2477 u44 44) u46 46),Z6411,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,Z3320⟩,⟨⟨(R u79 Z539 79),(R Z4917 u112 112),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1656 u88 88),(R (R Z5721 u102 102) u112 112),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2767,Z6702,Z2767,Z2767⟩,Z3593⟩,⟨⟨(R u15 Z730 15),(R Z5051 u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2006,(R Z5870 u112 112),Z2006,Z2006⟩,⟨Z2961,(R (R Z7082 u24 24) u88 88),Z2961,Z2961⟩,Z3799⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4284 u86 86),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1141,(R (R (R Z5379 u36 36) u86 86) u100 100),Z1141,Z1141⟩,⟨(R u108 Z2217 108),(R (R Z6294 u24 24) u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3218,(R (R Z7565 u24 24) u88 88),Z3218,Z3218⟩⟩,⟨⟨Z390,(R Z4660 u112 112),Z390,Z390⟩,⟨Z1493,(R (R Z5614 u36 36) u100 100),Z1493,Z1493⟩,⟨(R u49 Z2542 49),(R Z6470 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3397⟩,⟨⟨(R Z590 u44 44),Z4953,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1737,(R (R (R Z5754 u36 36) u100 100) u102 102),Z1737,Z1737⟩,⟨(R u63 Z2814 63),Z6809,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3637⟩,⟨⟨(R u79 Z751 79),Z5115,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2038,Z5999,Z2038,Z2038⟩,⟨Z3003,(R (R Z7313 u24 24) u88 88),Z3003,Z3003⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4360,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1257 u26 26),(R Z5417 u86 86),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R (R u108 (R Z2294 u100 100) 108) u112 112),Z6348,(R (R u108 (R Z2294 u100 100) 108) u112 112),(R (R u108 (R Z2294 u100 100) 108) u112 112)⟩,⟨(R u127 Z3250 127),(R Z7666 u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4740,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1520,Z5656,Z1520,Z1520⟩,⟨(R u113 Z2633 113),Z6547,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3463⟩,⟨⟨(R u79 Z647 79),Z4991,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1817,(R (R (R Z5779 u36 36) u100 100) u112 112),Z1817,Z1817⟩,⟨Z2859,Z6933,Z2859,Z2859⟩,Z3689⟩,⟨⟨(R u79 Z786 79),(R Z5144 u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R (R Z2080 u102 102) u112 112),Z6066,(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u127 Z3062 127),(R (R (R Z7489 u24 24) u88 88) u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3934 u36 36) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z810 u112 112),(R (R Z5149 u36 36) u100 100),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z2087,Z6080,Z2087,Z2087⟩,⟨Z3086,(R (R Z7495 u24 24) u88 88),Z3086,Z3086⟩⟩,⟨⟨Z262,(R Z4436 u102 102),Z262,Z262⟩,⟨(R u90 Z1265 90),Z5452,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u110 Z2326 110),(R (R (R Z6356 u24 24) u88 88) u92 92),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u127 Z3256 127),(R Z7685 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4789 u36 36) u86 86) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1532 90),(R (R (R Z5663 u36 36) u100 100) u102 102),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2647,Z6564,Z2647,Z2647⟩,Z3500⟩,⟨⟨(R u79 Z659 79),Z5000,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1893,(R (R (R Z5785 u36 36) u100 100) u112 112),Z1893,Z1893⟩,⟨(R Z2884 u24 24),(R (R Z6950 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3701⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4052,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z969 u81 81),(R Z5341 u86 86),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2131,Z6132,Z2131,Z2131⟩,⟨(R u63 Z3137 63),(R (R Z7515 u24 24) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4515 u36 36) u100 100),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1343,(R (R Z5477 u102 102) u112 112),Z1343,Z1343⟩,⟨(R (R u110 (R Z2400 u102 102) 110) u112 112),(R (R Z6378 u24 24) u88 88),(R (R u110 (R Z2400 u102 102) 110) u112 112),(R (R u110 (R Z2400 u102 102) 110) u112 112)⟩,⟨(R u63 Z3273 63),Z7767,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4869 u102 102),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5709 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2731 113),Z6626,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3560⟩,⟨⟨(R u110 Z710 110),(R (R Z5018 u36 36) u100 100),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1931,(R Z5819 u112 112),Z1931,Z1931⟩,⟨(R u49 Z2921 49),Z6993,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4168,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z5366 u86 86),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u110 (R u108 Z2173 108) 110),Z6255,(R u110 (R u108 Z2173 108) 110),(R u110 (R u108 Z2173 108) 110)⟩,⟨Z3199,(R (R Z7540 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4608 u102 102) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1447,Z5601,Z1447,Z1447⟩,⟨(R u49 Z2513 49),Z6444,(R u49 Z2513 49),(R u49 Z2513 49)⟩,Z3335⟩,⟨⟨(R u79 Z551 79),(R Z4939 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5734 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2774,(R (R Z6717 u24 24) u88 88),Z2774,Z2774⟩,Z3613⟩,⟨⟨(R u15 Z739 15),(R (R (R Z5078 u36 36) u86 86) u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2016,Z5931,Z2016,Z2016⟩,⟨Z2979,(R (R Z7087 u24 24) u88 88),Z2979,Z2979⟩,Z3820⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4304 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1154 u24 24),(R (R Z5388 u86 86) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2229,Z6308,Z2229,Z2229⟩,⟨Z3225,(R Z7644 u92 92),Z3225,Z3225⟩⟩,⟨⟨Z401,Z4692,Z401,Z401⟩,⟨Z1499,(R Z5624 u102 102),Z1499,Z1499⟩,⟨(R u49 Z2549 49),(R Z6487 u92 92),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3418⟩,⟨⟨(R u108 Z606 108),Z4961,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1786 u36 36),(R (R (R Z5760 u36 36) u100 100) u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2829,(R Z6820 u92 92),Z2829,Z2829⟩,Z3645⟩,⟨⟨(R u15 Z759 15),Z5127,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2046,Z6023,Z2046,Z2046⟩,⟨Z3018,(R (R Z7398 u24 24) u88 88),Z3018,Z3018⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3992,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,(R (R Z5156 u36 36) u100 100),Z917,Z917⟩,⟨Z2107,Z6100,Z2107,Z2107⟩,⟨(R Z3094 u44 44),(R (R (R Z7501 u24 24) u88 88) u92 92),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z267,(R Z4456 u112 112),Z267,Z267⟩,⟨(R Z1287 u81 81),(R Z5460 u112 112),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u110 Z2330 110),(R (R Z6362 u24 24) u88 88),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u127 Z3260 127),Z7695,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z455,(R (R Z4803 u36 36) u100 100),Z455,Z455⟩,⟨(R u90 Z1539 90),(R (R Z5670 u36 36) u100 100),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6590,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3517⟩,⟨⟨Z677,Z5004,Z677,Z677⟩,⟨Z1911,(R (R Z5792 u102 102) u112 112),Z1911,Z1911⟩,⟨Z2896,(R (R Z6957 u24 24) u88 88),Z2896,Z2896⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4088 u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 (R u82 Z1012 82) 84),(R (R Z5348 u86 86) u112 112),(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨Z2136,Z6143,Z2136,Z2136⟩,⟨(R u127 Z3152 127),(R (R Z7522 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4560 u36 36) u100 100),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1382,Z5493,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6391 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3294 127),Z7852,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4905 u86 86),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R Z1628 u24 24),(R (R (R Z5713 u36 36) u100 100) u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2739 113),Z6643,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3579⟩,⟨⟨(R u110 Z715 110),(R Z5026 u102 102),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1940,Z5835,Z1940,Z1940⟩,⟨(R u113 Z2943 113),Z7009,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3767⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4184,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1085,(R Z5371 u86 86),Z1085,Z1085⟩,⟨(R u108 Z2177 108),Z6267,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u110 Z3209 110),(R (R Z7546 u24 24) u88 88),(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R Z376 u24 24),Z4624,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1470,Z5606,Z1470,Z1470⟩,⟨(R u113 Z2530 113),(R Z6455 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3355⟩,⟨⟨Z562,(R (R Z4943 u86 86) u102 102),Z562,Z562⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5745,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2781,(R (R (R Z6794 u24 24) u88 88) u92 92),Z2781,Z2781⟩,Z3617⟩,⟨⟨(R u79 Z744 79),(R Z5085 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2027,Z5960,Z2027,Z2027⟩,⟨(R Z2989 u26 26),(R (R Z7093 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z4332 u36 36) u100 100),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1176 u88 88),(R Z5402 u86 86),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2278 108),Z6319,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3237 63),(R Z7653 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4712 u112 112),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1504,Z5637,Z1504,Z1504⟩,⟨(R u49 Z2598 49),Z6503,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3451⟩,⟨⟨(R u15 Z621 15),Z4965,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1791,(R (R Z5766 u36 36) u100 100),Z1791,Z1791⟩,⟨(R u127 Z2841 127),Z6868,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3663⟩,⟨⟨(R u15 Z763 15),(R Z5134 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2053 u36 36),(R (R Z6045 u24 24) u88 88),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u127 Z3045 127),(R (R Z7404 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4016 u102 102),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z941 u20 20),(R Z5183 u112 112),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2112,(R (R Z6114 u24 24) u88 88),Z2112,Z2112⟩,⟨(R u108 Z3109 108),(R (R (R Z7505 u24 24) u88 88) u92 92),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z272,(R (R Z4476 u36 36) u100 100),Z272,Z272⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R Z5465 u36 36) u100 100),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u110 Z2381 110),(R (R Z6367 u24 24) u88 88),(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨(R u63 Z3265 63),Z7712,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z472,(R Z4855 u112 112),Z472,Z472⟩,⟨Z1553,(R Z5679 u102 102),Z1553,Z1553⟩,⟨(R u84 Z2691 84),Z6598,(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3536⟩,⟨⟨(R Z694 u46 46),Z5010,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R Z1919 u102 102),(R Z5800 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2906,(R Z6975 u92 92),Z2906,Z2906⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4128 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1026,(R (R (R Z5353 u36 36) u86 86) u100 100),Z1026,Z1026⟩,⟨Z2156,Z6158,Z2156,Z2156⟩,⟨(R u127 Z3163 127),(R (R Z7528 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4576 u36 36) u100 100) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1392 u92 92),Z5507,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6398 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3317⟩,⟨⟨(R u15 Z518 15),Z4910,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5717 u102 102),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨Z2750,Z6667,Z2750,Z2750⟩,Z3586⟩,⟨⟨(R u15 Z726 15),Z5040,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z2001,(R Z5863 u112 112),Z2001,Z2001⟩,⟨(R u113 Z2955 113),Z7020,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3793⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z4268 u86 86),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1100 u24 24),(R (R (R Z5375 u36 36) u86 86) u100 100),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2189,Z6287,Z2189,Z2189⟩,⟨Z3214,(R (R Z7555 u24 24) u88 88),Z3214,Z3214⟩⟩,⟨⟨Z380,Z4640,Z380,Z380⟩,⟨Z1482,(R (R Z5610 u36 36) u100 100),Z1482,Z1482⟩,⟨(R u113 Z2535 113),(R Z6463 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3380⟩,⟨⟨Z582,(R Z4949 u86 86),Z582,Z582⟩,⟨(R Z1734 u36 36),Z5751,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R (R Z2804 u86 86) u102 102) u114 114),(R (R Z6803 u24 24) u88 88),(R (R (R Z2804 u86 86) u102 102) u114 114),(R (R (R Z2804 u86 86) u102 102) u114 114)⟩,Z3632⟩,⟨⟨(R u79 Z748 79),Z5095,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2032,(R (R Z5975 u24 24) u88 88),Z2032,Z2032⟩,⟨(R u90 Z2995 90),(R (R Z7309 u24 24) u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4348,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1181,(R (R Z5413 u86 86) u112 112),Z1181,Z1181⟩,⟨(R (R u108 Z2291 108) u112 112),Z6328,(R (R u108 Z2291 108) u112 112),(R (R u108 Z2291 108) u112 112)⟩,⟨(R u63 Z3247 63),(R Z7660 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4728,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1514,Z5651,Z1514,Z1514⟩,⟨(R u113 Z2623 113),Z6539,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3458⟩,⟨⟨(R u15 Z634 15),Z4986,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1813 u100 100),(R (R Z5772 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u127 Z2850 127),Z6917,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3682⟩,⟨⟨(R u15 Z767 15),(R (R Z5138 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R Z6054 u92 92),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u127 Z3056 127),(R (R Z7410 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4036 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z951 84),(R (R (R Z5317 u36 36) u86 86) u100 100),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2121,(R Z6122 u92 92),Z2121,Z2121⟩,⟨Z3124,(R (R (R Z7511 u24 24) u88 88) u92 92),Z3124,Z3124⟩⟩,⟨⟨(R (R (R Z296 u66 66) u86 86) u102 102),(R Z4500 u112 112),(R (R (R Z296 u66 66) u86 86) u102 102),(R (R (R Z296 u66 66) u86 86) u102 102)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R (R Z5470 u36 36) u100 100),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R (R u110 (R Z2396 u102 102) 110) u112 112),(R (R Z6372 u24 24) u88 88),(R (R u110 (R Z2396 u102 102) 110) u112 112),(R (R u110 (R Z2396 u102 102) 110) u112 112)⟩,⟨(R u63 Z3269 63),Z7746,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z484 u26 26),(R (R (R Z4864 u36 36) u100 100) u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5703 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2706 49),Z6608,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3543⟩,⟨⟨Z702,(R (R Z5014 u36 36) u100 100),Z702,Z702⟩,⟨Z1925,(R (R Z5813 u102 102) u112 112),Z1925,Z1925⟩,⟨(R Z2910 u88 88),Z6982,(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4152 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1063,(R Z5360 u86 86),Z1063,Z1063⟩,⟨(R u108 Z2165 108),Z6168,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z3177,(R (R Z7536 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z340 79),(R Z4592 u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1404,Z5596,Z1404,Z1404⟩,⟨(R Z2478 u46 46),Z6412,(R Z2478 u46 46),(R Z2478 u46 46)⟩,Z3323⟩,⟨⟨(R u79 Z543 79),Z4918,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z5722 u102 102),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2768,Z6703,Z2768,Z2768⟩,Z3594⟩,⟨⟨(R u15 Z731 15),(R Z5052 u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2007,Z5872,Z2007,Z2007⟩,⟨Z2965,(R (R (R Z7083 u24 24) u88 88) u92 92),Z2965,Z2965⟩,Z3800⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R Z4288 u86 86),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z1148,(R (R (R Z5380 u36 36) u86 86) u100 100),Z1148,Z1148⟩,⟨(R u108 Z2218 108),(R (R Z6295 u24 24) u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u110 Z3219 110),(R (R Z7566 u24 24) u88 88),(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨Z392,Z4664,Z392,Z392⟩,⟨Z1494,(R (R Z5615 u36 36) u100 100),Z1494,Z1494⟩,⟨(R u49 Z2543 49),(R Z6472 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3399⟩,⟨⟨(R Z591 u44 44),Z4954,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114),(R (R (R Z5756 u36 36) u100 100) u102 102),(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114),(R (R (R (R Z1761 u66 66) u100 100) u102 102) u114 114)⟩,⟨(R u63 Z2815 63),Z6810,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3639⟩,⟨⟨(R u79 Z752 79),Z5116,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2039,Z6007,Z2039,Z2039⟩,⟨(R u90 Z3004 90),(R (R Z7318 u24 24) u88 88),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3848⟩⟩,⟨⟨⟨Z244,Z4368,Z244,Z244⟩,⟨(R Z1259 u26 26),Z5432,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2295,(R (R Z6350 u24 24) u88 88),Z2295,Z2295⟩,⟨(R u127 Z3251 127),(R Z7667 u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4741 u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1522 u26 26),(R Z5659 u112 112),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u113 Z2634 113),Z6548,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3464⟩,⟨⟨(R u79 Z648 79),(R (R Z4992 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1873,(R (R Z5780 u36 36) u100 100),Z1873,Z1873⟩,⟨Z2860,(R (R Z6946 u24 24) u88 88),Z2860,Z2860⟩,Z3690⟩,⟨⟨(R u79 Z787 79),Z5145,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6067,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u127 Z3063 127),(R (R Z7490 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3976,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5153 u36 36) u100 100) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2095,Z6091,Z2095,Z2095⟩,⟨Z3089,(R (R Z7498 u24 24) u88 88),Z3089,Z3089⟩⟩,⟨⟨Z263,Z4440,Z263,Z263⟩,⟨(R u90 Z1267 90),Z5453,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u110 Z2327 110),(R (R Z6358 u24 24) u88 88),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u127 Z3257 127),(R Z7686 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4790 u86 86) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1533 90),(R (R Z5665 u36 36) u100 100),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2658,Z6568,Z2658,Z2658⟩,Z3503⟩,⟨⟨(R u79 Z660 79),Z5001,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1894,(R (R Z5786 u36 36) u100 100),Z1894,Z1894⟩,⟨Z2886,(R (R Z6951 u24 24) u88 88),Z2886,Z2886⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4072,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 (R u82 Z999 82) 84),(R (R (R Z5342 u36 36) u86 86) u100 100),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z2133,Z6134,Z2133,Z2133⟩,⟨(R u63 Z3138 63),(R (R Z7519 u24 24) u88 88),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4516 u36 36) u100 100),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1357,(R Z5480 u102 102),Z1357,Z1357⟩,⟨Z2401,(R (R Z6379 u24 24) u88 88),Z2401,Z2401⟩,⟨(R u63 Z3274 63),Z7768,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4874 u102 102),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1606,(R (R Z5710 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u113 Z2732 113),Z6628,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3561⟩,⟨⟨Z711,(R (R Z5019 u36 36) u100 100),Z711,Z711⟩,⟨Z1934,(R Z5832 u112 112),Z1934,Z1934⟩,⟨(R u49 Z2926 49),Z6994,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4172,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5368 u86 86),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u110 (R u108 Z2174 108) 110),Z6256,(R u110 (R u108 Z2174 108) 110),(R u110 (R u108 Z2174 108) 110)⟩,⟨(R Z3200 u46 46),(R (R Z7543 u24 24) u88 88),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z353,(R Z4612 u102 102),Z353,Z353⟩,⟨Z1452,Z5603,Z1452,Z1452⟩,⟨(R u49 Z2514 49),Z6448,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3341⟩,⟨⟨(R u79 Z555 79),(R Z4940 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5736,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2775,Z6730,Z2775,Z2775⟩,Z3614⟩,⟨⟨(R u15 Z741 15),(R (R Z5079 u86 86) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2022,Z5947,Z2022,Z2022⟩,⟨Z2986,(R (R Z7088 u24 24) u88 88),Z2986,Z2986⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4312 u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1167,(R (R Z5389 u86 86) u102 102),Z1167,Z1167⟩,⟨Z2241,Z6311,Z2241,Z2241⟩,⟨(R u63 Z3232 63),(R Z7645 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4696 u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1500,Z5630,Z1500,Z1500⟩,⟨Z2594,(R Z6492 u92 92),Z2594,Z2594⟩,Z3420⟩,⟨⟨(R u108 Z609 108),(R Z4962 u112 112),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1787 u36 36),(R (R Z5761 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2834 127),Z6847,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3649⟩,⟨⟨(R u15 Z760 15),(R (R Z5128 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2050,Z6028,Z2050,Z2050⟩,⟨(R u63 Z3024 63),(R (R (R Z7399 u24 24) u88 88) u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4000,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z937,Z5175,Z937,Z937⟩,⟨Z2108,Z6107,Z2108,Z2108⟩,⟨(R Z3096 u44 44),(R (R (R Z7502 u24 24) u88 88) u92 92),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z268,Z4460,Z268,Z268⟩,⟨(R u90 (R u82 Z1319 82) 90),Z5461,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2338,(R (R Z6363 u24 24) u88 88),Z2338,Z2338⟩,⟨(R u127 Z3261 127),Z7696,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z459,(R (R Z4828 u36 36) u100 100),Z459,Z459⟩,⟨Z1542,(R (R Z5671 u36 36) u100 100),Z1542,Z1542⟩,⟨Z2678,Z6594,Z2678,Z2678⟩,Z3527⟩,⟨⟨Z683,Z5007,Z683,Z683⟩,⟨Z1912,(R Z5794 u102 102),Z1912,Z1912⟩,⟨Z2897,(R (R Z6958 u24 24) u88 88),Z2897,Z2897⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4108 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u92 92),(R Z5350 u86 86),(R (R (R u84 Z1021 84) u88 88) u92 92),(R (R (R u84 Z1021 84) u88 88) u92 92)⟩,⟨Z2144,Z6144,Z2144,Z2144⟩,⟨(R u127 Z3153 127),(R (R Z7523 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4564 u36 36) u100 100),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1388 u92 92),(R Z5503 u112 112),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6392 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z507 u66 66),Z4906,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1629,(R (R Z5714 u36 36) u100 100),Z1629,Z1629⟩,⟨(R u113 Z2743 113),Z6647,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3581⟩,⟨⟨(R u110 Z716 110),(R Z5027 u102 102),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1943,(R Z5843 u112 112),Z1943,Z1943⟩,⟨(R u113 Z2946 113),Z7010,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3771⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4188,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1086,(R Z5372 u86 86),Z1086,Z1086⟩,⟨(R u108 Z2178 108),Z6272,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u110 Z3211 110),(R (R Z7549 u24 24) u88 88),(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R Z377 u24 24),Z4628,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1471,Z5607,Z1471,Z1471⟩,⟨(R u113 Z2531 113),(R Z6456 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3357⟩,⟨⟨Z565,(R Z4945 u86 86),Z565,Z565⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5747 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2800 u102 102) u114 114),(R (R Z6795 u24 24) u88 88),(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩,Z3618⟩,⟨⟨(R u79 Z745 79),(R Z5086 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2028,Z5967,Z2028,Z2028⟩,⟨(R Z2990 u26 26),(R (R Z7094 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4336 u102 102),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1177 u88 88),(R (R Z5404 u86 86) u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2284 108),Z6322,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u63 Z3238 63),(R Z7654 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z406,(R Z4716 u112 112),Z406,Z406⟩,⟨Z1508,(R Z5647 u112 112),Z1508,Z1508⟩,⟨(R u49 Z2610 49),Z6507,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3452⟩,⟨⟨(R u15 Z622 15),Z4979,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1808,(R (R Z5767 u36 36) u100 100),Z1808,Z1808⟩,⟨(R u127 Z2846 127),Z6873,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3665⟩,⟨⟨(R u15 Z764 15),Z5135,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2054,(R (R Z6046 u24 24) u88 88),Z2054,Z2054⟩,⟨(R u127 Z3049 127),(R (R Z7405 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4020,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z948 84),(R Z5187 u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2113,(R (R Z6115 u24 24) u88 88),Z2113,Z2113⟩,⟨(R u108 Z3111 108),(R (R (R Z7506 u24 24) u88 88) u92 92),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z275,(R Z4480 u102 102),Z275,Z275⟩,⟨(R u90 (R u82 Z1323 82) 90),(R (R Z5466 u36 36) u100 100),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u110 Z2384 110),(R (R Z6368 u24 24) u88 88),(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R u63 Z3266 63),Z7733,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z480 u26 26),(R (R (R Z4859 u36 36) u100 100) u102 102),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5694 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2694 u100 100) u114 114),Z6600,(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,Z3538⟩,⟨⟨(R Z695 u46 46),Z5011,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R Z1920 u102 102),(R (R Z5807 u102 102) u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2907 u88 88),(R Z6976 u92 92),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4132,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1027,(R (R Z5354 u86 86) u102 102),Z1027,Z1027⟩,⟨(R (R Z2159 u44 44) u46 46),Z6159,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u127 Z3164 127),(R (R Z7529 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4580 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1393,Z5587,Z1393,Z1393⟩,⟨(R (R Z2475 u44 44) u46 46),(R (R Z6399 u24 24) u88 88),(R (R Z2475 u44 44) u46 46),(R (R Z2475 u44 44) u46 46)⟩,Z3318⟩,⟨⟨(R u15 Z519 15),(R (R Z4911 u36 36) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5718 u102 102),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2753,Z6668,Z2753,Z2753⟩,Z3589⟩,⟨⟨(R u15 Z727 15),Z5041,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2002,(R Z5864 u112 112),Z2002,Z2002⟩,⟨(R u113 Z2956 113),Z7036,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R (R Z4276 u36 36) u86 86) u100 100),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R (R Z5376 u36 36) u86 86) u100 100),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨(R Z2212 u44 44),Z6288,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u110 Z3215 110),(R (R Z7556 u24 24) u88 88),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨Z383,Z4648,Z383,Z383⟩,⟨Z1490,(R (R Z5611 u36 36) u100 100),Z1490,Z1490⟩,⟨(R u113 Z2537 113),(R Z6466 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3392⟩,⟨⟨(R Z588 u44 44),(R Z4950 u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1735 u36 36),Z5752,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u114 114),(R (R Z6804 u24 24) u88 88),(R (R (R Z2805 u86 86) u102 102) u114 114),(R (R (R Z2805 u86 86) u102 102) u114 114)⟩,Z3633⟩,⟨⟨(R u79 Z749 79),(R Z5098 u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2033,Z5991,Z2033,Z2033⟩,⟨(R u90 Z2998 90),(R (R Z7310 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3843⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4352,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1235,(R (R Z5414 u86 86) u112 112),Z1235,Z1235⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6338,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u127 Z3248 127),(R Z7661 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4732,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1515,(R (R Z5653 u36 36) u100 100),Z1515,Z1515⟩,⟨(R u113 Z2624 113),Z6543,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3460⟩,⟨⟨(R u79 Z645 79),(R Z4987 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1814 u100 100),(R (R Z5773 u36 36) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2852 127),(R (R Z6918 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3684⟩,⟨⟨(R u15 Z768 15),(R Z5139 u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R (R Z2078 u100 100) u102 102) u112 112),Z6058,(R (R (R Z2078 u100 100) u102 102) u112 112),(R (R (R Z2078 u100 100) u102 102) u112 112)⟩,⟨(R u127 Z3057 127),Z7416,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4040,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z952 84),(R Z5320 u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2122,(R Z6123 u92 92),Z2122,Z2122⟩,⟨(R u63 Z3127 63),(R (R Z7512 u24 24) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u86 86) u102 102),Z4504,(R (R (R Z298 u66 66) u86 86) u102 102),(R (R (R Z298 u66 66) u86 86) u102 102)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R (R Z5471 u36 36) u100 100),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R (R u110 Z2397 110) u112 112),(R (R Z6373 u24 24) u88 88),(R (R u110 Z2397 110) u112 112),(R (R u110 Z2397 110) u112 112)⟩,⟨(R u63 Z3270 63),Z7747,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z485 u26 26),(R (R Z4865 u36 36) u100 100),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5706,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2707 49),Z6619,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3553⟩,⟨⟨(R u110 Z704 110),(R (R Z5015 u36 36) u100 100),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1927,(R Z5814 u102 102),Z1927,Z1927⟩,⟨(R Z2911 u88 88),Z6984,(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4156 u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1064,(R Z5361 u86 86),Z1064,Z1064⟩,⟨(R u108 Z2166 108),(R (R Z6238 u24 24) u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3182,(R (R Z7537 u24 24) u88 88),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z341 79),(R Z4596 u102 102),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1413,Z5597,Z1413,Z1413⟩,⟨(R Z2479 u44 44),Z6423,(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3324⟩,⟨⟨(R u79 Z544 79),Z4919,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1659,(R Z5723 u102 102),Z1659,Z1659⟩,⟨Z2769,Z6706,Z2769,Z2769⟩,Z3595⟩,⟨⟨(R u15 Z732 15),Z5054,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2009,Z5879,Z2009,Z2009⟩,⟨Z2966,(R (R Z7084 u24 24) u88 88),Z2966,Z2966⟩,Z3810⟩⟩,⟨⟨⟨Z194,(R Z4292 u86 86),Z194,Z194⟩,⟨(R Z1150 u24 24),(R (R (R Z5381 u36 36) u86 86) u100 100),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u108 Z2219 108),(R Z6302 u92 92),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u110 Z3220 110),(R Z7633 u92 92),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨Z394,Z4676,Z394,Z394⟩,⟨Z1495,(R (R Z5616 u36 36) u100 100),Z1495,Z1495⟩,⟨(R u49 Z2544 49),(R Z6482 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3412⟩,⟨⟨(R u108 Z595 108),Z4955,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R (R Z5757 u36 36) u100 100) u102 102) u112 112),(R (R (R Z1762 u66 66) u100 100) u114 114),(R (R (R Z1762 u66 66) u100 100) u114 114)⟩,⟨(R u63 Z2820 63),Z6811,(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3641⟩,⟨⟨(R u79 Z753 79),(R (R Z5117 u36 36) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2040,Z6008,Z2040,Z2040⟩,⟨(R u90 Z3007 90),(R (R Z7319 u24 24) u88 88),(R u90 Z3007 90),(R u90 Z3007 90)⟩,Z3854⟩⟩,⟨⟨⟨Z247,Z4424,Z247,Z247⟩,⟨(R Z1260 u26 26),Z5441,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2315,(R (R Z6352 u24 24) u88 88),Z2315,Z2315⟩,⟨(R u127 Z3252 127),(R Z7670 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4747 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1527 90),Z5660,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2635 113),Z6558,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3465⟩,⟨⟨(R u79 Z656 79),(R Z4993 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1874,(R (R Z5781 u36 36) u100 100),Z1874,Z1874⟩,⟨Z2871,(R (R (R Z6947 u24 24) u88 88) u92 92),Z2871,Z2871⟩,Z3691⟩,⟨⟨(R u79 Z789 79),Z5146,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u112 112),Z6071,(R (R (R Z2082 u100 100) u102 102) u112 112),(R (R (R Z2082 u100 100) u102 102) u112 112)⟩,⟨Z3068,(R (R Z7491 u24 24) u88 88),Z3068,Z3068⟩,Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26615 ok26615)
